import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s34446 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 6789068426640514777096) (lf 57349)) (node (lf 1026919682631049378) (lf 1135017070347386952) (lf 1044925280483147812) (lf 1026919682631049378)) (node (lf 8486466154191170060422) (lf 105565330604086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 137997836746760) (lf 16443580645) (lf 16443580645))) (node (node (lf 9740205138888510980100) (lf 3473749) (lf 9003056017858387312648) (lf 9740205138888510980100)) (node (lf 105015105872015) (lf 14362001424) (lf 1044936275599589432) (lf 105015105872015)) (node (lf 122059348295822) (lf 864785694911365164) (lf 122059348295822) (lf 122059348295822)) (node (lf 139104396091597) (lf 1107970730014720014) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10035244958226898321416) (lf 105564055535632) (lf 9076861010750892507148) (lf 10035244958226898321416)) (node (lf 93696104730989123407855654) (lf 94568469331996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415255) (lf 900818889976905780) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329169461) (lf 137999850012710) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1261056277933637652) (lf 15033983072) (lf 891794094777991188) (lf 1261056277933637652)) (node (lf 4362575901) (lf 117658348077086) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 7822338331533634011208) (lf 15101305045) (lf 15101305045)) (node (lf 1040509) (lf 1130531063107223622) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1335435) (lf 3178801) (lf 6789140484234552836104) (lf 1335435)) (node (lf 1035927981061849222) (lf 1008922871206674499) (lf 891802891542118436) (lf 1035927981061849222)) (node (lf 48933166948361) (lf 112163608428616) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 666609718919331852) (lf 16040927463) (lf 16040927463))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 8559955859918876213260) (lf 7453250302387237781643)) (node (lf 62126769446957) (lf 900815587817930768) (lf 1062958370958917700) (lf 62126769446957)) (node (lf 12396644407632368042000) (lf 8265105209906579554348) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13503521126143666995246) (lf 1130531059751780372) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5704491029) (lf 10940022812) (lf 738668409583337486) (lf 5704491029)) (node (lf 9076653869361651925158) (lf 7895981168451274506268) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 7527172402059630149686) (lf 6510288981) (lf 6510288981)) (node (lf 7986667575) (lf 16844881968) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663780156267462668) (lf 954857684640227372) (lf 6125057705276382412822) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 8855256897381701435422) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 1135017065716875336) (lf 6376054815) (lf 6376054815)) (node (lf 7584096321) (lf 134150821412944) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 828737102790721544) (lf 9463472261)) (node (lf 59926672416781) (lf 1135039060579942512) (lf 9076861023945032040484) (lf 59926672416781)) (node (lf 127557845983368) (lf 138552693194836) (lf 127557845983368) (lf 127557845983368)) (node (lf 1080992019110461640) (lf 85221547048972) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112711552966797) (lf 3285391) (lf 7969732107153134878732) (lf 112711552966797)) (node (lf 8929043885775664726162) (lf 918839882200645648) (lf 1044943972181082182) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 8265042160611307880494) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856913457) (lf 137998776270870) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3691175955) (lf 1135014318951071772) (lf 891790796914212878) (lf 3691175955)) (node (lf 105565532897460) (lf 8855256896282189807644) (lf 105565532897460) (lf 105565532897460)) (node (lf 1007709) (lf 8855446061760190873654) (lf 1007709) (lf 1007709)) (node (lf 974953) (lf 138001057873976) (lf 974953) (lf 974953))) (node (node (lf 12819095695) (lf 98964502765620) (lf 7305739397988488773654) (lf 12819095695)) (node (lf 12819226783) (lf 8855392005370522796062) (lf 12819226783) (lf 12819226783)) (node (lf 876645) (lf 8855401042256591503444) (lf 876645) (lf 876645)) (node (lf 3293449) (lf 1108013062084804712) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764917767) (lf 3342663) (lf 7969885227341442498568) (lf 4764917767)) (node (lf 1062952877763674252) (lf 10603446288) (lf 1098979471933243440) (lf 1062952877763674252)) (node (lf 100344827939107644646129676) (lf 7379508371979579588652) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792478797) (lf 698140415144149006) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10671480971) (lf 3506559) (lf 9002839847275296391180) (lf 10671480971)) (node (lf 134702591025317) (lf 1135023662652096528) (lf 9076861061328427384936) (lf 134702591025317)) (node (lf 1761367) (lf 7084369478396991160372) (lf 1761367) (lf 1761367)) (node (lf 132507124990184) (lf 90170356006948) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 963870386419851410) (lf 89620801896478) (lf 6125057704176870785044) (lf 963870386419851410)) (node (lf 1548443) (lf 8855355975473992138780) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 9298077853035035983936) (lf 2056403) (lf 2056403)) (node (lf 13872483031964266987576) (lf 118757658394692) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 417827) (lf 1080969474624847936) (lf 9076770944255903072278) (lf 417827)) (node (lf 97926090784102505085681668) (lf 11543756844) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925315) (lf 698134917183275016) (lf 1925315) (lf 1925315)) (node (lf 3408153) (lf 6789032397843495747592) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 548875) (lf 3162407) (lf 7969660047360073564168) (lf 548875)) (node (lf 1368103) (lf 963882476215304259) (lf 828752495953510436) (lf 1368103)) (node (lf 57729259987013) (lf 123157516910646) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 1130531058946473992) (lf 16443547813) (lf 16443547813))) (node (node (lf 109960357789828) (lf 3424599) (lf 639588116121894924) (lf 109960357789828)) (node (lf 855780147877691534) (lf 1032208) (lf 8560181064089500958776) (lf 855780147877691534)) (node (lf 1071978770662473870) (lf 8265042159511796252716) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104127590573) (lf 747682760227078164) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1204243) (lf 112163272884240) (lf 666610815545278478) (lf 1204243)) (node (lf 101717107957927) (lf 116558702215196) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 8265096207105371308084) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664461525) (lf 1130531060959739942) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 237595) (lf 16913031292) (lf 891794095449096212) (lf 237595)) (node (lf 8389107757) (lf 7084324430306089467934) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 918844283602698312) (lf 14832804045) (lf 14832804045)) (node (lf 1040497) (lf 1130534361642156102) (lf 1040497) (lf 1040497)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 747672310303211528) (lf 7158066364012550996100)) (node (lf 3020251147) (lf 1008923970718318659) (lf 972867685371740196) (lf 3020251147)) (node (lf 57729796874249) (lf 131954818023496) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 1130493675819008012) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932939) (lf 3178857) (lf 6051207673089068548108) (lf 42333143932939)) (node (lf 11216124826914795126800) (lf 900818886352863248) (lf 127550328799300) (lf 11216124826914795126800)) (node (lf 1728595) (lf 1008900882987483180) (lf 1728595) (lf 1728595)) (node (lf 132507192090799) (lf 1130534358286712852) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117108525670547) (lf 864780749122306076) (lf 828740400520232974) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 774704906270769180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794713) (lf 900819989488533558) (lf 794713) (lf 794713)) (node (lf 135805995245751) (lf 16844980272) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12684861581) (lf 1135001675037114412) (lf 738672807629848598) (lf 12684861581)) (node (lf 8523358271) (lf 8855301933377975222302) (lf 8523358271) (lf 8523358271)) (node (lf 15101321375) (lf 9298113888429124780108) (lf 15101321375) (lf 15101321375)) (node (lf 3195139) (lf 1062968269717995608) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074117765) (lf 3473729) (lf 8560117987306438590472) (lf 11074117765)) (node (lf 90673421184014633310388236) (lf 138546921832515) (lf 828753595465138214) (lf 90673421184014633310388236)) (node (lf 1663115) (lf 138552827412566) (lf 1663115) (lf 1663115)) (node (lf 131957033582792) (lf 972854493581082636) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 918828892453707914) (lf 3252619) (lf 9076536751577721241612) (lf 918828892453707914)) (node (lf 64324987297813) (lf 105561572507664) (lf 8560262136579375169606) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 918829989951537198) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695761) (lf 1130533258909286422) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5838921751) (lf 864777994370547742) (lf 1107963581578215438) (lf 5838921751)) (node (lf 516157) (lf 7822284264148849655836) (lf 516157) (lf 516157)) (node (lf 680011) (lf 1080963974583681078) (lf 680011) (lf 680011)) (node (lf 7986815033) (lf 138001057972280) (lf 7986815033) (lf 7986815033))) (node (node (lf 15100797085) (lf 1008906378532118582) (lf 9002839852772854530070) (lf 15100797085)) (node (lf 12953575609) (lf 8855446048566051340318) (lf 12953575609) (lf 12953575609)) (node (lf 843811) (lf 9298239993616737894484) (lf 843811) (lf 843811)) (node (lf 3195149) (lf 1099008061853302892) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208302727) (lf 3375437) (lf 9076689871766028861448) (lf 11208302727)) (node (lf 61026184060967) (lf 1008893184392282128) (lf 118753161936944) (lf 61026184060967)) (node (lf 129756131049612) (lf 8264952087519248678956) (lf 129756131049612) (lf 129756131049612)) (node (lf 68726792233005) (lf 85221681004558) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745353871) (lf 107212852920336) (lf 891789697402585100) (lf 11745353871)) (node (lf 6936804533563976614036) (lf 117656200593424) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 819754096684089396) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913395) (lf 1062939682415673380) (lf 7986913395) (lf 7986913395))) (node (node (lf 1543675913) (lf 11678277678) (lf 738671708118220820) (lf 1543675913)) (node (lf 1564827) (lf 8855392004271011168284) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 8855392024062220468288) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056435) (lf 138004279394372) (lf 2056435) (lf 2056435))) (node (node (lf 1466531) (lf 1135014321366990912) (lf 9076897045045469675542) (lf 1466531)) (node (lf 1630279) (lf 112161863598126) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 1130484879457419272) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 9002641686692668473352) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 6789077433839769534472) (lf 1204357)) (node (lf 10847144912192639614982) (lf 1080976073842098252) (lf 8560118002699601379364) (lf 10847144912192639614982)) (node (lf 44535120453641) (lf 109964048269376) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274567) (lf 1130534357481406472) (lf 7047274567) (lf 7047274567))) (node (node (lf 1006739467) (lf 3391835) (lf 5534689831825006821388) (lf 1006739467)) (node (lf 1071961176664227982) (lf 864785690750451728) (lf 1044936275599687736) (lf 1071961176664227982)) (node (lf 62128917192781) (lf 7822338316140471222316) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167084) (lf 1130504671472320532) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013707411) (lf 131952334995472) (lf 6789077437138304417806) (lf 12013707411)) (node (lf 135802505339063) (lf 10470015004) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777753) (lf 1008905281033994292) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980596) (lf 1098969578946330662) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1302683) (lf 878297596391964716) (lf 1062930883168305172) (lf 1302683)) (node (lf 12953559197) (lf 7822230222052832739358) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 954873080621727816) (lf 14832738461) (lf 14832738461)) (node (lf 8523620417) (lf 1130538759688732742) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 74771354484744) (lf 2483101701)) (node (lf 15772000427) (lf 117660831432790) (lf 1098968476817162276) (lf 15772000427)) (node (lf 128107668906183) (lf 117661435084876) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781927) (lf 137998104920076) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217805837) (lf 3342697) (lf 7969669056758351577100) (lf 42334217805837)) (node (lf 3557187603) (lf 98964502642704) (lf 1044953867785797700) (lf 3557187603)) (node (lf 16309199059) (lf 810743598894448686) (lf 16309199059) (lf 16309199059)) (node (lf 16040943791) (lf 1130538756333289492) (lf 16040943791) (lf 16040943791))) (node (node (lf 810733704834072708) (lf 918820090991370268) (lf 828740401325604878) (lf 810733704834072708)) (node (lf 3825655861) (lf 7379508363183486566428) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509769) (lf 918834387998048310) (lf 123709622509769) (lf 123709622509769)) (node (lf 135805928128694) (lf 129752774836272) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 10551816850382935736334) (lf 107213927465004) (lf 7305658333195195957270) (lf 10551816850382935736334)) (node (lf 4228243487) (lf 7896107270340352737310) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 963882478899740748) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 1108004265991782488) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 891787497708224520) (lf 1006706695)) (node (lf 130303739125925) (lf 810733698323546128) (lf 8781695105466144456742) (lf 130303739125925)) (node (lf 42336231399437) (lf 15033417824) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960235) (lf 1130533258238197772) (lf 16040960235) (lf 16040960235))) (node (node (lf 17043571204107) (lf 3219847) (lf 1044912086343614476) (lf 17043571204107)) (node (lf 101716973740197) (lf 1135017065582231568) (lf 1062968266563715152) (lf 101716973740197)) (node (lf 119311307530389) (lf 8265105211006091182126) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129722499121) (lf 747687708499165220) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 84023517546408279781031942) (lf 963857187447791646) (lf 9076861011850404134926) (lf 84023517546408279781031942)) (node (lf 516147) (lf 9298023790048298139676) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 7896107289032050409536) (lf 1810635) (lf 1810635)) (node (lf 958521) (lf 1130533261190987832) (lf 958521) (lf 958521))) (node (node (lf 15033680028) (lf 900827140743299136) (lf 1062931982679834646) (lf 15033680028)) (node (lf 581699) (lf 1080950780444147742) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 1008923972731666518) (lf 1990885) (lf 1990885)) (node (lf 3244303) (lf 1099009161364930670) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355835527) (lf 3539277) (lf 1071931485487497224) (lf 13355835527)) (node (lf 61026049777679) (lf 11543085072) (lf 127550328799280) (lf 61026049777679)) (node (lf 16040681671) (lf 7896026213243641315372) (lf 16040681671) (lf 16040681671)) (node (lf 132507057873101) (lf 1130512367651176462) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44531361898509) (lf 1597456) (lf 1062926485121794060) (lf 44531361898509)) (node (lf 9002857884217955877012) (lf 138546921832464) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748167) (lf 7896071253637961613364) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880275) (lf 91269867372582) (lf 16577880275) (lf 16577880275))) (node (node (lf 5972877321) (lf 13423370312) (lf 81369229557780) (lf 5972877321)) (node (lf 2056371) (lf 1080949680932519964) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 8855401031261475225664) (lf 8389402717) (lf 8389402717)) (node (lf 114852565098911132447113276) (lf 138004682096708) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10773132750418740527108) (lf 918844280247222307) (lf 747687703466000420) (lf 10773132750418740527108)) (node (lf 98531217821732469624815622) (lf 105565196386356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 85221278351368) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 639585917098639368) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3506477) (lf 7969669054559328321544) (lf 1204359)) (node (lf 127005338427527) (lf 112161125810252) (lf 1044925280483311652) (lf 127005338427527)) (node (lf 48933703852101) (lf 123158187999296) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927719) (lf 1130538755527983112) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624254603) (lf 3318163) (lf 6789068428839538032652) (lf 13624254603)) (node (lf 62125695688749) (lf 1008900880973791248) (lf 9076861034940148318264) (lf 62125695688749)) (node (lf 53331750363153) (lf 9298077842039919706156) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007367613317292) (lf 85222083919892) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7748434236364146507923) (lf 10939777040) (lf 738668407435853838) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 7084324429206577840156) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288983) (lf 7896071254737473241142) (lf 6510288983) (lf 6510288983)) (node (lf 2023543) (lf 101158828245019) (lf 2023543) (lf 2023543))) (node (node (lf 10478020865789331144716) (lf 900814488306475052) (lf 9003056024455457079316) (lf 10478020865789331144716)) (node (lf 16980091061) (lf 7379517371482252951582) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 963880279876485192) (lf 6510338135) (lf 6510338135)) (node (lf 8389533793) (lf 138004279394384) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 1044909887320358920) (lf 4630618117)) (node (lf 1417261) (lf 1135030259721961539) (lf 9076770951952484466724) (lf 1417261)) (node (lf 127557845983430) (lf 13691240524) (lf 127557845983430) (lf 127557845983430)) (node (lf 7584161865) (lf 137998105083916) (lf 7584161865) (lf 7584161865))) (node (node (lf 112710479093899) (lf 3162479) (lf 6789140486433576091660) (lf 112710479093899)) (node (lf 16308936883) (lf 954863182198259728) (lf 1062977062656868420) (lf 16308936883)) (node (lf 16309182611) (lf 7896071250339426730030) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946257) (lf 85222218039318) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7822230220957683957892) (lf 1008892084880957468) (lf 8560117990604973473806) (lf 7822230220957683957892)) (node (lf 466997) (lf 7379517370382741323804) (lf 466997) (lf 466997)) (node (lf 123159866671304) (lf 954863185017077814) (lf 123159866671304) (lf 123159866671304)) (node (lf 974965) (lf 138005084799024) (lf 974965) (lf 974965))) (node (node (lf 86441664369572064459407374) (lf 864790095440904244) (lf 972859988790083606) (lf 86441664369572064459407374)) (node (lf 12953575599) (lf 7896125284738862252062) (lf 12953575599) (lf 12953575599)) (node (lf 15101321433) (lf 9298239989218691383372) (lf 15101321433) (lf 15101321433)) (node (lf 3383707) (lf 1071984265065775208) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543626759) (lf 3211591) (lf 1062924286098440200) (lf 1543626759)) (node (lf 130303739076749) (lf 954848888546885648) (lf 101160438923312) (lf 130303739076749)) (node (lf 59928551661581) (lf 7527055302971760164908) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 1130537656284774412) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961376916589078724614) (lf 3506557) (lf 7305739392490930634764) (lf 9961376916589078724614)) (node (lf 134702322573461) (lf 1080976068271767568) (lf 1108013059601662032) (lf 134702322573461)) (node (lf 1098999269854716114) (lf 9298167915131978907694) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 7583965233) (lf 90170355908644) (lf 7583965233) (lf 7583965233))) (node (node (lf 118209782210711) (lf 1080953531370700830) (lf 675621312529612820) (lf 118209782210711)) (node (lf 94905178124558540946620442) (lf 900805695837372444) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827019) (lf 900825487046672448) (lf 1827019) (lf 1827019)) (node (lf 860249) (lf 108862053597252) (lf 860249) (lf 860249))) (node (node (lf 15033958556) (lf 954868679756505152) (lf 972859988790345750) (lf 15033958556)) (node (lf 1663171) (lf 109962706092076) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 1080987064327864416) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 5239505895649074839560) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7305658333200028598407) (lf 3342673) (lf 8707836055084459556872) (lf 7305658333200028598407)) (node (lf 91277957943850287122137102) (lf 12885426192) (lf 1071984262045827120) (lf 91277957943850287122137102)) (node (lf 14966907023) (lf 7527136367765052981292) (lf 14966907023) (lf 14966907023)) (node (lf 130307900154029) (lf 1062934733740933134) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26939175837705) (lf 95668450738192) (lf 8560262104693537964044) (lf 26939175837705)) (node (lf 65424767508519) (lf 7895918118056491204636) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804653084887) (lf 7527172400960118521908) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007157) (lf 137999849914406) (lf 2007157) (lf 2007157))) (node (node (lf 5973155861) (lf 14228676692) (lf 7305739396888977145876) (lf 5973155861)) (node (lf 9224227824150015983770) (lf 105563719991326) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820701) (lf 1008911878103760960) (lf 6241820701) (lf 6241820701)) (node (lf 1139548160517701820) (lf 138005219033156) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 99517413499013) (lf 963880277192015939) (lf 90164517273636) (lf 99517413499013)) (node (lf 13490512007) (lf 123157382692916) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 137997836648456) (lf 7852564549) (lf 7852564549)) (node (lf 3473695) (lf 8707502788712033533960) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 666607516205088776) (lf 90117)) (node (lf 1026915284114751620) (lf 109959619084355) (lf 1071946878650023972) (lf 1026915284114751620)) (node (lf 1646665) (lf 109963377180726) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 972862740790706184) (lf 15638241445) (lf 15638241445))) (node (node (lf 9195012228) (lf 3539285) (lf 9076842994153359736840) (lf 9195012228)) (node (lf 131404458746023) (lf 15033171984) (lf 1071957873766465592) (lf 131404458746023)) (node (lf 130855441318030) (lf 7527172396562072010796) (lf 130855441318030) (lf 130855441318030)) (node (lf 139104396091565) (lf 698140415546802196) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10035389073414974177288) (lf 105557613084688) (lf 6051198666989325418510) (lf 10035389073414974177288)) (node (lf 93696104730989123407855638) (lf 98966515908636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 7822338320538517733428) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576213) (lf 972868789379727398) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1261056277933637640) (lf 16107724912) (lf 81369229721620) (lf 1261056277933637640)) (node (lf 4094074925) (lf 123155906297886) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 7896125307828606435400) (lf 15101305037) (lf 15101305037)) (node (lf 8523849841) (lf 1062958374113345606) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1597579) (lf 3211569) (lf 738665111048454152) (lf 1597579)) (node (lf 8486322024707295297670) (lf 1080980466318344259) (lf 7969885242734605287460) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 116561655005256) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 1130484879725854732) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 3162467) (lf 8781316788803793485836) (lf 1155085)) (node (lf 62125695672337) (lf 95665967710224) (lf 1098987168514752580) (lf 62125695672337)) (node (lf 12396716465226405969936) (lf 963864886713696300) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13503584177088541573166) (lf 1062934734143586324) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 5704687637) (lf 13087506460) (lf 7969732108252646506510) (lf 5704687637)) (node (lf 9076653869361651925142) (lf 8264916049926136627228) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 8265042165009354391606) (lf 6510288981) (lf 6510288981)) (node (lf 69826975260727) (lf 108862053597232) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10537312397) (lf 1008900885470511148) (lf 738672805482364950) (lf 10537312397)) (node (lf 4362592311) (lf 9297978755151535980574) (lf 4362592311) (lf 4362592311)) (node (lf 8523603999) (lf 7896161338824648720460) (lf 8523603999) (lf 8523603999)) (node (lf 14167666970339222224960) (lf 138005084799056) (lf 14167666970339222224960) (lf 14167666970339222224960)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 7305739390291907379208) (lf 10000343173)) (node (lf 59926403915789) (lf 131952335110256) (lf 9076870031144286797860) (lf 59926403915789)) (node (lf 1663051) (lf 14228111444) (lf 1663051) (lf 1663051)) (node (lf 131957033582820) (lf 137998105182220) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 774704907278172292) (lf 3309935) (lf 8560027917512914272268) (lf 774704907278172292)) (node (lf 1482805) (lf 954868679756480528) (lf 1062958370958999622) (lf 1482805)) (node (lf 64327135043605) (lf 8855337970971087274030) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211025) (lf 1044920335768289302) (lf 7584211025) (lf 7584211025))) (node (node (lf 3691241495) (lf 85770363232284) (lf 972855590743834638) (lf 3691241495)) (node (lf 12416630964) (lf 819740902544556060) (lf 12416630964) (lf 12416630964)) (node (lf 778323) (lf 9298167919530025418806) (lf 778323) (lf 778323)) (node (lf 974937) (lf 891813891691561016) (lf 974937) (lf 974937))) (node (node (lf 105014031999119) (lf 864791194952532022) (lf 828744800177422358) (lf 105014031999119)) (node (lf 1581121) (lf 9298113863140357341214) (lf 1581121) (lf 1581121)) (node (lf 827427) (lf 963886876946251860) (lf 827427) (lf 827427)) (node (lf 3326217) (lf 1130538761970434152) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3375433) (lf 8560181037701221892104) (lf 4765048839)) (node (lf 1062952877763625100) (lf 774706000279355408) (lf 1107986671322202160) (lf 1062952877763625100)) (node (lf 130305886871693) (lf 7527082324569524437036) (lf 130305886871693) (lf 130305886871693)) (node (lf 59930564993069) (lf 738675560569667598) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 11745222795) (lf 3178881) (lf 9076626823570268815372) (lf 11745222795)) (node (lf 134702591025301) (lf 116556688949264) (lf 9076897090125446414440) (lf 134702591025301)) (node (lf 65426915254343) (lf 7527091336166825705524) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175186156) (lf 137999715794980) (lf 16175186156) (lf 16175186156))) (node (node (lf 963870385950048390) (lf 86869874860062) (lf 738671705970737172) (lf 963870385950048390)) (node (lf 2056381) (lf 9298077833243826683932) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 918839885556187200) (lf 1728667) (lf 1728667)) (node (lf 1024123) (lf 118755510911044) (lf 1024123) (lf 1024123))) (node (node (lf 1351843) (lf 1080969471201927232) (lf 9076843001849941131286) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 100067235512366) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 1130480481410842632) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 7305541231908302716936) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 8559955857719852957704) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 1008918479804039244) (lf 7305739405685070168100) (lf 10846928735012479320070)) (node (lf 40136939708425) (lf 131953610063926) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 1062934733338279944) (lf 1892455) (lf 1892455))) (node (node (lf 13422895238) (lf 3473751) (lf 6789041407241773760524) (lf 13422895238)) (node (lf 1071961176664260774) (lf 783720896249823248) (lf 8781541992974418231352) (lf 1071961176664260774)) (node (lf 53331750395977) (lf 8855337969871575646252) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307497500845) (lf 85222083657748) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1543675923) (lf 116553870237712) (lf 9002677718788222386190) (lf 1543675923)) (node (lf 101717107957911) (lf 123155772080156) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076770979996205891734) (lf 8265105214304626065460) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664461493) (lf 1062940781927301158) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 253979) (lf 1335422) (lf 9002902902068126203924) (lf 253979)) (node (lf 8389107741) (lf 7379472335485979164702) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 8265096218100487585864) (lf 16980353237) (lf 16980353237)) (node (lf 1040481) (lf 1098987171132375110) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1089541) (lf 3391797) (lf 8707610875103090622472) (lf 1089541)) (node (lf 7181017131) (lf 1080981565829988419) (lf 1044925280483409956) (lf 7181017131)) (node (lf 57730333745161) (lf 138551887888456) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911047) (lf 747682759690207244) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740957921293) (lf 3211625) (lf 675616913140924428) (lf 24740957921293)) (node (lf 11216124835161333678096) (lf 954862082686615568) (lf 129749620490308) (lf 11216124835161333678096)) (node (lf 5839167571) (lf 9298239971626505338924) (lf 5839167571) (lf 5839167571)) (node (lf 16175194343) (lf 1098963531162615828) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516339626117) (lf 864776894858919964) (lf 78070694674446) (lf 99516339626117)) (node (lf 1515577) (lf 7895990175650529263644) (lf 1515577) (lf 1515577)) (node (lf 729161) (lf 7896125297933001785398) (lf 729161) (lf 729161)) (node (lf 135805189939383) (lf 118757658394672) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14832345229) (lf 1135014320024813612) (lf 7969732112650693017622) (lf 14832345229)) (node (lf 4228309039) (lf 864777998329970718) (lf 4228309039) (lf 4228309039)) (node (lf 1827031) (lf 954875279644983372) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 1130533263338471512) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 8707691939896383438856) (lf 11074183301)) (node (lf 90673421238059478307651596) (lf 138551552360572) (lf 8560118003799113007142) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 14362329174) (lf 1679437) (lf 1679437)) (node (lf 131957033566408) (lf 1044920335097200652) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 7527046286980775231620) (lf 3424633) (lf 828739301008605196) (lf 7527046286980775231620)) (node (lf 93089501971846011145191444) (lf 918844280247222288) (lf 9076843028238220197958) (lf 93089501971846011145191444)) (node (lf 102762974708232082422267924) (lf 8855392014166615818286) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129722695729) (lf 1071941933532561430) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 30238650327059) (lf 900806791725080606) (lf 8560262105793049591822) (lf 30238650327059)) (node (lf 499763) (lf 7896071240443822080028) (lf 499763) (lf 499763)) (node (lf 104576584825608356753915930) (lf 1135007170112225334) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7986683961) (lf 1044936279022436408) (lf 7986683961) (lf 7986683961))) (node (node (lf 15101075615) (lf 100066497904694) (lf 9076626829067826954262) (lf 15101075615)) (node (lf 12953559225) (lf 9298167906335885885470) (lf 12953559225) (lf 12953559225)) (node (lf 106994141370981130044981282) (lf 1080980467258097748) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 1130537662727225452) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 972852292208951304) (lf 13355786375)) (node (lf 61026184060943) (lf 1080950779503951888) (lf 134148203774000) (lf 61026184060943)) (node (lf 1062970472097464460) (lf 810742499382820908) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110016382146554406048989228) (lf 85221681168398) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 783713206178758790) (lf 86865915133968) (lf 7969885229540465754124) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 1135030259721961488) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151174) (lf 7379562419573154644020) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577896691) (lf 1071946881670430756) (lf 16577896691) (lf 16577896691))) (node (node (lf 3825393685) (lf 12080930868) (lf 9076536755975767752724) (lf 3825393685)) (node (lf 2056383) (lf 8855401011470265925660) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 9298113881832055013440) (lf 1810525) (lf 1810525)) (node (lf 2056427) (lf 129752774836292) (lf 2056427) (lf 2056427))) (node (node (lf 1351717) (lf 105564056043584) (lf 747687701318516772) (lf 1351717)) (node (lf 12027736550504451858498) (lf 123156980039726) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876069) (lf 698140414741495816) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 9076428662987640897544) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 675614715459846152) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1135019264605519939) (lf 891802890871013412) (lf 88859811120685952352403462)) (node (lf 57730333745223) (lf 112163071557696) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274535) (lf 1098963530357309448) (lf 7047274535) (lf 7047274535))) (node (node (lf 80396297311661228071944203) (lf 3440987) (lf 6051198665889813790732) (lf 80396297311661228071944203)) (node (lf 8781505959233624260750) (lf 900814488306286608) (lf 1098979471933440056) (lf 8781505959233624260750)) (node (lf 53331750395921) (lf 7896125292435443646508) (lf 53331750395921) (lf 53331750395921)) (node (lf 8855504637150434525356) (lf 85222083821588) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161191059) (lf 131954482479120) (lf 675618014800035854) (lf 14161191059)) (node (lf 101717107859607) (lf 6420241642551826022428) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603593) (lf 1080962875072053300) (lf 48934106603593) (lf 48934106603593)) (node (lf 1135041812513849524) (lf 1130537658029604902) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1269907) (lf 810742501865848876) (lf 1098959680724140052) (lf 1269907)) (node (lf 16980123837) (lf 8264952079822667284510) (lf 16980123837) (lf 16980123837)) (node (lf 16980353181) (lf 8265105225299742343240) (lf 16980353181) (lf 16980353181)) (node (lf 1024113) (lf 118757658394704) (lf 1024113) (lf 1024113)))) (node (node (node (lf 4630585349) (lf 3408183) (lf 891787497708060680) (lf 4630585349)) (node (lf 11745452171) (lf 1080987066810892384) (lf 1107975676206120996) (lf 11745452171)) (node (lf 119310502125705) (lf 123158993305676) (lf 119310502125705) (lf 119310502125705)) (node (lf 15503777959) (lf 828747552983023628) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000833945388945089052676) (lf 3195245) (lf 9076473701182937939980) (lf 81000833945388945089052676)) (node (lf 7717953587) (lf 864791188308672528) (lf 1062968266563715140) (lf 7717953587)) (node (lf 14295916691) (lf 7379517380278345973806) (lf 14295916691) (lf 14295916691)) (node (lf 16040911023) (lf 738675561106538518) (lf 16040911023) (lf 16040911023))) (node (node (lf 954848892909928580) (lf 918841536836894748) (lf 7305739393590442262542) (lf 954848892909928580)) (node (lf 466999) (lf 7896017197248293535772) (lf 466999) (lf 466999)) (node (lf 123709622493385) (lf 8265096208204882935862) (lf 123709622493385) (lf 123709622493385)) (node (lf 1112522164304265398) (lf 138004547862576) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10551960965571011592206) (lf 1080959579020197934) (lf 9076545764274534137878) (lf 10551960965571011592206)) (node (lf 8523341871) (lf 8855337962174994251806) (lf 8523341871) (lf 8523341871)) (node (lf 6510338129) (lf 8855446073854818779212) (lf 6510338129) (lf 6510338129)) (node (lf 3449251) (lf 1130538760896692312) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 74772159954952) (lf 1543577607)) (node (lf 130303739125901) (lf 819740897712504848) (lf 9076861025044543668262) (lf 130303739125901)) (node (lf 59928820162629) (lf 138554572243056) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 1071941932861472780) (lf 15906726091) (lf 15906726091))) (node (node (lf 17043571204103) (lf 3391869) (lf 1098955282677366796) (lf 17043571204103)) (node (lf 101716973740181) (lf 109959619084304) (lf 1098997064119550032) (lf 101716973740181)) (node (lf 134705007239381) (lf 8855401021365870575662) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584161873) (lf 90170355744804) (lf 7584161873) (lf 7584161873))) (node (node (lf 118208171532435) (lf 1008895937332641822) (lf 6051207677487115059220) (lf 118208171532435)) (node (lf 516139) (lf 864776898818342940) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 8265042170506912530496) (lf 2056413) (lf 2056413)) (node (lf 7852597337) (lf 1071957876786708536) (lf 7852597337) (lf 7852597337))) (node (node (lf 123158188507292) (lf 918839888039215168) (lf 1107967979624628246) (lf 123158188507292)) (node (lf 614467) (lf 1134993975972691998) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 1080981566769725526) (lf 1876163) (lf 1876163)) (node (lf 3326223) (lf 1108016360619688046) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11208417415) (lf 3178833) (lf 1098953083654373384) (lf 11208417415)) (node (lf 91276186993368266130636814) (lf 11677319184) (lf 130849266335792) (lf 91276186993368266130636814)) (node (lf 13624729743) (lf 8264961094718503436332) (lf 13624729743) (lf 13624729743)) (node (lf 132507057873069) (lf 85221681266702) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 26939175854089) (lf 94568939094032) (lf 1071933684510752780) (lf 26939175854089)) (node (lf 9002857885867424645268) (lf 86871887822876) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415315) (lf 8265006135112823734324) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880243) (lf 137999849750566) (lf 16577880243) (lf 16577880243))) (node (node (lf 5973155863) (lf 13690830883) (lf 972858889278455828) (lf 5973155863)) (node (lf 1400987) (lf 1134992876461064220) (lf 1400987) (lf 1400987)) (node (lf 6510321693) (lf 963875881829974080) (lf 6510321693) (lf 6510321693)) (node (lf 1139548161054703836) (lf 134150821412932) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10773348923200854310916) (lf 918844280247222339) (lf 7969741127546529169444) (lf 10773348923200854310916)) (node (lf 12027736550504384708614) (lf 109963242962996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258149) (lf 828747552714588168) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 6789041405042750504968) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3359023) (lf 8559964864919107715080) (lf 1335431)) (node (lf 819750800901554310) (lf 112158642372675) (lf 1071946878650187812) (lf 819750800901554310)) (node (lf 57729796874309) (lf 131954281152576) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798663) (lf 698136016963354636) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476787339) (lf 3375457) (lf 7305577262904345001996) (lf 11476787339)) (node (lf 35737416622097) (lf 1080958476085461008) (lf 108857020432452) (lf 35737416622097)) (node (lf 62127843385361) (lf 918828890439909420) (lf 62127843385361) (lf 62127843385361)) (node (lf 1957999) (lf 137998642053140) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 8456265744) (lf 6789140487533087719438) (lf 1220629)) (node (lf 135801968418967) (lf 7379472334386467536924) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401673) (lf 8265006136212335362102) (lf 5973401673) (lf 5973401673)) (node (lf 8523800691) (lf 101165472088112) (lf 8523800691) (lf 8523800691))) (node (node (lf 10478164980977407000588) (lf 918828892922937388) (lf 9076843000750429503508) (lf 10478164980977407000588)) (node (lf 12684992669) (lf 7527091324072197799966) (lf 12684992669) (lf 12684992669)) (node (lf 8523620447) (lf 9298167929425630068808) (lf 8523620447) (lf 8523620447)) (node (lf 925793) (lf 129752774836304) (lf 925793) (lf 925793)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 1062924286098276360) (lf 2483200005)) (node (lf 26941055131685) (lf 1135030264486920288) (lf 8781695104366632828964) (lf 26941055131685)) (node (lf 118760746303624) (lf 117661971955796) (lf 118760746303624) (lf 118760746303624)) (node (lf 13282160193960349040712) (lf 891797947766325260) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 95118293049477) (lf 3211631) (lf 738667309266403340) (lf 95118293049477)) (node (lf 12282388627) (lf 1008906378532012048) (lf 1108013059601662020) (lf 12282388627)) (node (lf 8929188018558074372242) (lf 8265006131814288850990) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946225) (lf 137998776172566) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 954862087519248516) (lf 1080949679992627228) (lf 9002839848374808018958) (lf 954862087519248516)) (node (lf 532537) (lf 7527091322972686172188) (lf 532537) (lf 532537)) (node (lf 778333) (lf 8265105215404137693238) (lf 778333) (lf 778333)) (node (lf 7986913385) (lf 135250333057072) (lf 7986913385) (lf 7986913385))) (node (node (lf 10671546511) (lf 864790088998453300) (lf 1044917583901753366) (lf 10671546511)) (node (lf 12953575583) (lf 8265060166213724373022) (lf 12953575583) (lf 12953575583)) (node (lf 15101305049) (lf 1080976069211586636) (lf 15101305049) (lf 15101305049)) (node (lf 3178761) (lf 1130534363923857512) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3227975) (lf 1098953083654275080) (lf 2617368583)) (node (lf 846771849111306380) (lf 1008892084880637968) (lf 972878680487821360) (lf 846771849111306380)) (node (lf 100344827939109294114947140) (lf 7895990184446622285868) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 1107970729880502284) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961448974183116652550) (lf 3539325) (lf 828739302619283468) (lf 9961448974183116652550)) (node (lf 103916265447589) (lf 1135019264605519888) (lf 1108015258624950352) (lf 103916265447589)) (node (lf 990910679573217428) (lf 1008901982499110958) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507192107241) (lf 137999715696676) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118209782145159) (lf 1080950779504255006) (lf 675621313334919188) (lf 118209782145159)) (node (lf 1564861) (lf 7822338307344378200092) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 7822338327135587500096) (lf 2056415) (lf 2056415)) (node (lf 860217) (lf 138001997414468) (lf 860217) (lf 860217))) (node (node (lf 303139) (lf 963875884313002048) (lf 1044917583902015510) (lf 303139)) (node (lf 1728707) (lf 112161729380396) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 1135030259856408672) (lf 1892547) (lf 1892547)) (node (lf 3162391) (lf 5460866824533992112136) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1122313) (lf 3375445) (lf 9002983960264349253640) (lf 1122313)) (node (lf 96218744414351) (lf 13422362640) (lf 1108015258624950320) (lf 96218744414351)) (node (lf 16040648847) (lf 7896071249239915102252) (lf 16040648847) (lf 16040648847)) (node (lf 139104396091621) (lf 1130533258372415502) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 44531361882121) (lf 107214061027344) (lf 8781623033578455236620) (lf 44531361882121)) (node (lf 30239992635415) (lf 8264852999531353325596) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881943) (lf 7822320306140008218676) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566549) (lf 891803996086911014) (lf 8389566549) (lf 8389566549))) (node (node (lf 5973155849) (lf 14362894422) (lf 828743700665794580) (lf 5973155849)) (node (lf 1548349) (lf 109961766567966) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 9298239982621621616704) (lf 8389369933) (lf 8389369933)) (node (lf 9335178535360133824700) (lf 108862053679174) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125906229502117) (lf 1008916274136809539) (lf 891802890870849572) (lf 125906229502117)) (node (lf 127008023060679) (lf 131953475846196) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564517) (lf 891797947497889800) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 9076437670186895654920) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 7305577260705321746440) (lf 90119)) (node (lf 1026919682161262724) (lf 109964250038344) (lf 1098968476816900132) (lf 1026919682161262724)) (node (lf 44535120453701) (lf 112162400469046) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 1130522262853320712) (lf 16443613413) (lf 16443613413))) (node (node (lf 109960357789828) (lf 3359063) (lf 9076861008551869251592) (lf 109960357789828)) (node (lf 131403384938639) (lf 16107044880) (lf 891813886658396216) (lf 131403384938639)) (node (lf 130856783528078) (lf 7822320301741961707564) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507057627309) (lf 1130485979774369812) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10035389090457605750796) (lf 109955995164688) (lf 666610813397794830) (lf 10035389090457605750796)) (node (lf 93696104703966975552176150) (lf 109961632350236) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061571270) (lf 7896125296833490157620) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664576181) (lf 1130522264866586662) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1261056277933621256) (lf 16912769148) (lf 1044916484390289428) (lf 1261056277933621256)) (node (lf 4094074909) (lf 131951999451166) (lf 4094074909) (lf 4094074909)) (node (lf 16980386013) (lf 8855355999663247949896) (lf 16980386013) (lf 16980386013)) (node (lf 8523849825) (lf 1130533262130511942) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1335443) (lf 3244337) (lf 6789149491433807593480) (lf 1335443)) (node (lf 1400875) (lf 1135023662652096579) (lf 8560181053094384680996) (lf 1400875)) (node (lf 57730333810761) (lf 117661166649416) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257863) (lf 698140415009931276) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740152582155) (lf 3195235) (lf 9002677717688710758412) (lf 24740152582155)) (node (lf 62126769446929) (lf 819754091852234768) (lf 1107994367903711300) (lf 62126769446929)) (node (lf 12396716473473078722576) (lf 8855446056262632734764) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13503584177088541540398) (lf 1130533258775068692) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 46732801187861) (lf 774708756574732316) (lf 8560027918612425900046) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 8855211860285916020764) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 8855337975369133785142) (lf 5973385289) (lf 5973385289)) (node (lf 65428660084791) (lf 138001997414448) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 12684861589) (lf 1080958479508570156) (lf 738672806824542230) (lf 12684861589)) (node (lf 4362592303) (lf 819742002056183838) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 8265096220299510841420) (lf 15101321431) (lf 15101321431)) (node (lf 3162371) (lf 135250333057104) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 828737103596027912) (lf 11074084997)) (node (lf 90671650296583557193433100) (lf 131949851967555) (lf 828753594659766310) (lf 90671650296583557193433100)) (node (lf 1679563) (lf 123159664394326) (lf 1679563) (lf 1679563)) (node (lf 1080992019110461640) (lf 972854491231772684) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 918820095354028164) (lf 3342703) (lf 8781388846397831544844) (lf 918820095354028164)) (node (lf 31339638464533) (lf 1008911876090232848) (lf 1098987168514834502) (lf 31339638464533)) (node (lf 102762974726248130400632900) (lf 9298059828740921819182) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584210993) (lf 1130531059885998102) (lf 7584210993) (lf 7584210993))) (node (node (lf 5838725143) (lf 10940039198) (lf 1044913185855504398) (lf 5838725143)) (node (lf 12886417590) (lf 7379562406379015110684) (lf 12886417590) (lf 12886417590)) (node (lf 778315) (lf 1008906380545622070) (lf 778315) (lf 778315)) (node (lf 974905) (lf 1130512370469748792) (lf 974905) (lf 974905))) (node (node (lf 8191210140077751713934) (lf 900819991971561526) (lf 7969822184643240591382) (lf 8191210140077751713934)) (node (lf 4362543153) (lf 8855401012569777553438) (lf 4362543153) (lf 4362543153)) (node (lf 876647) (lf 9298167936022699835476) (lf 876647) (lf 876647)) (node (lf 3358987) (lf 1071986464089030764) (lf 3358987) (lf 3358987)))) (node (node (node (lf 9597689991) (lf 3408201) (lf 8707754990291166740488) (lf 9597689991)) (node (lf 1433647) (lf 819741997224149008) (lf 108856349327408) (lf 1433647)) (node (lf 129757137707210) (lf 7822230229749414133804) (lf 129757137707210) (lf 129757137707210)) (node (lf 68727060930637) (lf 1130493675953225742) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671480967) (lf 3277185) (lf 76971183210508) (lf 10671480967)) (node (lf 134702859460757) (lf 1008923970718318608) (lf 9076870070726705397868) (lf 134702859460757)) (node (lf 48934106488855) (lf 7822239241346715402292) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175186152) (lf 972867689868099620) (lf 16175186152) (lf 16175186152))) (node (node (lf 963870386419851398) (lf 107212987940894) (lf 738671707312914452) (lf 963870386419851398)) (node (lf 1564851) (lf 918820094346887196) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 7896161332227578953792) (lf 2056395) (lf 2056395)) (node (lf 1040507) (lf 138003205521476) (lf 1040507) (lf 1040507))) (node (node (lf 1368227) (lf 1080971125838446656) (lf 9076861016248450646038) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 105564793733166) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 698136016694919176) (lf 1990851) (lf 1990851)) (node (lf 3490073) (lf 630578719991365640) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 6124994647185017716744) (lf 1106053)) (node (lf 10847144912193109418018) (lf 1080976071694614604) (lf 828752496758816804) (lf 10847144912193109418018)) (node (lf 48933703852103) (lf 138550679928886) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449944167) (lf 1130533257969762312) (lf 7449944167) (lf 7449944167))) (node (node (lf 13422895236) (lf 3539287) (lf 639588118269378572) (lf 13422895236)) (node (lf 1071952929991475342) (lf 810742494416699408) (lf 9076689898154307928120) (lf 1071952929991475342)) (node (lf 62127843418185) (lf 9298059827641410191404) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127393965) (lf 137998641790996) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5570224147) (lf 117653516083216) (lf 6051207674188580175886) (lf 5570224147)) (node (lf 135802102669491) (lf 131951865233436) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061472918) (lf 963869284760207412) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664330421) (lf 1130533259983028262) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 221195) (lf 1597566) (lf 972858889278717972) (lf 221195)) (node (lf 12953559221) (lf 8264916051025648255006) (lf 12953559221) (lf 12953559221)) (node (lf 14832803997) (lf 8855392028460266979400) (lf 14832803997) (lf 14832803997)) (node (lf 1040449) (lf 1130537660177088582) (lf 1040449) (lf 1040449)))) (node (node (node (lf 872488965) (lf 3424565) (lf 8781397851398063046664) (lf 872488965)) (node (lf 11745468587) (lf 1135024762163740739) (lf 1062939679261327396) (lf 11745468587)) (node (lf 99135754527527676485877828) (lf 13422805064) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 1130494775330652172) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143965709) (lf 3228009) (lf 6789077436038792790028) (lf 42333143965709)) (node (lf 1466419) (lf 1008905279020367888) (lf 134148203872324) (lf 1466419)) (node (lf 5704933395) (lf 1080958477025542188) (lf 5704933395) (lf 5704933395)) (node (lf 132507192058031) (lf 1130537656821645332) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525670533) (lf 900805692213452828) (lf 972855590743572494) (lf 117108525670533)) (node (lf 35737953558581) (lf 6715425576528734748700) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509781) (lf 8265060179407863906358) (lf 123709622509781) (lf 123709622509781)) (node (lf 135805928259798) (lf 127553751547952) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 8117414155484147122316) (lf 94568939765804) (lf 8560027923010472411158) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 7527172388865490616350) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 8265105227498765598796) (lf 14967038111) (lf 14967038111)) (node (lf 3293443) (lf 1071975468972752984) (lf 3293443) (lf 3293443)))) (node (node (node (lf 738671712145571973) (lf 3178821) (lf 8781478916191355863048) (lf 738671712145571973)) (node (lf 90673421238059478307602444) (lf 10469212176) (lf 1107976775717650470) (lf 90673421238059478307602444)) (node (lf 44535388921925) (lf 131956428636256) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925227) (lf 1130531059214909452) (lf 1925227) (lf 1925227))) (node (node (lf 918828892453707908) (lf 3449251) (lf 76971183046668) (lf 918828892453707908)) (node (lf 93091568025198314593337364) (lf 963880277192015888) (lf 9076861042636729712710) (lf 93091568025198314593337364)) (node (lf 102762974726248130400518164) (lf 9298113871936450363438) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584194641) (lf 1107970730551590934) (lf 7584194641) (lf 7584194641))) (node (node (lf 47832446984211) (lf 918821190502998046) (lf 9002983963562884136974) (lf 47832446984211)) (node (lf 499755) (lf 8265006121918684200988) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 7527172407557188288576) (lf 1827037) (lf 1827037)) (node (lf 958569) (lf 1130531062167699512) (lf 958569) (lf 958569))) (node (node (lf 15101075613) (lf 900825489529700416) (lf 82468741349398) (lf 15101075613)) (node (lf 106115624304824) (lf 1008893186406088734) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892581) (lf 1135023662786642004) (lf 1892581) (lf 1892581)) (node (lf 3162383) (lf 1108015261108060268) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134610055) (lf 3440973) (lf 1044909887320621064) (lf 10134610055)) (node (lf 25841409253391) (lf 1134993975837704208) (lf 108857020432432) (lf 25841409253391)) (node (lf 1062970472097464460) (lf 7379517379178834346028) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110016824881924623227781164) (lf 137998239301646) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 9346855575561) (lf 286736) (lf 972854491232206860) (lf 9346855575561)) (node (lf 9002857885867424759956) (lf 123153758814224) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103366625961301253300994070) (lf 7527136372163099492404) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662547) (lf 1098968479434702884) (lf 16443662547) (lf 16443662547))) (node (node (lf 5972877333) (lf 12215148598) (lf 828743699055116308) (lf 5972877333)) (node (lf 1466539) (lf 963856090620674076) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 954868682575216704) (lf 6510321749) (lf 6510321749)) (node (lf 2072701) (lf 138004547862596) (lf 2072701) (lf 2072701))) (node (node (lf 29140078338053) (lf 105561572532288) (lf 747687702660694052) (lf 29140078338053)) (node (lf 12027664485213765386246) (lf 131953073193006) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315726437) (lf 738675560167014408) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 5460875831733246869512) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 7305586267904576503816) (lf 1597573)) (node (lf 100617059360903) (lf 1135019269370642508) (lf 90165322743844) (lf 100617059360903)) (node (lf 48933166964745) (lf 116561118134336) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986864231) (lf 1130537656016338952) (lf 7986864231) (lf 7986864231))) (node (node (lf 9597722763) (lf 3473755) (lf 6124985642184786214924) (lf 9597722763)) (node (lf 35737416622125) (lf 918828887084204048) (lf 1107986671322398776) (lf 35737416622125)) (node (lf 62127843418129) (lf 8265060173910305767468) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298240007368015970476) (lf 137998641954836) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12013723795) (lf 138546787147792) (lf 9076473702282449567758) (lf 12013723795)) (node (lf 135802102669479) (lf 6641602571436743295004) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401685) (lf 1135006070600597556) (lf 5973401685) (lf 5973401685)) (node (lf 1103514964915290292) (lf 1107976778201088038) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1269899) (lf 864785697394393132) (lf 9002983966861419020308) (lf 1269899)) (node (lf 12685058221) (lf 9297969747952281223198) (lf 12685058221) (lf 12685058221)) (node (lf 9298167940976408625308) (lf 8855401035659521736776) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1024097) (lf 138003205521488) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 74772159791112) (lf 1409392645)) (node (lf 15772016811) (lf 1080987068958376032) (lf 8560262117887677497380) (lf 15772016811)) (node (lf 128106595147913) (lf 131955086458956) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 1130504670935449612) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000834017446539126980612) (lf 3244397) (lf 6125057699778824273932) (lf 81000834017446539126980612)) (node (lf 12282405043) (lf 900819985864507408) (lf 1098997064119550020) (lf 12282405043)) (node (lf 16309215443) (lf 7527091332868290822190) (lf 16309215443) (lf 16309215443)) (node (lf 1080995317913796782) (lf 747682760361295894) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 954862087519248530) (lf 954848888547205148) (lf 828740402130911246) (lf 954862087519248530)) (node (lf 4362543157) (lf 8264952078723155656732) (lf 4362543157) (lf 4362543157)) (node (lf 123159866687700) (lf 8855392018564662329398) (lf 123159866687700) (lf 123159866687700)) (node (lf 135805122822326) (lf 130852286480432) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 10551960982613777399830) (lf 95668451393582) (lf 828744798566744086) (lf 10551960982613777399830)) (node (lf 8523341855) (lf 9298059819944828796958) (lf 8523341855) (lf 8523341855)) (node (lf 6510288977) (lf 9298167931624653324364) (lf 6510288977) (lf 6510288977)) (node (lf 3482023) (lf 1062977065811017832) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 972852292208853000) (lf 2617319431)) (node (lf 103915460010125) (lf 864776894657298448) (lf 101159633616944) (lf 103915460010125)) (node (lf 44535388872717) (lf 16107159664) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 1130534357749841932) (lf 15906726059) (lf 15906726059))) (node (node (lf 25840603766799) (lf 3416479) (lf 1107962482066325516) (lf 25840603766799)) (node (lf 134702591025331) (lf 963882476215304208) (lf 1108004263508508752) (lf 134702591025331)) (node (lf 121510599237781) (lf 963865986225324078) (lf 121510599237781) (lf 121510599237781)) (node (lf 7584161841) (lf 137999715532836) (lf 7584161841) (lf 7584161841))) (node (node (lf 118209782145171) (lf 1008893184392585246) (lf 675621311187435540) (lf 118209782145171)) (node (lf 1007679) (lf 7527172387765978988572) (lf 1007679) (lf 1007679)) (node (lf 1810587) (lf 8855337980866691924032) (lf 1810587) (lf 1810587)) (node (lf 7852597305) (lf 1130537659237564472) (lf 7852597305) (lf 7852597305))) (node (node (lf 123158188507292) (lf 918839882200670272) (lf 891795194960723990) (lf 123158188507292)) (node (lf 680003) (lf 95669054717996) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 1135024762298269782) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 1130538762373087342) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355901063) (lf 3211601) (lf 1107960283043332104) (lf 13355901063)) (node (lf 91277957943850287122169894) (lf 12080021520) (lf 134148203872304) (lf 91277957943850287122169894)) (node (lf 16040681615) (lf 819749698637578284) (lf 16040681615) (lf 16040681615)) (node (lf 139104127639757) (lf 972862741193359374) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44531361898505) (lf 94562496643088) (lf 1098955282677628940) (lf 44531361898505)) (node (lf 1499191) (lf 6346391615862070296604) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 9298023803242437673012) (lf 119311441748119) (lf 119311441748119)) (node (lf 16309182643) (lf 1130504672680280102) (lf 16309182643) (lf 16309182643))) (node (node (lf 3825377289) (lf 13691543628) (lf 1098959680723877908) (lf 3825377289)) (node (lf 2056363) (lf 94568603549726) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 8855446067257749012544) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054703804) (lf 138005084799044) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10773348927598900822020) (lf 918844288233209928) (lf 8560036937906308562980) (lf 10773348927598900822020)) (node (lf 14430052551) (lf 112162266251316) (lf 14430052551) (lf 14430052551)) (node (lf 7315693637) (lf 1130504670667014152) (lf 7315693637) (lf 7315693637)) (node (lf 3408159) (lf 639585919246123016) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597575) (lf 3457327) (lf 8707538817509052563464) (lf 1597575)) (node (lf 1035927981531652258) (lf 112163273293900) (lf 1098968476817063972) (lf 1035927981531652258)) (node (lf 44535120437257) (lf 138551351017536) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 639588121155059724) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624270987) (lf 3408225) (lf 666609716033650700) (lf 13624270987)) (node (lf 62125695688721) (lf 1135001672419213328) (lf 972886377069330500) (lf 62125695688721)) (node (lf 62128917192721) (lf 8855392013067104190508) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826572574767) (lf 972862741596012564) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46731190509587) (lf 13087260688) (lf 738668408778031118) (lf 46731190509587)) (node (lf 135801968320663) (lf 7527046286976412385308) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401673) (lf 8855301946572114755638) (lf 5973401673) (lf 5973401673)) (node (lf 8523800663) (lf 101163324604464) (lf 8523800663) (lf 8523800663))) (node (node (lf 10478164998020038606868) (lf 918828887084392492) (lf 9076861015148939018260) (lf 10478164998020038606868)) (node (lf 16980091053) (lf 7896026205547059920926) (lf 16980091053) (lf 16980091053)) (node (lf 6510338079) (lf 1008916276150272072) (lf 6510338079) (lf 6510338079)) (node (lf 925761) (lf 138004547862608) (lf 925761) (lf 925761)))) (node (node (node (lf 4630683653) (lf 3473723) (lf 1098953083654111240) (lf 4630683653)) (node (lf 26941055082509) (lf 123153758814275) (lf 9003056033251550101540) (lf 26941055082509)) (node (lf 127556839325832) (lf 123159530176596) (lf 127556839325832) (lf 127556839325832)) (node (lf 132506789404873) (lf 891789700288266252) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112710479093893) (lf 3244399) (lf 7305649320498383061004) (lf 112710479093893)) (node (lf 16308953267) (lf 100064014286864) (lf 1108015258624950340) (lf 16308953267)) (node (lf 1744981) (lf 864786794422992942) (lf 1744981) (lf 1744981)) (node (lf 7584211049) (lf 891797948437413910) (lf 7584211049) (lf 7584211049))) (node (node (lf 1237015) (lf 1080971123422527516) (lf 9076626824669780443150) (lf 1237015)) (node (lf 106115288719541) (lf 7896026204447548293148) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 8855401025763917086774) (lf 761939) (lf 761939)) (node (lf 7986913369) (lf 138005219033136) (lf 7986913369) (lf 7986913369))) (node (node (lf 12819095703) (lf 1008905279020490804) (lf 1107967979624464406) (lf 12819095703)) (node (lf 12819292335) (lf 8855355976573503766558) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095064) (lf 1135019264740130892) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211529) (lf 1099005862830047336) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764852231) (lf 3260743) (lf 1107960283043233800) (lf 4764852231)) (node (lf 1062952877763674276) (lf 1134992876326060048) (lf 1062950674377408560) (lf 1062952877763674276)) (node (lf 100344237589254090412032012) (lf 8264925065921484406828) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 1130538755796418572) (lf 1941613) (lf 1941613))) (node (node (lf 9961448981879765196810) (lf 3359103) (lf 7969822179145682452492) (lf 9961448981879765196810)) (node (lf 103916265447573) (lf 112158642372624) (lf 9076843038133824847960) (lf 103916265447573)) (node (lf 9003002018649834406036) (lf 1080959576537169966) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507124990184) (lf 891802896575283236) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 819742003734659206) (lf 1080971123556745246) (lf 7969669061156398088212) (lf 819742003734659206)) (node (lf 1548467) (lf 7896125283639350624284) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 7896125303430559924288) (lf 1826971) (lf 1826971)) (node (lf 729145) (lf 10402529348) (lf 729145) (lf 729145))) (node (node (lf 319523) (lf 963875879145463872) (lf 1062931982679932950) (lf 319523)) (node (lf 46734412161093) (lf 123156845821996) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 1135039055949430896) (lf 1892515) (lf 1892515)) (node (lf 3277079) (lf 5534653800828964536328) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1140924423) (lf 3391829) (lf 9076770936559321677832) (lf 1140924423)) (node (lf 131403384971431) (lf 13690830864) (lf 891813885987291192) (lf 131403384971431)) (node (lf 16040845455) (lf 8265006130714777223212) (lf 16040845455) (lf 16040845455)) (node (lf 132507057823949) (lf 1071941932995690510) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44533509398541) (lf 98960543219728) (lf 9076770938758344933388) (lf 44533509398541)) (node (lf 65424633159703) (lf 8855148809891132719132) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 8855337974269622157364) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566517) (lf 1130512369261789222) (lf 8389566517) (lf 8389566517))) (node (node (lf 1261038683465875464) (lf 15033720928) (lf 7969822183543728963604) (lf 1261038683465875464)) (node (lf 4362575925) (lf 112160789856286) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 1080969472141819968) (lf 6241755165) (lf 6241755165)) (node (lf 8523800687) (lf 138001997496390) (lf 8523800687) (lf 8523800687))) (node (node (lf 125906229436549) (lf 1080973869248479299) (lf 90165322580004) (lf 125906229436549)) (node (lf 15503909063) (lf 138550545711156) (lf 15503909063) (lf 15503909063)) (node (lf 6778560549) (lf 1130512367248523272) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 5534689829625983565832) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 548871) (lf 3326245) (lf 666607517010395144) (lf 548871)) (node (lf 8412526040113556504708) (lf 954875276826345539) (lf 1107975676205858852) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 117659958689846) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676901) (lf 1044920334828765192) (lf 15906676901) (lf 15906676901))) (node (node (lf 109960357789828) (lf 3408215) (lf 6051171644292049518604) (lf 109960357789828)) (node (lf 131404458745999) (lf 16912449552) (lf 7969885253729721565240) (lf 131404458745999)) (node (lf 130856783495310) (lf 7896107278036934131756) (lf 130856783495310) (lf 130856783495310)) (node (lf 139104127590605) (lf 738675560972320788) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10035389090457605734408) (lf 112155286855696) (lf 6789068429939049660430) (lf 10035389090457605734408)) (node (lf 93696104730989123407757334) (lf 112160655638556) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191327264458147414166) (lf 918833288486420532) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 134706483601589) (lf 1044926383417786406) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1269787) (lf 16912449603) (lf 1062930883168206868) (lf 1269787)) (node (lf 4094009373) (lf 10604232734) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 9298077857433082495048) (lf 15101304989) (lf 15101304989)) (node (lf 8523849793) (lf 1071965573368102982) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 1597587) (lf 3309873) (lf 7305658325498614562824) (lf 1597587)) (node (lf 3154485291) (lf 116556688949315) (lf 8707755005684329529380) (lf 3154485291)) (node (lf 48933703852041) (lf 123158724870216) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257831) (lf 738675560435449868) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740957888523) (lf 3309923) (lf 9076464693983683182604) (lf 24740957888523)) (node (lf 11216124835161333678124) (lf 864790088797028368) (lf 118753162035268) (lf 11216124835161333678124)) (node (lf 101553901350691461164236816) (lf 9298167914032467279916) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194347) (lf 1071941933398343700) (lf 16175194347) (lf 16175194347))) (node (node (lf 99516339626131) (lf 878296495806578716) (lf 9076536752677232869390) (lf 99516339626131)) (node (lf 9076653869361651826838) (lf 9297933718055750565916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729173) (lf 9298059833138968330294) (lf 729173) (lf 729173)) (node (lf 69826975031351) (lf 10402529328) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14832345237) (lf 1080958476085649452) (lf 7305649325995941199894) (lf 14832345237)) (node (lf 4362592287) (lf 8265006123018195828766) (lf 4362592287) (lf 4362592287)) (node (lf 1843423) (lf 8855392030659290234956) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 138005219033168) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 7969822176946659196936) (lf 10000375941)) (node (lf 90673421238059478307651620) (lf 131954482593904) (lf 91264834207782) (lf 90673421238059478307651620)) (node (lf 1925323) (lf 131955757547606) (lf 1925323) (lf 1925323)) (node (lf 128108541542600) (lf 972862741059141644) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 918828891447050372) (lf 3482023) (lf 9002749775282748817420) (lf 918828891447050372)) (node (lf 64325255864357) (lf 1135012667535654928) (lf 1107994367903793222) (lf 64325255864357)) (node (lf 102762089264516544363790356) (lf 900815591442022446) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856716849) (lf 1062934734277804054) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3691175943) (lf 13087522846) (lf 1098956382189256718) (lf 3691175943)) (node (lf 12886417588) (lf 7527136358968959959068) (lf 12886417588) (lf 12886417588)) (node (lf 1007711) (lf 9298239977124063477814) (lf 1007711) (lf 1007711)) (node (lf 7986815065) (lf 101165472284728) (lf 7986815065) (lf 7986815065))) (node (node (lf 12953313437) (lf 918834384642531382) (lf 8560117995003019984918) (lf 12953313437)) (node (lf 11806208975238779568176) (lf 963857190132301854) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843843) (lf 1008922873220038740) (lf 843843) (lf 843843)) (node (lf 3457291) (lf 1130534364192292972) (lf 3457291) (lf 3457291)))) (node (node (node (lf 10134560903) (lf 3457353) (lf 9002902895471056437256) (lf 10134560903)) (node (lf 26941189316623) (lf 900806791724777488) (lf 5369266224) (lf 26941189316623)) (node (lf 120960038027404) (lf 7896017206044386557996) (lf 120960038027404) (lf 120960038027404)) (node (lf 62129722466349) (lf 747682759824424974) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11745222791) (lf 85766403489808) (lf 972854491232108556) (lf 11745222791)) (node (lf 134702322458773) (lf 1080981565829988368) (lf 9076897092324469669996) (lf 134702322458773)) (node (lf 65426915254295) (lf 8264961099116549947444) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175169768) (lf 1044925283906158628) (lf 16175169768) (lf 16175169768))) (node (node (lf 7896026205551422750854) (lf 11544059948) (lf 7305649324896429572116) (lf 7896026205551422750854)) (node (lf 1564843) (lf 8265096193911231774748) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 8265096213702441074752) (lf 1663131) (lf 1663131)) (node (lf 2072827) (lf 127553751547972) (lf 2072827) (lf 2072827))) (node (node (lf 1400995) (lf 1135012667535679552) (lf 9076870023447705403414) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 109962840309806) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 698139315229851656) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 7969624018563054534664) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 675614714117668872) (lf 1138821)) (node (lf 10847144907794593103878) (lf 1080976068271767619) (lf 7969822192339821985828) (lf 10847144907794593103878)) (node (lf 57729796874311) (lf 12214845494) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986815079) (lf 1071941932593037320) (lf 7986815079) (lf 7986815079))) (node (node (lf 1138699) (lf 3359067) (lf 7969633027961332547596) (lf 1138699)) (node (lf 1071961176664260750) (lf 819749693805658128) (lf 972878680488017976) (lf 1071961176664260750)) (node (lf 44535388905489) (lf 900814491930394668) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007368016167116) (lf 828747553519894548) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10134659219) (lf 117660831105040) (lf 675618012652552206) (lf 10134659219)) (node (lf 105015777091751) (lf 138548935098396) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 9298167918430513791028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041812513980628) (lf 1071947981182058534) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1286299) (lf 783720904101576748) (lf 1044916484390387732) (lf 1286299)) (node (lf 12953559213) (lf 7379508364282998194206) (lf 12953559213) (lf 12953559213)) (node (lf 16980353229) (lf 9298113886230101524552) (lf 16980353229) (lf 16980353229)) (node (lf 8523751521) (lf 1107994370387132486) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1409359877) (lf 3506485) (lf 828737101985349640) (lf 1409359877)) (node (lf 11611234443) (lf 117656200593475) (lf 1071946878650286116) (lf 11611234443)) (node (lf 99135164195684672269221896) (lf 116561923440716) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781959) (lf 85221546786828) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217707533) (lf 3309929) (lf 675616915288408076) (lf 42334217707533)) (node (lf 3691421747) (lf 1135006070465789968) (lf 135247849717828) (lf 3691421747)) (node (lf 14430150867) (lf 1135001672554086444) (lf 14430150867) (lf 14430150867)) (node (lf 16175194287) (lf 1107970730417373204) (lf 16175194287) (lf 16175194287))) (node (node (lf 117110136348821) (lf 918823944650850332) (lf 1098956382188994574) (lf 117110136348821)) (node (lf 3825655861) (lf 7084360458003596869660) (lf 3825655861) (lf 3825655861)) (node (lf 119311441764553) (lf 8855355989767643299894) (lf 119311441764553) (lf 119311441764553)) (node (lf 135805928259766) (lf 138004279394352) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1302559) (lf 94566456254508) (lf 9076536757075279380502) (lf 1302559)) (node (lf 8523341879) (lf 7822320294045380313118) (lf 8523341879) (lf 8523341879)) (node (lf 1826975) (lf 8855401037858544992332) (lf 1826975) (lf 1826975)) (node (lf 3326211) (lf 1130537661385048152) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3195205) (lf 9076626821371245559816) (lf 1105927)) (node (lf 95119232770189) (lf 774704900767711248) (lf 1071947978161913894) (lf 95119232770189)) (node (lf 59928820162635) (lf 138553498501216) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449976939) (lf 1062934733606715404) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 3187075) (lf 972854491231944716) (lf 1171471)) (node (lf 93091568025198314593222676) (lf 1080973869248479248) (lf 1044953867785797712) (lf 93091568025198314593222676)) (node (lf 134704738771155) (lf 954858786970566702) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584194609) (lf 1130538756467507222) (lf 7584194609) (lf 7584194609))) (node (node (lf 47832447049751) (lf 954849988058832926) (lf 9003056021156922195982) (lf 47832447049751)) (node (lf 1007677) (lf 8855301932278463594524) (lf 1007677) (lf 1007677)) (node (lf 1810643) (lf 7822320312737077985344) (lf 1810643) (lf 1810643)) (node (lf 958553) (lf 1062950677531951160) (lf 958553) (lf 958553))) (node (node (lf 12886196380) (lf 900825483422752832) (lf 1044917583901917206) (lf 12886196380)) (node (lf 565315) (lf 9298239963929923944478) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 9298167937122211463254) (lf 1925349) (lf 1925349)) (node (lf 3211535) (lf 1130538762238869612) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208351879) (lf 3457357) (lf 1062924286098538504) (lf 11208351879)) (node (lf 34637770711055) (lf 86869874556944) (lf 118753162035248) (lf 34637770711055)) (node (lf 129757137707148) (lf 7527091331768779194412) (lf 129757137707148) (lf 129757137707148)) (node (lf 139104396091627) (lf 891797947900542990) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 26939175854093) (lf 1335312) (lf 1044912086343876620) (lf 26939175854093)) (node (lf 9002839869819446395028) (lf 131949851967504) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 7822284277342989189172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662515) (lf 1107975678689460260) (lf 16443662515) (lf 16443662515))) (node (node (lf 3825393673) (lf 12886237248) (lf 81368424251412) (lf 3825393673)) (node (lf 1466523) (lf 9298167905236374257692) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 8265105220901695832128) (lf 6510321741) (lf 6510321741)) (node (lf 8389566573) (lf 130852286480452) (lf 8389566573) (lf 8389566573))) (node (node (lf 55528894341157) (lf 107215269642304) (lf 7305658340891777351716) (lf 55528894341157)) (node (lf 12027736542807803314182) (lf 11677974574) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852597349) (lf 747682759421771784) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 5534662808028219293704) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 675614716265152520) (lf 1138823)) (node (lf 127005875364007) (lf 112158642372643) (lf 972867685371641892) (lf 127005875364007)) (node (lf 57729259986953) (lf 117660629778496) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927751) (lf 1107970729612066824) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476770955) (lf 3539291) (lf 666609713886167052) (lf 11476770955)) (node (lf 26941189365777) (lf 954857684640038928) (lf 9076770962947600744504) (lf 26941189365777)) (node (lf 62128917192777) (lf 8855355984270085161004) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298226494919463764140) (lf 891797948303196180) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161207443) (lf 8456003600) (lf 6125057700878335901710) (lf 14161207443)) (node (lf 135802102669463) (lf 6715389547731715719196) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401685) (lf 7379562420672666271798) (lf 5973401685) (lf 5973401685)) (node (lf 1135041811574325428) (lf 1130538757541249062) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1286173) (lf 864785690951942188) (lf 8781695095570539806740) (lf 1286173)) (node (lf 12685058205) (lf 7084369466302363254814) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 9298122893429356281928) (lf 1826911) (lf 1826911)) (node (lf 1024065) (lf 127553751547984) (lf 1024065) (lf 1024065)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 972852292208689160) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 1135030259721961507) (lf 8781623046772594769956) (lf 8633859947400709554314)) (node (lf 128107668906121) (lf 138552156323916) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 85221546950668) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049483) (lf 3309933) (lf 738667307924226060) (lf 95118293049483)) (node (lf 12148170899) (lf 918834384642424848) (lf 1108004263508508740) (lf 12148170899)) (node (lf 14430134419) (lf 819750798149206062) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 85222217875478) (lf 1974385) (lf 1974385))) (node (node (lf 954862087049461892) (lf 963856087936163868) (lf 7969822180245194080270) (lf 954862087049461892)) (node (lf 4362543157) (lf 810733703289798684) (lf 4362543157) (lf 4362543157)) (node (lf 119311374647496) (lf 9298113876334496874550) (lf 119311374647496) (lf 119311374647496)) (node (lf 1112522164304265398) (lf 134150821412912) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10551960982613777399822) (lf 95665967882286) (lf 82468741185558) (lf 10551960982613777399822)) (node (lf 12953575607) (lf 900806795349000222) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738600517712) (lf 1008918475173527628) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3514795) (lf 1130533264412213352) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 1044909887320522760) (lf 4764803079)) (node (lf 130304812884133) (lf 900805692213133328) (lf 891813885987192880) (lf 130304812884133)) (node (lf 59928820162573) (lf 16912466044) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 1098963530625744908) (lf 16040943819) (lf 16040943819))) (node (node (lf 81604190059559036492267526) (lf 3473789) (lf 828739301813977100) (lf 81604190059559036492267526)) (node (lf 134702322573477) (lf 1008918473160097808) (lf 1062977062656868432) (lf 134702322573477)) (node (lf 134704738771093) (lf 8855446057362144362542) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129454063665) (lf 828752501791981604) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118208171532423) (lf 1008913529518686238) (lf 6789077440436839301140) (lf 118208171532423)) (node (lf 417835) (lf 7822320292945868685340) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 9298059838636526469184) (lf 1827027) (lf 1827027)) (node (lf 7852466233) (lf 1107986671322202139) (lf 7852466233) (lf 7852466233))) (node (node (lf 15033958558) (lf 954868685058244672) (lf 9076689879462610255894) (lf 15033958558)) (node (lf 1630403) (lf 105564659515436) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 9298240000213807661152) (lf 1925351) (lf 1925351)) (node (lf 3408145) (lf 1130538762775740532) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13356032135) (lf 3244369) (lf 8560262102494514708488) (lf 13356032135)) (node (lf 91277957943850287122169870) (lf 12214255632) (lf 135247849717808) (lf 91277957943850287122169870)) (node (lf 16040845511) (lf 7379562415175108132908) (lf 16040845511) (lf 16040845511)) (node (lf 139104127639725) (lf 1044920335231418382) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44533509398543) (lf 107213926793232) (lf 1107962482066587660) (lf 44533509398543)) (node (lf 31339772698647) (lf 6641539521041959993372) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881991) (lf 864790092957876276) (lf 122610110881991) (lf 122610110881991)) (node (lf 9224480056519836713138) (lf 91269867536422) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5972860937) (lf 13691805772) (lf 828743699860488212) (lf 5972860937)) (node (lf 2056347) (lf 98966650126366) (lf 2056347) (lf 2056347)) (node (lf 8389369941) (lf 9298167925027583557696) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054572732) (lf 135250333057092) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88255274414894044026257412) (lf 954873077803057219) (lf 828752495148138532) (lf 88255274414894044026257412)) (node (lf 15503794375) (lf 116560312827956) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 85221278515208) (lf 7315693605) (lf 7315693605)) (node (lf 3440927) (lf 7969633025762309292040) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204363) (lf 3506479) (lf 9076473698983914684424) (lf 1204363)) (node (lf 1035923583015338118) (lf 963886874261880899) (lf 1107975676206022692) (lf 1035923583015338118)) (node (lf 57730333745221) (lf 12885934144) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 698139315498287116) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624500363) (lf 3473761) (lf 7969660049559096819724) (lf 13624500363)) (node (lf 35737416605713) (lf 94566456066064) (lf 1044943972181000260) (lf 35737416605713)) (node (lf 12396716473473078755400) (lf 954857687458938924) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13503584177088541573222) (lf 1044920335634071572) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 3557007381) (lf 711654507528044572) (lf 7305649321597894688782) (lf 3557007381)) (node (lf 7010591510958326464662) (lf 7822194192156302082076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729175) (lf 864791192469504054) (lf 729175) (lf 729175)) (node (lf 8523800631) (lf 10402431024) (lf 8523800631) (lf 8523800631))) (node (node (lf 10478164998020038606860) (lf 918841537910636588) (lf 9076897043945958047764) (lf 10478164998020038606860)) (node (lf 16980091037) (lf 8264961087021922041886) (lf 16980091037) (lf 16980091037)) (node (lf 8523604055) (lf 9298239987019668127816) (lf 8523604055) (lf 8523604055)) (node (lf 794689) (lf 130852286480464) (lf 794689) (lf 794689)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 1107960283043069960) (lf 4630814725)) (node (lf 59926672416805) (lf 123158389571680) (lf 9076843009546522525732) (lf 59926672416805)) (node (lf 1044953874296258696) (lf 131955623329876) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789388489) (lf 1130512367516958732) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112711552835717) (lf 3260783) (lf 738667310071709708) (lf 112711552835717)) (node (lf 16308920467) (lf 900825483422728208) (lf 972886377069412422) (lf 16308920467)) (node (lf 64327403610181) (lf 7527172397661583638574) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856913489) (lf 85222218137622) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080563219) (lf 1134992876326379548) (lf 78070694838286) (lf 2080563219)) (node (lf 105565532897460) (lf 8264961085922410414108) (lf 105565532897460) (lf 105565532897460)) (node (lf 761931) (lf 963870384271835190) (lf 761931) (lf 761931)) (node (lf 7986913337) (lf 101165472186424) (lf 7986913337) (lf 7986913337))) (node (node (lf 14966579351) (lf 1080962877555081268) (lf 828744799372115990) (lf 14966579351)) (node (lf 12819292319) (lf 918821193858514974) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 8265105231896812109908) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 1130537662458789992) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617434119) (lf 3293511) (lf 891787498379329544) (lf 2617434119)) (node (lf 1062944631225090188) (lf 85770362912784) (lf 1071957873766367280) (lf 1062944631225090188)) (node (lf 100344827939109294114947084) (lf 783720901618548780) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930667) (lf 698139315632504846) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9961448981879765196806) (lf 3383707) (lf 8560117989505461846028) (lf 9961448981879765196806)) (node (lf 101716973625493) (lf 1008922871206674448) (lf 9076861052532334362712) (lf 101716973625493)) (node (lf 1098999269653364884) (lf 1135002772065714222) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507124990184) (lf 1130512369127571492) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 963857191810515078) (lf 1134993975838007326) (lf 9076473705580984451092) (lf 963857191810515078)) (node (lf 1548459) (lf 8265060165114212745244) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 8855355995265201438784) (lf 1728715) (lf 1728715)) (node (lf 7047159865) (lf 16844980292) (lf 7047159865) (lf 7047159865))) (node (node (lf 352291) (lf 1008911876090257472) (lf 1107967979624726550) (lf 352291)) (node (lf 97926681115943860034904130) (lf 131952938975276) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990891) (lf 10402881584) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 630578717843881992) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4899086345) (lf 3424597) (lf 8707908112678497615880) (lf 4899086345)) (node (lf 131403384971407) (lf 14227767312) (lf 101160439021624) (lf 131403384971407)) (node (lf 130856783528134) (lf 8855301941074556616748) (lf 130856783528134) (lf 130856783528134)) (node (lf 132507057823917) (lf 1130534357884059662) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44533509398537) (lf 100060054863888) (lf 9076842996352382992396) (lf 44533509398537)) (node (lf 93694038668630720082395158) (lf 711654511487467548) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441649815) (lf 9298059832039456702516) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852433461) (lf 91269867634726) (lf 7852433461) (lf 7852433461))) (node (node (lf 1261056275651919880) (lf 15033172035) (lf 9002839851673342902292) (lf 1261056275651919880)) (node (lf 4362575917) (lf 116558836432926) (lf 4362575917) (lf 4362575917)) (node (lf 8389369885) (lf 1135012667670364224) (lf 8389369885) (lf 8389369885)) (node (lf 115457101795695841518534718) (lf 1044943975603830854) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 810742502000967812) (lf 1135017065582231619) (lf 972867685371478052) (lf 810742502000967812)) (node (lf 14430036103) (lf 12080627764) (lf 14430036103) (lf 14430036103)) (node (lf 15906709733) (lf 85221278613512) (lf 15906709733) (lf 15906709733)) (node (lf 3178789) (lf 666607514862911496) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p34446 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcc1f2940f0982518c91882e322d151a623d912104ce47f2a1cd22d28c248a4312946928724832a34d22d28c2519e0bd9228a8cb1fa43fa53a3a746213aa31c03307ca503c25e92310c021cd2a30c62507ae10c420084ff09fa46a49198053287e1f0c3e0884111322314407946123e2077430e82fd0421518631283d70862100427e923303ca087c32482650d6e1abc917864f0c2a1a82111d22d2442088c915545f82de46a2a2ec1dd0c3e0842a2dd3b323e151663139368a8af1d149194223a87a088c91994558c364ee2a27c4bd07ca4852111d43b23e2015ca1e80810f82226441382232352513c18a816f2419514ea1e93b8a8a3235444e85b6a89f189ca26c1e50441088e31381e526d20c74906822304ca47f4a25c6cf28930f14155543b80ae50f4a1d8080a88f099c107544587a2077430f821107e20bd42708732a887215ca20c8cf0f7650fe040943d80664852a1dc7c3108221849d95439a6d205c48d4543782f64832a1ac1a3008e0332a19c3d10c36138c1f854318e9a48c2a17c3170a021cc2a16c62928571d34a14d34f2461509e9908858a84b48c42619168a847003400c84d705c604daa10c899101d507e9e6884ca83b1d04919541b8bbe1ad227ac4fb09ea15a2a0cd3b1282f4e344545415862e48caa09c269041d50462ef870ea81f0f3c2fc84bf07c91436420886127610fb61e883ec8a17142c2ab850ca81b13041f2540b8a720fd429a540980a600cc1f18081089605a407980f922d24484a0290bea80f011ca02c1a327794fa617e93e8a80700c401690bea803186c27483f0a7ff22643e043278c5e01ac2004325864a0d9419353fd80824f1a9fdc6010c8d4dfe0ed937ea7f31c3c15c8698a7d307749f453f7808a4fd60358088a7e720349f8c8c90fa14fbe27f8400a7db0044006815ca7d700340af53e98c26017c10847dd91821f72179c43701150bbe179835d05dd4f9e2d583f50a094c7e03b931e82cb01040418017018d05860b2801902c11c5e22284808e27043c09846998e2e174438946958d32173c34a53e591ae205e4638816a7c71bf437f8d6a813b121c23f809d01d54f8642b93b2a7bf089c13b53dd812a030a188c311061a0de29edc3bf0782088a9ecc3bd063d4f5e2f38028a7ab043c0af53d38b9a4f462e786b4a79f210445853cd919e215c9d841f383b600dc12181f2a79704bc17653c9812a03aa9e3c095018d1cd637587148e631cc42ec8734a78b07943188222a7870ee499a53c1a4ea49c43a9926e906b233441a53bf84ba098c11780c4a77b025406253bb832a063c06253b980ae4e629dbc2f904214ed600d85e8a767187c9d8c3d107dd4ebe1e8806307e14eb615a8378a757079431685e8a753228c3dd53a78b4e12029d2c62d00d2087a7f5c0fd01fe3faa570cae1155e1bec5554ae18dfa1bfc5704801810220049d1c8d10f7920964648824a74318ec107939f914622a29cec8cf10414e6e9c68872a7330f441f7808110ae233c3dd5397845a0a2243fc8cd10fd4e562f487690de215a29c9c6210c85232e199833b1a2d1ece3d988caa7230f3c1f143eb87a20faa9c7c7ff271b233c42b538b8aaa159c233538983b607ca9c3c06701094e063b49380a70b0b541bc5383879e17c420d83e2a7031bb42b4537f858a17cc01d81f4a6fb08b404d80eaa6f71c343bb40cd821e04ca064c0c9001e03329bcc49302094dde2c48466a6eb062c1d6814303694dce38487030bd14dc6277936fa6361fda9b6c7930f0237629b5cbcd0f062f223bcc58f0ef104d63b387770ef21bac30285e8811b04d4008813a81170234006808a8f57019c04547a980161eac3d447e3919a1f8a9b4c1e5062608829b3c5f303e54d9627e8400a6c7026c13d80eaa6c3075c2c381cea6bf0af41bc535d856a0c829adc1bb01d6007c0af535988621b929abc10f02c539fe2c485689173233c45c4e7d9cfe39f42b453559132214a9a9c1bb02ba007c075535191a220029a7c6eb0e654d361618340900f04441bc47b18f62201a050c19501414d2e315863305154d262c19339888a119a3f9d3390fe54d1e3188220a68b07941115343871a0f329a0c11502b94cfe087815ca67b1114242533b81d20a3a99cc8df11354cde096812900514cd6116828ea667162426d533186560f32997c1e50c66088a996c85111921f2a45ac8c911694cae375870ea6534ca46eb8685194d4ca6340868d19494c9e2c18466a64b16141cc93238ece1de2990c8d1109d4c7e3198220800f001c00085f50cd60f8c45a88c910a1221646f8884a63b1fa444e481591aa205298dc7b311114c66429889910094c5e1c79308a62b20b446687eaa627213c46888aaa6231ecc41a8302a61f08b4145464b8b9a1cba324c6490b9a192a46cc7b711b14c36314872ea617079c0f48378a61308b413052f987464be23dac7b50fb20412983c8450fd323543f4482b91aa20aa982c3d907b615a2981c51509561322980c2d125f94bfe15a92fd845a0e541bc52fb831215fc0ce47b98f72221427752f9855e0c0a97bc7ff1147233c40447a78f4e228c2e5481d918e207240dc8df10354bd6087802889bb12bc26e48d391aa234a979c8df0fe54bc647087fb91421fea46ec8df11b91ede3db87eea5df0624055819f25db0414975c7e911aa1f5a974c44708fd) (ReplayFast.packedGroup 6 0x233ca1a884d289d51a630f81dd287a0f4404094690f7a1f0491988d111321404427880f289e5174066853505ea07240b054c58bfe194436d8692a89f514ca2754c18b7e4ec23e5c2f728b9088e915822320461f2ca10c4350115505602180848f971f2c111902324564884a608083284251648f8941523f9508611190232456020c021916905e648a40b691a8a82b187c03181dd001e004402090bf01de44840dd80eb02ba4ecc13282f52842217a3e5c223204648ac3e59414a8df079498f47cb8c4a10d49fd86490c8e48c490a86b70bd617fc1e7922d011200ac021804122d242fc261845907ca214c4288899119222dc3e5946f048247f2a37c66b016a193c048946ea9870224021816b22d152ee04894baa8c705cc9145415a4420f44111902324565304a6191a928b247c4031861f011610dc914808300220104a0a90bf07e2216c46487d128c64fb40d781bb224247f4048826701ad518e18b9462a987022c21b9229297f05b4a5f541589c2138ca0a8162a98348340458437245205e4a5fd169297b010c04154bba96e50caa5cd3b1296f036ca5ad3f110b55086a108212a94f188c32154a18abe15642825461909e23440319460a9170104041547b841e0aac9ced39d1011143630f80630a19502602080848fb7233c3ed4223a456088ca4594a729464834a0494a123524fbc914817722d2011ca5a947b246152d62fc9214a943529c8fe80f329424482a3ac6250bd6079498f8647062a10c4a3a54b38b8616fc17b8210a94f4884a5391fca96347c4286945ca8a7135ca299214a94f03cc07c9121217e529c914817b02ee05c490691692352011c0d181bb0e264cfc19e81cea94f03e485f80f3224250247718ee1294e4834a549233291a47c40f2862726d2087c11091a9050209ec184816906f245a4a57c3cb05ba0d1aa54c5eb242a17e491886eb295245a40b491a9037652b628094ab862e0582a54c2e309ae1c52a53c16f02ea46a48b481bb008e068c08780cd02be14b40e854a5862e0d120dfc581037e16f2a51c16f02f646a49f79228a93b193c335549b83460312a4bc4e10e61502603e94092917527485f5409a93650248fe54858346073aa04d48b24425024919949723e218740ee94a1235206ec9e48265041e202c468884f27de48a4a429214a7df18941eb93eea94318941eb8ee31dc205c40b4922922d210c4a028401088a11e42788569293f16ec26a8538a92f527485f948b244218941eb949726d248340bd922927df10c49f7549d81f247f2a4bd49729374484a4cc0f323f9525e8d4948b244247f40b88169245245a42188047034650149ee864908f6525634286e2a91f176c2ee8028a917522ca4791f0a9270f4417e940128ba5246a10885ea91f502491991fd291b077430d805701e64484a46885f1132203ca2e820f05ea0bf413293532351522ea04923300ae47f407980f9224242fca46885911a2213ca1e83d10c4e07947718ee1291648349b491a9043e08840b483bd04f60c248b48379008e068ca2782dd0275523630d93b0a81347f40799121281248849b29229286e05c48d48503062e06ec0b054838b5615a2a04d48323e247f4a1e861f07a201540ee80f301f2502489090bf241a5234a2e820f05ee09948d481bb2791523640588d1109e522e0b78175235245a408780470346513c099540981f242fc07991210c3e01540ee8623287a4854a439425041e09949d98857119e1eeca04542581f242fc1e8880b10222344420884f10c20f8c1f283f108961384a02934f284952262619230a8130f4402a935323524ecc0b4885922d22344023884f2811521e1e8805505ea0c5ca2e91a91016202446888cf109e1eeca048169008e45a2a42c033079e03e485f83e307ca112c260940522d14d961eb862308624d92a41c1e50c46088418a831d28ff517c90654738c2e4ec2a02c04701e65014890469f8346011c0624223a4561a7c111450d8a1a2042a34c05505f20844a20d4411011514e2fc92308d3f51a42e085bf0bd651fca29869f28e951b63778378a8d316fca2985c328da47c402a943f0f8222644079468a8db514c31281e528da17042df85eb28fe514ca33869f8c4a0f5c21884010c8213f427f86b70db648cc8d4922f00a650fc3be87c128e61a7aa40c5bf2771514e91085bf28a551fe91685f5242951f6040817b02e205dc0159403241a46a48b4947b83460b8c38954798e7248c2a3bc169235151d69198743245151ce44c88c2a8e31ce4919546190b24ecaa1cc1712451088e91582232872510c914946128c551be917847b2241518e3a19232a76f077402a861d276d5186a21922928c247c402a943f0f7a2344427817b241a518c90a54618c4a0794a30946da41a51ae18a8220a8c3510ca33545b879e00cc1f254438c4a10c4a1dc5ff0c8d50e6915922128724834a21943b23e1515e30f93b8a887015c1e881e50c4e4da48d48221062a48cca219400a873015ca1e80810f862104430945b0eba48a4a1c9456a82350443475439a87205bc0ba91a922d214049ab5439863a517a111d22b245a088ca309229287247c402a943f0f822264407946b05ea01540ee862528da48cc30e9469841e51a4917826923f951b639786eb0e9e48c2a31c3cf28c551ae02a81dd0f822264407821104161864a34922ea8c7)) (q (ReplayFast.packedGroup 6 0x240b4916905c650c2279c2d3241a06a48f892210012408c27991a910125072427c6112831202602b80090c2252b4a5281bb0786448407982670daa51ea279d023001218dc21e8169101245a20d4d2212046002431b82d3241a13cc0d491a889e70024910902300ae18dc09e816909e645a227dc63128d50b4e3ad8008835310f40d4428184a60de20d4c0570012105c30883d1062601cc0f2884f09c20fc442b88cf0f7606a48b4810f09f6015c7718ee1293e13d498282d30056500c04c80288353015c0048417062601cc7718ee1005e020407980f9224242fc0dd935326824d8c140837903520f2c0e7484f82c206ec89080f3159a2ad4390942f24650f8e01980090be20f3c45588af11a2226442787c107c6020422580f9280a42fa410c4fd0cdb19b491944f3887a13ca27cc009283a00243188315285513ce910949f101213cca1e8009244218441e8841709c20fc442b88cf0f762164468884f03ca3b8c770944f010214e407980f90b4a448485f93050a1e01bc04a8047096e00a2279c809293e3b8c77084f909e615a4a1e82d3801218441e88417101213841f88857119e1eec42f8899115e020407c90bf280a118c1694809801214dc26b94308fa31f0c9e7863a8cdb1d040044615a79e1f0a169d22d044717b4365863a801347f411184030012408c169806b245650548b49215079e1894336943e801348ac1698223001246a403a93ef10110026004861505fa48cca1c800905ea2a84169400985a6088c9159215084248a400491a908ef01d49f74009844648ac8fe87d1242a108491483cf0bfe48b430092310bd6185402a81dd05a6100c7718ee1104201c489082670416202c46888a502d245a4a4f80092466187437485cb0c9e48bc1ff853708ee11c4268c4d10ad1002691587d1242a088c21092290bfe48b436780089043088c91587d1242a108491483cf0bfe48b430092310bd6185402a81dd05a618941eb84031dc63b8420093650b5613c4919861d0dd2084440588d102d222948b485cb293e193c2b48471245d1f4611187d1101348a4210921488f311e42b447d18fa248cc1699441101201d48d4816922d2508ca3c48098c2a077402a87d124661874108881110822314111840324560b4c31286410d6e0f5c7718ee108024fbc2d584f1235205a48b4949f0ad211cc2389121245e099ca4447d18446100c91582d30c4a190435b873d235250e4004c61500aa0774169922b26ca0024038949904151cf61eb80750a061002004c80d11921f4440488cf1042202c468884f0c2a015491582d30446100c9b2943d09fa005c006807500e246a489080f304ce036c1548009012208e40b490bf0a6e45a40d184bd28a6032c90a844b07cd18568f886152046510491582d30c4a088c20193fb246201dc0f28221062a48cc39e94868c2b0b4c03b922b0c4a5104111840327f648c40f28221062a48cc374821f04ca19243239475242a1adc35785ff079e48bc91686150c9e1a8445d88d1114a172c03f88eca883517ca20916900860b4c111840327ea517aa20d441245205e49065441a4560b4ca2f806b27de5102a4cc2672241517e90682d32046517c811920d2456528c169545f80ea517aa44c77d0d49521e179922891670f0c0e7448791a222ca241c4830ab2121aa12c1af02bd0b4e910822305a6509491453d981b61f3646787cc917b232445e42d3a4560bcc1694853848217d422c949c8cdb088c201922b0c921adc32393fb0bd617fc918922d048211649ec8853113222dc3b7866c85a70b4c811539da73a0aa2a3dc1dd28f551fe350881110822312a38c08f01b54f6690a85eb27b200f41f354698376057aa20d20d0446100ca6191a8a87f502485f42d385a6088aa12c407242920de46f883706b10b4e20592148447088c1698071224201ac8118075235201dc8f8804f287247f40ee80f304ce50fc3e08899101e511c105861d05ea48cc550c4fd0e610b4e111922b24422a84169806923e2019489091fd04ce013c03391a90c3e07741e8800d002e0bcc91484e507e2216442f88d11132213c407821305ea0d0c90a816d22d20b8c918940f097e17e401c83df217e112ca4d42d3a456088c91082d323e2187c811942523fa01b4890804f01e65104a23c1dd288d50968fe82d323e2013c8d49221204651a4a4992330c4605c4914943d02d245a403c861f15420f44006801901f242fca5481a302664854a279487109a5094467945d10ae05241f85469a04646a4a1e82d3244247c402780810c3e0f443e187c110822264430880f07e20524a2e5467a6c2075ca31c5a70b794f86375872ca7b31804a44921485a7408c03991a9287201bc890807323522a843139221009e006c0068019287a05a48b4942327b2526416953d9a4620c54a3842d387a23b8c7708343068a087416982dd077209941bc827d245e51cc42c885b11a2232442787d1289e036c0998091034642fa550d22128ce483403391a928c601a48f880652242019c8d4920d07a2013c0068019002e10dc0b5916915424f848fe88cf01de213485f81a3242a04cc06284bd28a6112c1ef4aa180d247c4906806723520bdc032912123fa2ad4133833915422aa415a93d8a8cf4834910902328ce4834027800d28fe01cc03691f1224250f41e8817522d251a407693e1217e) (q (ReplayFast.packedGroup 6 0xf4455932107c950b68928747224d50ae2248484a80350043bc48ed80b623b2a14c613041d508e43b84a4a83b17c431d54198c561002a09c6110dae4ec4a00d39b09494fce36b86c724754fbe3bc93dba92248a29e7c61d28f54ece22a9382a74b00d4260845507c14dee02e9352a65f4cbc3bc5367806a1ea29b1c5570abe12029adc6db0c814d4e3bc861f04ce4cba9a3c0db27e6083a997c861280a083a97cc62d043d23562a688d4a5df47ec36b9224a17f169c38b4ee185ea0582472c6330801237e312840091ab154424048d180c65112467d3051dc123361c392ee9193184c9b148c780da4d4a460c06d26b5229e02888ec90a71aec42948a180aa511a44cc05f2965225e0319492912b0f44a0047cb80c61f2a0edc1db26cd224e3b3937a833b06240ce41b1831606c20dbc18b036d1dc63b1877083ef076c0fb41f183b607c20fac1db03e9067e0c4819e834306240d04199831206620cdc18903350f7e1e783de87c30f3c1f043e7879e0f9a425c32d25f106e60c581b8836b062c0da41b3831606ca109c1dd0425082e0ee820a87e30f441f8420f83ba083a106c1dd04191dfe3b2877e87e70f441f94841883e42fa3fec84b0ff91fc642587f08fcb22843f247af90821eba3e9c8410fa51f0e42087c28f5b22643d6485f9132217a3d2c8c70f4921be463886e90cf231c43347d9918e1f62416c8cd105920ee46a883a8f8b23543e2486b91aa21aa41ec8df1079024e46f80929063237c41848919182239243bc8c910ed1f2646887c88017233c00545cb914e172a2a5c8970a95223e449854a907f22542a5483d911e152a41dc8910a950d6641f8358907320ec1ac47c7907a0d623e2c83906b1024e3e280928f4b1f1c049400b8f4a002a3d6c7ad00151ebe3d7800aa60f177c348523380ba51ca918c067291548a6031945ca44307949ed520d83ca4e920f9c5f703e51de603193b28eef1d9c3bc41198326046237bc7690ded08de0f38236843f079410f421d83ca08720d6c18f0359081e0f18206840b078c102420183c60802101c1e30405086e0f2821a8cb71dac32d47758ece1dda3b9c7670ee912ee3b3877288030f5c20042c183d20b021edc3db097507fe0f181fe838b06440e2477b8ece1dea8f8c073260d1cf6317873c902301cca2c432780ee4cba169c05d00c6445a004c009064e4884169806323e206a44088067260e50728d4c4af0a090c9e0d483270011215e3e6884c864f215c1939228911306bc06f4857902200243af87470ea6483491992310a0618bc18b934e84c70b641bc425f84be0d7c1314811902248a444481a9102248a48d48061244210cc04548118352204403494bf235120468d491f110ae06a402f8810a42b024406d51fd8d5e1b9285fc03d217d22ee00f80c2911306a4408c2d300120c9ea0e843307ae13f419342d38012488490a8009282647f400482d328391f06328868e85a74fbc3e0920d05a60024910861103525034280831723e24d8c45d47c185a600249108611066652c4004875f111248a2336c1af03ad0b4e8fe9221001248548d4800905a647c49e79221001218441e887c110822044a2e8149268d0b4e169920d0352503433652ff877a4bfa3f7c7ef06b2228441f422180d207949d2862d04fa0a0c1105417858604daa09c759245148562049214a81b01a427d540590822042444c749246618c4280888884430884a01c30906f14fbe00493cf8be248529d0c44508d54d8e0ee82690d824e829abd39f0c754d1e1f8885f113222bc36a863aa63f1944974530783ca0c749a3522fa82e18ea916c55f0a1d48ae2d58508a2d3099406d5121862a0d1216ec1e5062a18c410e41a5888a11fa09dc2dd034a04ea27dc1e509f522ee45d922e90fb235443e50bf879e17c4a065023a60e0f1a42bc85724513b8e3188315269d3b869c08569022e12ea566c4c307cb0f3c1f2421183ba08420d4c1a923f90fbe1e882f507de517245dd42d00110fbe408884107dd22c6076808091130c7444443ef90c20fba444c0090eaa50a23e0c861001206fe30893b08353408c0d481bf09c21f04910800902e246a4281888890af1d6400447c1801210ac1e8861100ae0fc442b88cf02f605c40bb87bb241a46a48b4810f0ea648c4171947d01f242fc02381a3026106fe0049023035206fc3e08171235201d40bb916926ae0c5c444c747246520860f28acc9013038c01441bf8012408c0d485110c6e488421f87c1001210ac61284e3246613948d483170a22058428c8517184e06fc61147c1a04650dc0d443e383ba504a0d4d023001206a42119214835306a4914902307c645a43e084ff28ed1f0681181a907c645a40ba920d02d246a433680750c5e529418b83cb0686058c9a7811505e113e6275854b1112233444943e3835248a441082d3241a06a481183e3235201d40878163062e19b21f1c05309f247c4a1e87c1010203cc89088bb07c648523e0c0090c261f0c3e08841113222c440788bb10112b36189931e91db184ca2348bb801211ec90a922f114b17c430686c10c7506a60d492289013511c89044f3a8a221f20d4d0232442015c00484170c220f440d491f105a6483427984e107e2217c42b8899119e203c3dd945d288e0bd48908343101246a4280806d24661cec91882e322d200bca4680809013) (ReplayFast.packedGroup 6 0x22a48b0941d0eb648228b0c6d722c10b4e16991fea2a70174919826b296d29ae36b86bf24051f2e318821e81bf0364034808b0806002406f851108664e943e5948b217a03c49d9845510a221dca2e40df801203648b18069291650e40458403297a020c01584390c66208410f916504ca037c9d287cb218246ac04893b300b24f6442640df84ca50e4a1291a70db247b43578ae701be29ac0a284a528d6454a8f6d1ed29a6508c42851eda18611548f651a7a872469c90051eda4764fcc251887510e64c8445c93910b8216fc35051eba34a42ec02c9214a34f47e485b93b308aa52fa8d1c2350bd146862ab855f0909458e04594eb22c5459691087ce81bf146457340dd81be001406e5163a41e1f2a444c313043605841328888a2c348043ad91f6a23f4e34a6751178aba159c24050b584d61a82770c3e90c5a120a572c5d70d1d1f3e2d781c4812f025c11b47cb8f96489421b92228f9710cc21a923485a71d7c3a391f7281a481a084d3b308aa539a06cc08b0806002406c91172232042488f861f05a6448c21b9125223a0f7e36b94c928390b4e06c911900120f7c07e90872462443488b808b0212447c30f82d3080613941f88861280a1f2c88d821105ea050c29483451702072c62243df81b2445c004808b0212447c30f82d32232100c1ef9123086e449488e86d7283a22ac454932111464e349d9821107e2421c918814922190f7e06c91170012022c084911f2232100c36c85b52801042688c8403086a01ac892911d0c261b5ca0e88ab26424ecca45908681b3022c20180090f9e017408491eb01ee03648f9843723ea47b430886d70be24ec442c885b26421f249f8887707be12942518041291616c422580170a6a526c8b240d9801204248f580f70f9e0174045840301b2468427283ed10b2216c3e493f110ee0f7ca458017008253ba1efd1ed01ee42d4a1b80910072128c05a829901b5036607b840300ce48c485a805d23da50dc01c944f035e4f548b084c101b20f842e4941e82131f3c02e80090116100c30f877910b621849f89405234e10dc08480f704ce037c1098ee107be050c8d543df8f9e022c20180090ef2042442d887701ee14a436c84a48213022c8d3843708061f3c004877910b24c8408491ff23f2468c572943902da05cc020948b22c647dc00b80190346526c098813308960b8c25e92050bf20f7a572c7cf0012022c20181092346469c21b91ff09ca0fa457251a78116100c3e780090ef22184a02885b27e2187c02e83e9234e03dc13380df04263b840a19352a34f022c3e7800924020fa4a6141098ef221640ee805d07a2019c9189439287e42dc0d7809127aa057c8b1810926cd3b8677080de8f9f022c20180090f9e47ac8f780f7086a01ac8fa948b23da1b5ca1b90b5094651ac9d951678bea024401c8241016a4cb49c847cf8012022c90c92ef242610dc91191fb08061f3c85e80412462522c8d380170032537c0b691670346526c09881330b120b8c9b184d88f9f099c07b805b0f9d4bbe8fd8403244a4bbca4488ed114622a4a0e87592749486602d8403086610d4035948b28724864860923523fe02449a3c613268d4866a1c805b29ea486430986d711da4d1c45180911152507485d521984ce016c90c90c30f9f024401c845501b61f3c99093910b7e4d1aa7ac75924013b860d78ee1042553ce31085ff0db6190aa78c5ff0c8553be29484a102da112ca4d9160a2cb458425e803d07c900d6990805d07a2459485d810b012200d43d454ed81e21d0486454eb8eb21d7490854e988a64e0aa73d46b09454e9690b84332425483e3ad920ea2a742a49d29152a9cb13041f054a78c02529aa71c5830b7953862228464a9bf469c0b9920aa9bb037c0a18212a9b716c40e84035a76600d48b254d980ce020a572c51111aa16d4a318ae4a9af2354a3154d39082534aa56c2e309b103661e780f10122115406c94aca9ab20f43f354ad909a0f82a12d4ad234903663e6800b01b20424a1254d3a766424aa68d3610b7a075aa61c6130806530aa67c8a92839530e8fd8779271a530c8fc539f91da1b5c9cf54cd83460232a65c6d3001148be9d886bf245d532645494c7a71a1de2a61c8a90da65072a60c58308c952fe428852910ee1282a59c6af0dc5215e06d885707c152c68d391a5215201740488455288b511406d54ada2ca05b490b5473a40247e4a3990b6a84714a4a1153b380724ecaa54c6b7094552962fc83e4a94705240a28b98a93f4c4c1ef5491842252441f8549982920fc2a49c5af077e0712a46c6af09055226309861f24494d1e1339346a90f188c3235353a342016c8d3935323454fbe17b93ee81330264062408780d2021aa3ec62327c151e60f28028a8ef0794316944d00520aec08c54758b7e4e42a39c03927661844a0f51ada15246b48d391a50c22017401c941f276551ae43b8850a8bf42a427290c0a8bb4bbc251545980d6237a76fcedd1dbe15a2a29c05d287e513c8f88627043e099406f87cf27e24c8442d93b10b7e186c90f90c928a311549c8544f80ba42d48f6943701220364a22c7cf27e24c8442d9441a9824e42a1ec85110ee50f4251543f80ba1de442d93f101b2037c0488267216d50f636b9118a87303dc07890b6a86f42d422a91eca8634c4ca0e539fa73e5072a17d41d0be2)))) (q (q (ReplayFast.packedGroup 6 0x189c06d808f0122440488692cd00ee51bc10f830f051e08b48f981a3008e032c22592db0d8e45ac04084a3246721dc3df51f3a2a21a8c94c8087210a4b9493d916911464854929881123e545a63519299244e021c842927b01e601443dd9168a44f021c842802b006200bc920919d244b180c911c2df04091a8e04390850d46488601992bca21b443491952158c322282352c2c724291a8e93d92e504d6021c84280f300a2487c3df88250d8a51222e2c6a30b8a1a9290fc087210a45a68b48080a43b107495e521b889648662fe9390a42f05d494c52158bf607d2909c2c517e5483e2fe9450a40f185c01680fb2771480e15a8322a40305d48ce51ff837647928fdd1eb233947e630c805501ea09c48fac0812752083a8f9c2d323c947c631291ef8862191a8f5c087210a05a40bb91e508ee4b7a8d6c087210a204423b929902f64b7a8d3c16923c92b3656692e6a34b4314966516b810e42148b4d2bd083a4b6a8b3c07310ad4586043908502de05a494c82df23394466319821ea21b021c84290c588224b6a439c5b103b10b4e0b4919c84ab0b6c12a408785a621cc04392cd00d610cca04408790e6010416990c50c22187c9709253086e021a862c2d3218a0bcc97050c5a4f64314886806900ca494c8a888ed114622a48b0510d90e6010404290c524f6100c96d92bd2246443488c88a8a2c34b6c891c6d7081e18ea439d2db24f6440407e912323ca4af401c845501160b4c93d8403086610dc96692e100c21b5c4395123a2020b4c93d92bd2246100c21b92db25c2449e07e845527661b5ca73512590ee128a891d101257a49ec9c380452482097c11e92db08aa11a45ed511d88964ec4a139390a2374e44989863aa233531c929510d883649ec36b813b22020104881c069010500de01b823d2711432621b8045270d43162f892bca18721fc44750c18c12081285ec045011142ee3018202a16f4d44455863aa16b12bca4150a9807e17f457382c5210f21543d881f495cf13041f242d3a5be49ec169802b008a010c02092bd2482467488084c1047a022c2018a6a85a75364169490f80b6099c309947a84ab09540ff42d385a64b34035890f29164402169d087121e440402092df07d2142c04591e509ca454402c927b08060b4c970861107e22184a028ae7288e494a573d2db05a64b848f284e522a249ec36b80f715ce1b84357920c85a7100c8f284e507d2454402c927b25b603dc1f6885b10c2120c9f894050c4242a4929806907d2120c10f94bd04ca0b4a854c05924f6099c30f94dca10f243c8808ee180823b6e03280829ccb139420683f09c53011412f4a6b8bfa4e2498c83e4921f028c444c889257a4b6c234845514f9222693d80fd25b5215e3138603289a087c10292ff040520ce3a692e68e97011404145c3807e0f940fa84bd282d1706309939e88df20cc181446988d2154423744d58c3e018c134932e89a300f4a724221850a4be209dd4312765037e1df832281b313542684035897a0b0c0464003806a000c06c80690012020c020908701fa446201ac00301b204ec06f910d006a448c2e084831cca398c110816d295e440a2e0c00301be443401a912302e6446a01ac0030116447421b912500120364201803481bf000c06c808b001247c489380df22461704408874b2235170600180d90012022c06f912323e250b206fc403086e037a09dc00301b2022c2018009086a037e892911d006b01a4a45908708aa50f49d9400381b201a4004948b2872036401a80692916189c10f8265011610d421b84030012170402e85c30276037c00190c10122115401c9444800701a4313821f04ca522c06f805d10ae517c8548e271c520fb442c885b26424fc406d816d0006424ca0790c702e642e4171822107960d1a42bc05d012200e406d94b127e2139442d83ec81bf017406f91eb296a0fb22e1c5c100ba002406c803500d2522c313821f04ca022c21b8403102247c42e190c12472024430d94b88b8701742e1885727aa06bc06e945327e200e442d94332191215e42b90b902f2424a42bc05d012200e406d885727e2130442d943322d5170e02e90bb2976487a2e0c0d9006a022c21a921300d2522c85e800908aa100c24191fb22ce53cc91342d380ba0fb4487885b26c64fc4a3894768277022c01a84350905037e90b84e5234900d606c80690116100c00480df07d20174770940d291600d491f90c30c3603c404893b110b64fc406d8265241a120a01acee101b201a4a45940d001253b400480df00ba022c20186112762216c45e887727e221649908ee101b201a4a4583e911120b4c8d68a6b094a16c4a3980350a6a12f409d920d04ca47ac06d800307c904ee02e861127622164990813b217643141f2800322a504ee02e86112762216499080912766454c90d40358c2201a4a4585c10b8617bc2f890b5243a3b6c76c80352436088402184d7027529ae034948b14d50b4e02e84030c224ec442d93f100d2522ca0682d322c202448a980db216e09949065161a1821d1c86450b7a4861d1c91b4a6b8dae29ac85b920d012245a2770c0df00120364045840322c2484477091a6a3db094c8d5c655012d469e3a88745247a4f8491f48578122115442b5165876e0f328b1c03908aa21ce251887510e64c849c69440a2c3017430893b1271a) (ReplayFast.packedGroup 6 0x1f1a0e1c6130be61b5c31d4087810e421490a92cd038649040478035019a494c30f916b010e421401880552731088624a86a4838700d40478087210a070c23d91a48387023c01a81c308f64b320e1c221011e00d40669253010e421412a919d005e0fbc0e1828723ca09bc17092e705a60f1495e42d3810e421430f8055006a2134451938d24520fc417a84e123fe059a137c26f25c2180c102804911124402143c087210a095416941c387de021c8428255233a09bc9708603011e188401a822103c63f3c7e68011040a0b4417082db234e009c00f81170dee17a432c8379050e070c07543ef810e421412a921723390f1626194a484ab09bc970808f044200d406692530096489412a810f0c3e021c8428055006a06eca34933f09c20bd4a48426f811e00d406692530c3e021c842805504de45848f283c52452083c17a8265118d0f160478035019a1434929426f806a0f14137919d23fe47940478035019a494c30f8087210a01542e1820507de4fb22e1c087210a00bca308826878b021c1e290848443021c842803500da479411092e1078b05a48ce826f89ee20ca12ac08f006a033492991e527de4a62110c03500da4794006860322c20812066c06f044100d68b58087210a454402892bd006609bc04087bb114609549298035288e49ea01ac03522d6021c842915100a24af4019826f01021ef49a89321078a095492985bf0c260f9497084bd0bf649040fa82c3011a49ec01b81a3220102ce2ef8714806b4a6401a916b010e42148a88051257a00cc13780810f7a1f241e281970346440404880b308aa4b6a01ad16b010e42148a88051257a00cc13780810f7a4d4499083c5019a012c92085fd07ca00d40fa40cda2d6021c842915100a24af4019826f01021ef49a89321078a22640b791e5021e03342e184bd24820f9417385f925cd22668b58087210a454402892bd006609bc04087bb11461ef499083c504aa494c0468713097a479444c83e484df45440439235210909b62f980310c2601443de87bb26a2228c0ed81f5114e50a410882af070609b413788ed906e204c1254811805e108457343c5878a4672352d46127210f161e292e124f609549298087210a00bc8a8805101e623b440793ff247602021e2c087210a00bc12a925322a201448f592cd0c3e49ec0799447101e4ffc862808084ab021c84283c525c21a9494c881123ca0b4c1e292e10d4a4a642fd924104aa4af22fdc04b244909561e292e10d4a4a649138255010e42148a8927b01e601442fd880527fe020420186488bf7023c12a83c525c21a9494c8acd25ce17ec9138087210a454493d80f300a200dc0fa9101058645ac04081a30f7a023499084bd07c91a9604390852486021c842927b22ce4904018915100a203cc90f87bd26a21a94973817b02ea4b7c8ce84d7257a50d42fe80372201170e2fe85c2a2cf021c84283c525c23f3c7e6916922ce012c9005169810e490c8424acd8c024e4a42bc6ef0581209e2f58609159a4af22e7c07326d113de025860905ce08121e2c3c5259a13dc043908522a2014493d80f3257a00cc04092db0dae17c43de932107ca12f43df8877094a16c4290940b25bd0f1695e8611010e421420b927b22a203cc8b442838be600da12ac6b722a249ec047862d04aa4b8496d92f905064a6440891e5010e4214079805100ee4b3404390850822489c04093b90f7a1eec3df85bf26424e3443b83ed094a138427285b125be14d425e83e525790a0e043908501e601441e28283010e4214047862d1f9e3f3410f82650556209c9ff921f005600c442b4255811e18b412a85cf25f31abc10f45cf810e4214141c0732485095604390850d6e03cc047862d00a23f3c7e692990b9e0874a37944d050609f49668019001a4884920825506f20b4416085d10409173e94c8087210a1adc079808f0d5e173a977c82505510956043908500a24884920825525de4402910c611082e48822e7c309061e023c3168087210a014410f8017001a01dc96684170c22173c920922180621f462f987d08b9f3f3c7e685cf25de440412a9220a5df18440439085082e00b49dc45cf83fe080c16d85cf046e0de2972c659046d490e0b791e4a47f177c2e78714a16f17cc30686c1216e00da458c02d00a222c291ec02d0c1a03ec35f87d18fa2020227bc08724764212278c4f709e215a291dc42925b548e62259390a42b485493d5237808e068ca1a8713097a0b0c84383e4a46b03d496d51ff810e42140b491fe811f49ec972808f25c24b6c35f8087210a48be07f86e1150948861278378a43b1834917408f810e421493d808f242b03fc96d51fb8bfa2b9a8d6d3cd0ffd023e0439085011e4b3486291aca3e70e440d651ada57a4b9404792cd0c2e021c842916980664ee2886c45f107f21bc41f408f810e4214047805300aa47948d69252811f023c8fd46a3847a0aa2047d2db010e42143519221011d1a8e043921d2109023e93d92e525b61b1c043908501021eec3df88a3104a21dc351808f22011a8e35184a290af215c92046a388aa4af2047d2e524f60f8c929808f00e21894351821e88f311cc23c43e38c320f8a351c04724f64b9404792db0d8e0994154823901b7068c9ee408fa4f64b94043908522a2014413580f30d464a64913916911464e343e6921524a6)) (q (ReplayFast.packedGroup 6 0x37dc0228ed89d2f159c2aa8e53048211b47b784591529001e135826508ae00ac003899f1d6617dc9c48803104a263c36782a8800f0dcc1b4826b0516115c1b082610ace15542368007131f03fc07c8e40800f012c132802b0322001c4c786bb1d2e48f412082a91046121c4298e9302d205d47a1ceb91e7e3b5e18993ec9d2f1aec04087bd0f7e4c8441282a9048238dc2fa942d2721001e76b805300ae064c0c89425000e057c0ae942706263a5c0ba8f42a84f014c0038821284e13fc0ba817b1d39001e35d864f1c4a001c75c54278d76193c7198f3f000f090422c8006a84b014c02b8ea71f0e3b2c0ba88211ea53b5e002923d1dae26ae4d58f6ea47b38dc20e8e409daf1aec12082a910461f24a1680b49d67267c7138eeb01f21aec1548823090e214c76c4c59832606440ba81691dae3acc189815c916f1854040426b86c20dcc1308457116e48f44cf826b1c4e17dc35d864f005631649c4426b8aaa159c236836106e6098445b923d0d76193c4cf826b0bee07cc62cc803116a19aea16866a84d706540c88ed908b2316413580eb1cc548f64cf85670aaa394c2368f6f08b22f6a508c1211d4d26ae20e8f9e916f0d841b982610ace155423688b7131f3dbc729893388b209045ed49098c4e087a45bc5550ace11b422b804500560d841b982610c9e1aec45b8de1121238ac10f860b0c4e509472548b78d76090449984590bea214c62c8c97116e09a49aa9391131e37bc20e8efe931f087c31386e0926709046fb89331dee087c31986271eb23d9c02b84170bda48f47ae493384d22f52484c2690c320154a3f820e88af0d841b98261287e24241b0837304c2064c1b48555032a24cca1c899f08ae0a2c0f28029264626c43c089aa88af267ca1e81950322263c50884571f8a09ac0758e7888af263ca1e8567032615740ca84571f3e11fc13483d728f23bfa508d42d1c9d267e4cf94271c9d267e11e82411dd126464c8826b04ce3c3a4c8c5670aba15542b18e6704d239f2499c36106e609842b385551e6224cc717490986c20dcc13085670aaa26447988e2f121224ce2358ed3048650f422b8f26921338bc798836106e609842b38193031e15540ca81e3005211b478f8459133e24cc055890893230d841b98261287e0da41b0837304c2264450882892862159c2aa94490482263c236943d08b23bdc1338e6aa89338ac70d8e2704ce08fc4c7544587ae1202a1fc193032a50fa508d43106c20dcc13085670aaa11ac50882412889284672086d11422389c11f9445a85a50f2508c193032a06440f18029285a284435780eaa8834ea4040543f8406078c2e98028a87b064c0ca899b133e00a2a18c36106e609840c98195286200a472781e31dd208f40c789252872266c05688f2a873159c2aa846aa8630d841b982611c9e159c2aa846d1ed650e4a188ee8a873174c101543388164ee24c8c567032615540ca81e50052174c23689911c9e50cc1018ee8a86f18449dc54339ed650c611e899f08aa3e6a4c8c5550ace11b44c885550ace11b411f899f285b50b471b84531c8126462e989910482267ca16c45908ae3d724c8c2031c4d263e0c981951322263c0145427847e389aa12ce37008a012c6f08e1f084650bc2618e570c1205d4a0f8e32a84705140d948938b160e64449541f85c20802a0dc0b1033d19c6338867d0bd1505e1fa80e92919503e41a8846a8171dac32b8568a80315cc81353f982a6055c01453f18a16143c2578538a7df12bc29784da889b0b9c22653d984660a3a9e6c3d908c94e9633d866f0bd14e7e382870b0bd14e662ec85cd0e2948b62b99378869b1a04a70424d8abe15642844249849a0d3412444898b5648b42445379870e02ac0cf5369a55241b420592c0a6cf101420e9042a6a713c4240533f873e1dd290bc593242d4cb69fc82e8a5eb0dfc14a92f4a5f301c4287444d8c12081a148c549089a131a146c29106ce0a3297ac22704954bc638e84eea5cf161499152e187720a2a96fc78b0f2a368296dc63104394b3625b8118a57b0e4c991529980de086a93dd46f09051cf639e88e50641028622480a0a4a7181c10152438eea4c8c059c60501661a4a920c5d9283523b611388eca47708541a15235862601cc99f42558de60952913c77f25e206e240fc81f04ed23663b287631b41207e3fd881e8343487c46c81a0903320643db81a0a44b14842644299844e0a64125521f8cd215ec3b85217873e4c8a90ac81510564852277c4ab0a2a13ba90ac24b06ae0b32900c543099147fe33f86730bd147961ce91e4a3d716143ba51e58b0a45428d8c62d0439469e037828ea34b1fc4441519d84b645ae3038204a2d312bc283516787fa17a28b0c6fb0dfa33ea8a8c68326454406314872ca18b197422f5085a7021c52813c11f03394056178900d86da09727e7c36704b93f362a2845e95cf21fc2624acd87720a3a44cc4cf0ad122260a483029067117443787ec904f1fa43f047c78c060802352c0af01aa0a5c0db93790fb21fe232cc6590d4a018c030900c8d4b1964813805f20291966029805500ae46c22e1c5fd006d143621a945887df01b497a42d38c3e083a143c03701f22002137c5bf041d095608882c0811f00c407c88010505021e3098055285209541084035806a023c23d808684ab0abc1d58277103a) (q (ReplayFast.packedGroup 6 0x3e843758fa4a8671d043a68f770dd63dcaa18c00927663b62a13c193032a078c014804b1d324ecc7494fc5805a22c404080531d663f12a0fc08f216e01440298eb31d963f1623d8e609caf263c35b8e471c82507c1eb94311c4e17cc01894270f7a4ffc9909351115e07d40e18e2b03ca38dc35b82c31c4e00c42f983610aaa0f94452941d097a1bfc729860b0c1e395c3288fc5026a1a62a13c08100a6509aa18d41f07ae064c0ca81e30052012c70f8169284f3acc712541f9c76184402b8e37006622de45b941ca7af389c71d922180ae488291ac5670aba11fa8a9c09101de454a893cde11bee07f48938dfe9dc713f47714fc59cb63bbc04790b700ae01447e98f8f08f63a023afc193031e012c09945e38ca24eaa0fec1fd1e5a178c7e2875f1e353f162f181fd1e5a064c0c88fc502ba0c5c3a38f3a9f8b178c75b8fc50a2248d49aac193031e15542b18133295a04c27e2c5e31d6e3f14021923582da3a2a7e2ceb702e237c22f1c1fd1e5a178c78f841b1e4d3ace0c9819109fe057a2f1c1fd1e5a178c7e4802b1c5e159c0c785551d6601140218f1f1da63a2c79384672766115442a87b103ea047c5834eb383fa3cb42f1802b1e5638bc6f88eb31f8a282c0404fc98be23c7a7e2c7bd26423c7c9d98f269d67064c0c8805700aa014c7918ef11d6e13fc0b3831d06263cec3a48f1a941703ec7934975832606542f293d68bc707f4796800706e6064c1b0819512ea00a40f181e50baa178c12d8ef10c263c9c71785670aaa3c7c233841b02761adc34949759e4e07f47968e2f0ace15541eb8f1f08ce106c22a89f5010610f20fece2f000e159c0c98555032a07f47a7897500520f5c78f8f231e4e119c22a840513ea282c79584371be203ec02b94f10db63acc79a4a0b8a223c9c2ae85550b7a16d450549759c5e078c1b0837304b6063c4b3892101624e2c4ba4f4f83260654a474ee99d6653cc79a4eb38d86458a751c77d1b11318e2eb869688db096c236420189b6130461741fd83fa3cac78f8e2f040237c4793899f01f61084015819100963b4c90788550f8602040bd817100aa3c6c75b92351de1267e0bb8e8a84033c7c0fe8f2b00863a2c26085630aaa136c7178f272716115461741fd9e3e00ac717837306d207f430586210c4e18941458f23040237c421b8f27271611542028c2084030804a1941fd9e3e00ac0038e2f06e60d840fe8043009637c412d8ed30cd63cd479380fb083a481c9078f2310aa11dc3e18eb700a60202335c5ff0ace155436d865108db119c34941fd9e3e00ac00385ff1c5e063c74581fd0db6194422b8403086210dc7918f27271637c4026805701f61154349808103f21ef45fa8b07264204941f041fd9d163c7c7178f3508da01146f88f27083a481c0fe8f2288db013421b943b000d115e2ff935a87cf203c42f83f2840306540c880ed01d639a20fbc1930322057a003c00703ee3c7a0fec47702d23ada0fbc0071c5e3cc422b836106e609842b3855508b211b40fb82431da601140258df11d1607f40bb8f2a83fb012c745818f0aaa158c0fe82010c123cdc26f84c31a06047c5ad41fd808a37c40fe83e70846102c79691f11e450f9e610804b1d1601146f88193031e06440b481751d6e3c6c9f6815f067a14c40e941f78aaa159c23680071c5e3cc422c845706c20dcc13081f7008a012c6f88e8b07ce121e0ba8f1a87cf0f9c74582e10cd6318a1f3ce8b0aaa158c79b84df090d07de2aa856708da001c7178f3108b217d422b802b06c20dcc13081f71be23b4c22c85f503e620149aa939104d7107479341f79da6063c58e802b00863a2c08f818f03ee20149aa8eb307cd001e22b836106e609842b38555000e393c2368f6b04d6382c022899f1f36324607e8455152924ce5498b1b015a320a35dc55d090109ae003836106e6098422b8f6b1c9e00ac07c86bb1dd2012c1358fb5084624cc6488f8308f63f14360860d02763e6a648c423286d24ce003836106e6098422b8f6b0056393c35d8ee9009609ac7da84231cf222c43de932127663e6a135cf6b04d63dac35d8ee90c063a8c49987bd26420f147e4941f02ea3d3a499c0f902ee05a40408fa91d8e015c23b8f828d77170c402935504d6483c7cd426b883a3e6a003c45706c20dcc13085670aaa001c35d826b048211b44998c909d67048458e4c91a85a3d7407e8a9484d700ac2b385551bc20114021846d1c6e267c7138eb31c961884135942d192210dc9fd4c919c3e38dc2aa85631c8e136c2608c9084d7387c7138e3706c215541b785631cae0bc426f826aa84b18043204eb383b620149aa94e91c811aee35d84570056390436880ff1c6e50b42fa841d29ce4e4274bc42908f63dfa429c4111eb91aee2b3855508d603e4120836106e60984a168a948cd7063c08f8b1c8bef4e8c040448789863242135c4c305923192003c26b08ae00ac00384871d6608fc2fb9389100622d47b78eb30bee08fc335448786c20dcc1308265090e159c2aa846d0d76214c508cde101fa37fa429c0451c4e03f400446bb8bea00ac0c7823f2712200c40288b526aa1aec7298e0f08b2010c58e8a1107cd1aee2fa866b8c9e1aec335448780563a5c35d84871bc2011471b899f1c4e17d4154938910474d4441144878d7609041548823090e4d4442981f31d67) (ReplayFast.packedGroup 6 0x29c2ae942108fd0f7e720823d001107563e48e36800b1154002403786e60da40ca8191135600dc14580ea806f26ac1ef836106e6075412d803703fa06540c884a301d638ec50886af01fa2a6c33586d71efd28462b3855d0aaa158c71d823d1dbd27d673b82671e0d27c676882671cc526ae01b81fd135603f41b9836103aa096c2b3818f0aaa119c40549ab86e60d840ea825b006e07f400385670aba15547158e1b090a119c71b89ab298a170472549ab8ace15542338e37298a106c72543df86c20dcc0ea825b006e07f400385670aaa0f7c23380fd117b063c40548b79596295c0588a929017293453e80b114e119ae003836106e6075412d866a87bf38ac9c58e370c3e101426a8e53298a0f7c72547c9847a3b6235dc56707d21aea0eac74b014d00de01b8f7b1c8207f42518e7301de0752251c37306d206540c880eb08f60a2a01bceff1c82029c0fe85670aba06540c883e900c6187c25180ef1ce603ac23f86b30d5e09943a58009041e202c407935110be0a0c01b87791f2e17ac20186408b870114a1f44a39dfe029c0ca819103aa03ac132874b0c3e018c72081fd0012083c40593510b863d720eaceff1c82029c0fe837303260d841b48195051239cc13388fb11f200a4022825b001208f454540b587d248d2053c0a71bfe07547bd945303fa263c2b3855d08fe120405a9457019a3bfa05ac1d5014e3dec6ff840b1eb9029e00381fd116e075405385ff0ace157405a84a3131e514c23f84810db650cc06687c908aa3d64410d4571ded1f2671d94571c55128e05a8de108aa37da05ac00703fa22dc0ea80a70ace15544108de11bf603f42338df7246a531411c86d9000b101401c84a322c621d400287c90169228604087bd264252049c843e19ede0f84735482183fa263c2b3855508ce29f21f0c0cd1ded08063138642823b3bac7a985fb1d4d029e2b38193031e15540ca8e4b1c0e3e5c7bf802d131e10441e880571042080411e8ee703c6119c21e8f6716aa27c44fa80a70052012c74f811d0f7a020208ed3210f5204741f042019c96381c7cb8f7f131e208420885670326063c2aa819504023b9c0f18467087a2d5464189f50052012c0fc8e9f023e33e2100c057082200b4100482188aa3d9a100d481050d07560fe88b703aa3e5c7038e4b032a064c1eb820103ca00a40158f6711423b9c0258e9f104205a47614821832a064c1eb81e5005200ac7258f9711423b9c0258e9f10425172450c41d241d075600394f3000e17fc10081fd0ace15742aa856308ce075441091f109f61424450898f117a3e7c7c98ebf13563e9245ec55d0ac6142445e8f6f1ec23ddc4d58eb8917b15742b185091422391c7d884551179284650881711d99284645e84551ca638944d5c4e70efa2ba245ecad50e3a2b72450c55d0ac614242b3855508ce37846ff8df71bd628447018e1708aa139c56a42a985523d8420e8f92855310842138f5c83a7063c0c881d283ab15740c8820106c2063c1b4855528de0aa42de83cd03a91a8e74e817b1d1d11b623b81691d7d0aa61b4836f26ca11dc1914201855237fc6f088a10c4a0f5c2b381930aaa158c0ca86a308da078c01484671bee012ca1284551bce10c41008e0288db001c45086a30db619442ff856706e60d842aa846c8d470aa46f781fd06e60da41458e0f04d237fc6f085670aaa119c6fb845517d113460bb8f02855307f44c788a1000e0aa4715805509a2514c04087bb11460f8ca798e528c9b02049d483e289a348f4154c8a10c4a134420181fd131e001c2b3855508ce50944d582a9287919167ae8ed90d8e1a8a154c05507c6203445e88250c3209a420185ff06c2155432286b70d420aa432682390d2e4fec3ba4645880617fc322543d9dfe107477b542588ae001a268c1fd131e228400394f3005a18941eb8193032a50f40f18029009651c402a80810f7a1eec3df9321114621dc1f18f9f1ede3a9c22a83c509a23f447d6843129525092a38d43d032a064c1eb81e30052012ca2fce8902d205dc75a84771e0550f6016943d1dfe3bdc768920f8b864c64907543d805a015404087bd0f764d4445183e31dd6170c7b748a1916e07f47258e071f2e3c1c7b3945f1f72015407c802d08aa107404087bd0f764c8445193910b7e2284a1e545f80aa03e401683e3101e4ffc040841d1ecd51760ba8f4aa8b33b5c76151539c563c3c77d91531ccd514e01680331c6d513e30b93b8a89317fc34985d70c814bde97b820ea87b11ec73b543b802a17a2a1cc091297150ce2019433081650c47bf543388063d9ca18c6210c81509e6fd84091bed22de45b9127a24e37fc20d8df6a24f108c2148f5c9f433eb44528f60916f449c0fe898f116e1b545424e5782d23acc75c48b783fa449c3ac80070d6e395c7d088b6a83f0a1476853b39eb2488476c48b7805a263c31b85670aaa119c21e88b7216f50dc7ac48b7805a3f147bd861100ae22da7e2c45518413e86893800703fa1d6472b86370ace064c0c785550ac606541eb8fa11f263f1477281e300523d8423384410096115426d8e9d16aa04846c04fc5811e42dc0288fad08f639d27d0c00703fa1d648938e570c6e3e8437245df8bbe1a5a7d0c6b7131e507c1eb802d0ca218ac7e287bd27fe4c84457943103c6181ca1385e928664ecca0e83c50c1e))))) (q (q (q (ReplayFast.packedGroup 6 0x27d40538a8b011e3dfc7258f07005a515a047c9f51c362a2c01b804f014e023c40793ff28a60202047c9f51c362a2c053808f0c22514c9dc408f93ea386c54580070ca200dc036806f009e006c00e80a70ace15742aa85631e4638ec77d8ebd011e4fa476f8f8f0c0e18a471385e895172a2c7cb84171ef5389e7bf8e3b1df63af47bd802d085202043dd88a327d23e3c3a686eb1f1538962f893909c3f387c20b84111f2d387e7bf84291ef5386e4fa91169c173c1c78788a51ded27d601b80a713ea3cb479384291c3d27d601b807100ee029c70589f51c36387e1fc8a7a9c3710a477f82671ce5382e1b4803700e20dcc03b8289014e29ca6f0d1531de12dd60248b7485bb0dcc1b482dd234e13ea648cf3b19221ce479b4c919e76189c2ff864327f61b6c91a84310e863caa5bac60704b2080a574c00d008200da335c5670aba19aa54dc5670aba00dc335c0650cd5001e0038f9a9163010c099480186e60d840c78195018a0324024825c8f9b518490c45c7832606540f28077005105362fe803f10024e22054d2f72711001e05480071c9e0dcc1b0814b84ba035e2b3818f0aaa119406440a9800e393c02485550ace11949dd40078146035c73c814b0f9a171c70580fb01ae39e40518007005a015404087bb271a228c3de81dd0ace1554051846b031e0644038806d1f063b1c1e8861f24520fc40a7814d16fa2bcc05487a88f9b3c2c03780368297171c0a58e0a8b8f035c73c80a31535035e06b8e0b019e159c051855d090201ac00340d7819e159c051855d01ae00dc03b848081af035c0a5c41d1ed5035e04880f100a23c2c0a58ec7005a22c43dd80d704ce3cc20a5cf0b005a01442e388b10f7a1eec99087cd1146084417a814a8f9b16fca288f6a8b8f104421484271f063ed423b8fa882971eec9c6819303221de47c1807502b9035e0ee87cd1146083c10580d70b8e052c00547d18852184c3e84ad58b4606da54dc065000d2a2e2088e9694af51ac9c84a118bda18ea505c5b5150526ae60c878d18a1263e4a38ac50f1a2bb24a3c78b0f3e2b22491cf271f3e0f8c77f48bd80ee4462411c845078d1f2620794128ebf063c0c881ce858b00dc2b3855d058a19ae03584808c8b159c2ae8484858b1adc053818f149a075401b800d06e60da436d85c3150e19ec341868114e2080c53e80b11c5e0b1470d8077051238ac1338a728b871e0454442c5a7ae392a0f9c411240d075601b800d1be207546f2806f058a0d841b985c304c2382c6f0824100e237ec6f7806d1bd606445ba90bb1bda07cc3ff88a3028648a22e1c2c5006e07546f280710ace1574228d4f308fd0fce134939d07c50f862ff82f78c424d6a162c03703aa37940388dfb00de37bc30f8de11be2381c6ff86d7081e04ec6fb41d59bc237c40538037009e02441628dfb00ee37bc0ea93471c0d07566f88037058a37ec03b807506d2033c1b982891bde099c17b8deb1bc200341b083e103aa17fc5ea83f304b50bde6f58def06d20dbc6f9831f05ee2f8a1f9d1f10bf6380c0b68de687c337c401b82c51bf601dc6f7826706d2033c1b982891bc20d841308e0b04822f52162c0cf0d750a0e228883c83ab08e40ea423d831e06440e841d5847a494c6f640a783aa029c141898f1bc10a0e0ea80a701fa03e46ff41fd8c3e0fca0eac0a7006e01940ea8e1b01fa39ca0eac0ef01ee3902053c0371c5e029c73480f11e4d029e0328a0b1be100de00381d5050600dca798f96806f029c01b81e505063d740c981950c6e07f4022802907ae3dec20483d70326063c0c88923128e25c421c82c512f214bc0af897b028a3afa162c4bd02421d7c74c41fd850639040fe803703aa033473980ef0ace1554233837306c2170a141c2c50cd60a0c207841b1eb10a0e33582c5006e0754316821f04ca07f414180fd0d3608243228f5907c2184402e94388c8b06540c9803703ca191401482830ace1554233845512ed19160fe85670aaa029c233828301fa0dcc1b086448cd707f401b85670aaa029c0f28467050603f41b9819306c206541eb80290c8b01142e1c25b11790b1600380370ace155405381e508ce0754a7980cd03fa0a0c1b9819306c206547b38455222e0f5c014804504b63b9c11e8bda85070754003828329e6392a141c1fd006e0754066862d043e099405381e50ace064c2ae819505060114162428383ca38dc20d86d71c3603dc2b381930aba065414182c5a88a00a2141ce271c6e00fc2f8828309f6396c307941d115622b49a8882503ea0aac16183c3068d0a0e0218e1f1c4e0d841b78e3305d20b1453a41d58cd6159c2aa80a7006e079423381fd06e6064c1b0818f032a07542e18e411f3e3e5c360923507ae44640148265008a096c004828316022f6c40180ad25dd170e053803703ca159c0c9855d032a191402285c28c8b07f405380370cd607542b3855503ca119c1b9836104b626ac0158043246a446413287c901fa32447b38ed91ede191441182828f93392c71b841b0f9126ae2b381930aba06542e1c02907bf0f5c23f41d58472170c1ef81d51356106c725823d1dcd26ae0f281d50326065405a8a1107ae00a401580430f9203f411e84551dce4fcca7393828f93063c7138e4b1ca6387c2fe86d70c1a50bc45284c11156391c9a8843303ea0494582466b8ace) (ReplayFast.packedGroup 6 0x484526464d805e003401b8007008e510c2ae85551d323a742de8a0a88db3d7474c80091e8e42a47c941c3823e0662047c02f001a00dc023945e810f021c017800d006e011c20e82a908da3a62043c00d006e011c029ce9302ee395c7b0402f80f600bc893802f1ece10747cb402f805e3cb40298f070d463dfc04780870c3e1932047c02f00a63c1c02a808f1e5a001c0e18b751dcd1a8e01780531e0e01540478f2d1ece00cc003818f032a1a8c0068071010e070c73b80811dce1ef43dd82592642228c0659447089651d2351c3d7005e023c0c981950d463b9c360c1e3009200a2351c08f00a600bc7838f2d00aa3d9c019808701021ef49a893210bfa070c1f281f5008e048c74f4053805e023c79681910d460f5c2e380471d3e021c0ba86c11e96014ca2c46c1805e023c7968f670d460f5c2e380491dce17f40238e9f00ee00cc04087bd26424d443e883e48d473d9c0198007031e06547bf80570d463b9c12c80490196021c22588a08d47015c7b381c3008e3a7c04385fd00ae00cc0038191010205d43de87bb1e964c849a8938d07ca0f140fa84bd1f7a0b0c30287150dd63f0444a945883873d9c2fe8033031e06540438081029a1ef411c93212472032a043c0ff1f2d00be043802f00663d72017c0871eba021c01781c30d46013c0388f270d823bfa351c1c3010e00bc3518eff00aa3c9c23d86c19ce603cca2088a68d47070c2f88087005e3c9c25189910d46014436080f301011b063dd93ff114622bca148e0a8d47399c7cf826d80aa23220e1c087005e0f5c04785c7008e070c7938e990d460f5c2e3804900ee17c47cf826d0c1a1b04455942f26a21f42351c47b1e4e13460798e728387023c01783d70b8e011c0438e99005e023c2f8808703861ef4990935107ca01dc1eb85c7009217c43e841c387ae171c02380490be21a8c04081c308f609b67cf88a51e4d070e0288e72810f00bc0478e1f1c4e00340238049010e09b40e186d709a211ec39a85f10d462294a0e8eeb1d4e183c0ba8fd31ea60c549e282651082214442a88250f620aac0fa83c32699210645283c510823f447718fa08d4700340c888ab115e4c849a893ff07ca020402987d11d063b5c75986a28fa338dc62c473583223b6474985f31ede183431d88ab26a24dfc0b48f4289a31b5c1368049008e0f5c00387351db23a4c73585f300a202043de93ff26a222bc0fa863b0592183c3068f731eee13447b747358dae00341368049008e1cd40c8885526421f0c4558081283a0144029860f1cc23a0418e93ec8e6b17c436b83e50e6a1ef4040805100a6149c7308eb31ce91cd62f883e526a21cd445793ff010201447318e371cbd1cd69a885f107ca12f4003941d0c1e1f447438eaf03ea0b0c37f8eab0c0a1cd23e8d41d0c1e22949a885f107ca0f5c00383c51c6e3bac7778eed09a3194437586052755070e047802f1c3e389c1368049008e3b4c78f8fc91d16070c734805101021ef499093511c6e0f920e1c18f038509b60c780ff01ea3c7c73481c388f63cd430686bf283a22ac99093511c6638ac06440879c4e0034017808701fe03d40c3c4a31cd1021e0478e27008e003470f802f010e020402a80531d123ad475984d0810f023c7138049008e004c70f802f01464ffc4578e47030e01540434187a7fe22bc3de932107ae001c7788ef71c163a2436b86510c560f14a0e8f110c1e181478a86eb0bd1021e2f987bd26a207d40ed838327fe22bc3dd88a3030e070c3e894291bbe1afc113826d010d391e76c8ed31da217c436b86130c75389e70f802f07ae023c0c981950b8e389c2258e6f1c8e396c04087bd0f764c844518e3327063b6477b81e3114e00a40388e6a9cb7064c0ca804f00aa00a40f18ed09c8f023c70f8e271cde00bc1eb85c71cb6391a737c18f032a03fc0618e2b263238ca723ce470101396e22587bd27fe4c844578e332706070c77b4e478326065402788ef0051389e9dd808e9c3f023c226c007006600c45ba8ed8805f023c00392351c3e389c0158033005e3d7407f86d727663a4c3038259040e113416f8f730eaa3cfa713c07b000e063c0ca8e471cb603140618e6f0472096442a8e27035139be2258e251eb9396e72380ff1cb61ef40408e4f809e393a72dc0ff000e159c0c7855d0aaa158c0ca932126a242dc9c1844b019608e412c81db286e3b7a723c00d009239bc723844b1cb64c847128f591eba3b6407f86d7244139be024800d00f6159c2ae85550ac608e472d935103b63b7ca1b80ff0351396e72787bd10b2020407f81bf1ef5393e0ca819100ae01540288efb1cde392e14280ea9c8f063c0644e37824607d270fce1f1e4538ce2258f2727063c7a715c007047209640ed8ed29c3f015c4fa8007031e065470f80c50186112c793823904b23c7c9c18ed310aa389e3d881da9c3f18440c780491da6387c78f8fc90c22447270fc0c9047246b40ed4e1b8472032a545cf23277227d60198f1e8c9b00ac9dc408f806e27d470d806f011e387c3268e2b1df63c3c9038efe8c9b00dc70d806f011e27d470f864d28a6184c01b804f014e02043dd88a328522a2c13493b91e452a2e01b804f0c26029c04087bb1146084417a938d00da3e1c765889707e2525c7e9464d806e013c0538f2d1c963c1c7dc802d0c99023e01b8e1b00de)) (q (ReplayFast.packedGroup 6 0x531ca0f847e85ef159c2ae81911eb23d7476c86110dae17cc31d8913115207dca6393c91dee0a1423f42d38322079488b93c904ca0b142f9826f05933d641548ef6858b159c2ae85550ac63b7c76882a980c60aa2137c03f09f5061e7698f1f007e061a135c3c50592421a043c0870417014c21e4087810e001c01b8065058a1912043c007008200ba029c0070ace157402986db08fd014e0168087086e37c410580530c4253c4003420b800e17fc1004087810e001c2ff9431246907de7ae80f71cd5053600480f71cc5042e01f85fd2711021e00386db2469014e6fd8dff1c1e37dc6f7840509a900be0c7819501861a14062402d800e00bc01684030bfe0bdc91a83d700a6171c043809180e2128a043c00707ae014c2e3802f006318941b98369051211b4322402d8ace1574085847f02160244003802d16ea3b7404380531eb23dec07f8e4f006202043de9321031e06540a684572431042e02983d70b8e0b4c25183d700a6171c085805500a2399a085c36907ae014c2e383730512021c135819503260b4c01481e312ea00b4017800702161b6c0fb8e6b1dee3d7413386d9136507de0f183d700a6171c043803301021ef43dd9321114607dc105844b24324e444f8826e8417014c1eb85c7005e001c0f181f7006602043dd88a30c4a021c2ff818f032a032c11c8641029a0fd44f8820f0416187417a87331ddd07de0c781951da207dc22b814c85a700b4017800707ae014c2e38087009e01c41698b7502150b4e31285ff0db60fe4320410b84d60b4c0858f5d124600cca2042d3831e06547758f6f0062053404082390f7a032c990921a8217063c0ca86c7021608e4065844b03ee0f8c892880c83ef3b4477b80310bee4862085c3f31da2053477b402d83ee021c0488037014e013c003802f1c7600b404087bb1146445c0378efb07c6042c7c341f7806e00bc038800729e61912048c09128a6113404841a9831e065405ac2590185024605a809107d2021c003802f0bfe157432886db03ee1a3c348844b047209640d48717050e0b4c07f8eff0f9a3d72169c057029a2082143c19503220a1403780ea84d703fc26841a980ae01ec0d48ed901fe22820fbc0530122001c0c78195018a1a34061411d803a4ed2048c3e9000e00bc01b80910217194436d862103ed024602b80a701021eec45187bd006e0f44043802f0ace15742aa856304d60b4c03993b90b7e172430b8e531cfa3b2c14380910f52042c0b7811c85a70fa46f0899105a509ae053803700de515c9dc86171e1d07de2b3855d04d61ad20c3c007031e065406280c3089608e412c8ed30bfa13ea043cf2700a6021c7918187005e3c7c01981f70c46121c7a741f787c200bc78f8033010e3c8c0c385670aba07dc1f8847f0036007400385ff06c2155432886db0bd204d4375868f0d223cdc225823904b217e476984fba7224c649c443f183ee0f8478f803300a6021c791818700ae159c2ae897507e202043dd88a3271a23447788481010e3c8c0c383f109f63cd430b8a8a89f706540c88e4a87e33c9c79180570ace15740c880f51cd24f2423f8265050a0aa477841f7810e159c2ae847f010e3c8c02b81871e4e3c7c019848703ee3cec30d83e12772064407a8e69050a4f220fbcf3b0c36064c0c88ef1112e3adc0fb84e107e2057443082f5280a48a2243cf3b090e03d4734806f00da3bc444b8eb6890f515479d43e1805e3c7c7938007010e3c8c0c38057014e3ba4717426b81ce12020c3c4111e4d021e043826b1e3d021e04380711cd20f5c02985c71de200bc00381871e5610c41f08f3513ea47e47934187810e01d4243408787ae014c2e3802f0326065401489f51e3e09ac0438f2b030e121e0b88eb688af112c70d41879e563c7c0f18ed30bfa00dc0c38f1b215248dc74541879e564d544cf40879de20da41b7936508ee10c479d83291d6e0bf44e2405380a63c7c135800d006e011c0298e8b005e001c0c38087090d061e02984571e460034015802f000e3bc479384fb1e6a47e40c344fb8c4a0dcc1b4846d08f60a2222bc00d006e011c0298e8b000e00bc02b81751e36021c77880b50c4211b4047c2650551021e27d8c9080a7014c91a802f010e189c02980070ace157423682850901021e0438053001a00dc024802b031e3bdc7688efb00ae102c77f80ff010205343de82392642486c064408780aa014c0158007005e021c91a862108da099404782a91f1e3dec30e80ff23e90aa630f932e811f001c029802f246a1b6c31080130bfe0054328800d006e023c1b085550269021e043840b083a3dea043c8531eb1014e0068037005e001c2b3855d0c4a021c10480530862115c251848480a701543128049008e00ac00680070552014c3268e871d3203fc040814d0f7a1eec11c9321114648641f1844b298a3a9a326c2a900aa012401580070c9a1ef43dd932111460f8c3d880ff0fa220449c88ee51f5a112c0a6823929891f4602480070b7e17f41078eeb04ca11b23d8c00923f63e4a326c08102ee03fc7c9446d8ca20b7636d86b4811f1a3c05f8690810f023c043802f001a00dc0248047000e15542b1944309b6193407f8f5d1d323e4c23684c129e60b747cf8fa50efa310a326c007005e510c351864c8e6b048c0908a508d47158c2aa800d006e011c26d818f14fe) (q (ReplayFast.packedGroup 6 0x23ee06088fa8f6b1ed43fc49f581ca27d2545c3b1036d202607388088fa303541d887d094d7205c3f64a51a79200349e34a4da4ba1dbc930412b8e1e0bb2093c127025600a251ac13d016916262c4846494670e5c9e54a11898650ba505c65104b927d6070802893e305240c049c58146083a4cfc36d06be0dcc4684991946628d42f4465b888e196a4bac2b700510ae61ca92fd26160ae42f4492384e60bec0d849138fce4bcc0db48fb8b2206b247cc29f17b923962af847e88d70a2c450828e81af15542b380d708d5234698591a306f1229e02493dc914301bca26489785720de244ac0d5036d214e5b381a91b490f7e1ec83de901b0e54406484f85362faa378c6f10bd12106116839500064c0412d482181820762408c09b046d203612e87d785a20de23eac12f03591cce33487328fa316840db47cd87360304130420b81aa082a3e4c3bf06f11ef66ed87b18f2e35e20a7c14f0b4206d23d2c57f26f11cce057824a8d8f1a9c35585e881bf0ad406f46c1872a07ec116825c8d770fd428546a98d521ab42f446a587621a92110c49b04411a8e202884e8cd710148b142878b4e0a1a029c40f00a5193607b87c88a7f184c50842918a7e0a42322c56d2449187630891228277106c09d45c18836170230dc5a1284517261c290268b8f01b4a34418d807e29aa049c18d012516fe0c687a48ac70e1c1f044fb8b4e4cf2268c5a729c5083e1c5820e8947160c9d04487807e48621e2c03d078911b61c4921e88af018444a42d38b5e0b4a0a6c607029911361c992e687e7164c99f43f180ee23921f0c57d28350dbe2be902328350da609681ac860f15dc090838b03390c161bf829f078d0bde2bc9378835315f40d442d3878203a40e242c982b2524a162d37103690a1e24285510b7909be2d08145036909ae1ca900d05d5083e2bf819e841b2d140568d4c820b1254082420b828606c20fbc57d015a04143ea87d725e621ac7e681b6832b065424241d58d1a1dda0d4c0ad033d06569e4807108fd061e32e86e2829b012412c8206816b0c1c1a88304811f45343a6914a810f064c0ca86c080bf1814a08405380c64872018d3211c4900be9ab820e805b01b40754003805a000c0438dfb00be001c017803100a600b40018dff03aa021c6fd83d71be200bc6f280f70b8e011c3518de6810f00bc35d405f800600b46ff802f1bca014c7018df11c0e1b5c212805f1bf6017430893b1223e37da02fc053005a000c7018dff1c0e10946f8802f1bca0f5c02f85c71bde17046fb405f9c0637fc70384251be21b5c0ea85550ac600340238df70882379c26d85c1010e13046f78d8d285e183c3068e171c1e1abc18a93c4805f00b4001802f00e237ec0298e0300da37ac0378def0c3e15742b18507009e37c46ff840d09aa399444b8e0f10c2385ca02862924520bd49a7874f1c2500be029802d0006380c0ea8191279209946ff802f1bde128c6fd840d055100be1438003005a383c0298e031be207542b3818f0aba37fc23f86c707ae171c0158047009237dc6f38ded083213042fe8a6b07ca08e442880c910ee112c2da849e80072ba40038193031e06540478403000600dc9dd80c30352112c11c8187005e079401483d705a60534478402f95d206540c78003006e030c11c80072776112c0d4808f0806064401793c909460994162805f059100be001803715d2001c0d4808f08064eec0c38195031e030c11c844b06e6064c1b48289029a00bc4f888f911f600a2017c08f0806001c5748003006e06a49dd844b032a063c0618239030e05340178193016a017c1eb84351ece3d7401486d7122105360fb805f0299000e047840315d2014c003855d0ac601ac034806500ce141c10580a7035202d4001420b86d20dcc144819114e6298454081451d6e3ad41338e60816b06540c780c304724eec22580070352061c02f82f6811f2ba4335808480bf17f4137405380be014c0358433011d017e02983d7005a001c0c781d51be202d420184311bfe381c6fb86d70be2017c2e3802b008e01246f38ded04d6384c302820b1156229431d8e0f0c1e19449d586eb1c2d082e99093512706042c22582390191059ea0e942f11564d4471b405f9bee10c470385f11be237fc36b84031bde184c2e0941d1bca22a4451847b00e237bc30984031be2064c0c88e0f119209a402f820d07ea37ac17a8166816b02d4016800700a6510c8938e06816b00b40298007016a510c70340b5805a07546ff8df71be2014c36b80b50be2003410588ab114a18ec707860f283213f470b40b5805a075405a8006810f37cc0ea836106de011c0248de705d2484c6f64053810e00b402994271bee17c46fd86111be2159c2ae8dff224622a49c6847f09021de41438dee84174d4499085f10056011c02483e51bce38dc6f640b5805e30a2029c053005a381c043c0870ace15741f0808fa81200da043c0530ace1574201808704162ba405a8f2d1efe023c783848105a7159c2ae828708fd023e16981950322018c9bd8e77011e03aa169c06900ca3c1c9bd8e76816b0b4c003818f032a02d454d42d39536100c2b3855d030e0b4c1f0c06509010bde7ac8ef726f639aa169c18f032a031422580c30472159c0c9855d0aaa158c0c882d300520bdc2f8826f1dbe002430891230dae22a4489814d2792) (ReplayFast.packedGroup 6 0x1f2639088888f7b12bc26f4783896e15a2399c7f70d3b1f8c0c045cf890a120c22391668a8f0ba430482ec816b0a0405a8ec7072e151c90b865d0b9e35e466d8ca9074a0cec1828845102a4bd40578db71b4a32422e7c78d016a30622a3c0b50f7a1e3405a87811aed0e2622480c684e31e346bb41a7856a1f2205acec7038e02d45e4828117d602d475f8ec7072e0f3406a83b71cb63a3a05acec7072e071c5f581a707e61c141408da5016a0f3414b9217076e0e244a98bcd12ae2eec5cf871f274a02bc19990cb14a2498c894930d24be498c138863124890e261db80d5052e397c60440b59d722e346548c5d0fee1fec41a88e122ca168c06a8c7302861c7c199877f016a09a472b4247a5e6186a105c5a10a2e173a0d3c1a71d8e071c105936b1795082e1408ec7038e069c3c18cd7052e089c75c80d526da376c6eb869d1129069e76381c711a6207432e8ecd1d8e151c1cb8733079a0d941d083b705d60bb40f581a3034e39ac113820b0fea20541238249071202bc99c8db4903b3b347638547072e071c46b881d17960f3452683b706662e7a46bc2971cd5151e76381c70a8e234e75b8bca8a8f3b1c1cb81c70df239ac2a3865d1d9a235c05187d522ca3ae41058c4f0fea0e2446987710aee30f246bc0d5044e0a5c75c8c4f0712092c409881725e6235c0db853b0ee137ce29283dd098a152422d45479d8e151c05181c71d9a02bc40e8e031775207673580d51d9a089c3998ec7072e071c75c83cd076e082c3fc881d04ee1a6c371420b912a082c6a247339cd60a0414b8eca8a8f3b1c7358397038e0f341b283b71d721ccc5e58d431be6376c2a381430fee1c7c199834b26211cce1408ecb07123adc2a3c2810df21ccc75c8ecb044e0a5c76383970a8e204c12281eb05d2068c23447339d96089c14b87331796350c06a83332196294489447338e661e046db4e6b9cd63362774d1ab06f13b9e1e683bb03a13b96175836507993b8e535824a84eb0ecc40d883104e93b7e1e181d89dbb16b40e24ec79d8e076276cd3c9001a4f72769c66721e13b462bc81210a4e1332399c38908da4f943994ecd85023b2e653878119513b1e0e883bb26853b0e1d583b31a89214e40987e7070e02ac429824b0cba1dda2a3d2f30a8e22546a24853870e0bdc4294ca58c621cba3c1cca719521e0c6524ebf853a0a5c6524ebd94d60912737c7f11cdd335e66b8cd89d730ec41d98bcc9d6f1e045e64eb38ac2154c26d4dd997d60a5c5ee428185023acc648c78d1bb10a061408c911d6739a46f08eb29d6b197490b4eb385020762757c72109560b162d082c49d574bac0834ea7904e0612715c5791c553a7e9e4800d2779385ea4580411c2d398e2bc83811c5704840ce4d7581421acc0148219052532466488d749c270db416b825c909f213c60c4df1872a0b9c12c81ac99231e246bc46df8d060ae67e783cc850339a464886df077208f414081d107720cf47098e2b0c5a0ae236fce69112630f41ca81d5186615d46488527067a30245f5897d06560f2411e828103a22c2c09080ad03361fb43f587d90fc606140c0807f027a05246138c450b5a071406786df189a398c08246df8d061b7c95e8df10a9e18ac314850e8dbf1a0c36f863d1be33a4c1ca87731be23a7c382823128750a063b383950b260fcc90b82e305aa0a040d64e9f872a075490b877305c24efa74ec2e303593a6609093029be30e546f8877299230e546488e9787720f3213cc39503f209e2648ce6917d60e541e683b7077607446048c91242e1a0c7318e5e9d1f3a3c6a24e93872a1c2c34487729d1f1e246a04bc9979a1e245e446df8d061b7a719c6231c661cba0fbc49503ed3a2e056819a9d130e2c0d44e759cea1fda743c38b25f539e61fb84828cb747fc32d85e88b9f12ac16242b9832208b42e788a1289a11ac0e2801d1cf20ae42ad865110193a0e38e8d3a9d03382c5c142b985724eaa73ec40920bd39e60068017072a07ec12e825b0d16031273bc2b5063d38ae1168e2a9ceb1f8c0c14e738c021b9a734ce69189d39be46d87709cd71e0466d4e698f023142733cff1211203ec8954e659fe23f7c07890349cc70a746264e6180ce057272fcb831cb7050c1998e57a252231c8da4e53a6fa4f241304e4f87ea392e2d5847e9c8f0db412d4de58b56379271dc0650106003c0754e37a34a4c0a51fc783147d38ce2e8864299af1e4c66b4e2f90621f9a715c0e90511389e38c877e9c4b01b49be426b83f609aa0b1c06729b200440b14e1f80d2513215cc7690571386e867903701da44b270bc0170189384e07493c2844317f401f82209bdf4fb4a6c4a35845a0c02360c67f0d810c061e08dee84f302ec12d427584f20d5c1398275019e1df451a81c484f30bfc180813d0efa071406782789c1f050c18147d58b1a1f52705c5a326e9122603984889c0716449d04dfba6c6141a6f5c11b1bd537ce66c8bcb0416350a40fc36d05e11a7634e881e98bb2e3444a8c5c9be30b8412e4def8d5e4cea6f6c3991b4937ae05181989bcf1a1412f4de591ca141a6f0c683242d248e1fa843a8a8f4bcc06a89230a8e06da6efd305026937663ce8dd89b4b1a043bb4d4d870206a2648cbeb01aa2e0a62cc3f509052ba60f4897495371dac11883789247062c979881b124620da44ac5a31129)))) (q (q (ReplayFast.packedGroup 6 0xd6c19151fb88f210ea2cdc59b0b3a16645e351f9a4ce40d4205926ca373156c24051ad8b36167453751ab874e09ba8d3c07327a9468e1f8848295170354545517381da03cc07780f71fc9459e2d585069fb303fc07e8fd8a2c701d42005153802e003406145c38b862a1a8a6c6330bd13fde8a9926e9c37386c8a68ff701f2423a7dacfb522a603fc7fb465b8bd208c432d51539f6a450a8a6c0ef01e63f9a8a5c2971901317e14d829f18bd007e00f8011018d044e0898132a23f078c88f477b8b261dea89dc55b0aca11fa3eac3970fa944ae03f81828c6b0fdc31a51278f164462892c423254d069e0c881a6a24715cc466511f83ce097288ec6070d2d446656e848b15a5430632e8002a16f03f47f350a996a6358c0568ac8a10f2a7c551829515912d6e2b9856f0ada2d6a81cc71f16793f867f0902f01fa4112709c3951c253ee62a68fb8a04f1e2c61c50158b1e11924a9c13312a5177e2e885de85d70e5c57482ed05d6078c0934c638b221192123c247113522662e68c62801f003c00680ea89a7134c44c4be794f62f9c14d8c10a01b4afc967841720d53fc6a1680069fbf0e5480a4fd3872a4cb23ebc7f303690b6e16d87d69fa3183431d4fcf86da0d7c178481f8c0618049df825f04ba011c40f4e578df6395a7e6c0ad16312f5614b8cb894e329c45ea4fc9872e063c4bad30b12ea0de27dac0f301ee41aa5eacbe51f6a2f5a538cbd514e13ef62ec85cd0e1d3ee62a8847e9f6b0a5c53c4da98ae215bc2b68da89f633ea481b817522e53eb617686eb0257151c0954a73a37240dc0b4917294e329c45394bd5853e0a6c5ea4fa9a4b640bc0bb916c95670ccc5594a71852a29c214cc0b10cce0a627d2c3b104dd3e862c593730ee93e7e10b86b305193e6e9c9862127a13e4e28f81450e6609ba72fc6ff1cbd3d3e1d78f4e84ab09541bc4f8f831e164c6ef4e0f875a383a7c5c33303053dde30487109e5b3ddc7968d0e9eef1bf47bb431ba2721d3489d411586360452425cfe521da05dc84e43a38746212a7c3c01f003203aa378d3050de215a20fbc3b101aa07da08ac1151f071bcc160427b84f60ca247dc39b11f506c60a181b086d316341cd80bb06d13aae0568eab03513dfe03993409ef706b427b825a912b0ecc44a4f0f823e3c3a7bbc6fb1a1108a6a5e8043003204da052c229014a092a766c3c11d993dce025825a9edf05641694f6b896a15a27b3c58d21693d8631793949eb3123c0834f5382464c0a7a7ce0b0e3e383e3fb88351c1d3d2e29581848f8b089c1c187c49c1f0abc1978e0e9d973b2c1664f4790560b327a1c32f05993cfe05d81ac9e770e741bc484b865a212a79bc6070d1d397e1c28e5f1cdd3cd6010801b01d50c0e19783029e631bfc9814f2d8dfe37124f8c51f13e13cae98a85c89ccf0de40f582ad070a047c73385c89e4712e437b4f1f8ed20afc1bc4f1b803e00440624f15803e0312788c32f0595041614e81049e1f048c5b341d5873a0752785c3bb06860f323edc7ff0fb6054272fc1251cbd3c1e02080c49e07173435a4eff8dd61cba77dcc5d06260a0277bd31503313bc61c987749ddf1bfc1664eed8c4a17a2775c58f0d024e82535c58f06990f86046909c85330a6453583e09dd30e4c1e648398dd64e64397469d905a20e217fc7ef0331082619c82cc83630eb441892f305fe06c410480cf051109fe34e87ea813709fc04d4ecd906220dc11282d301d204f4144820905fd3b2e3f2882e9d8f19743734ec3844a0c0275fc31905113ae612e8eb780923a7630182049d03180c12f484b9d02212a747c57f0b913a0e31388a09d03503c1e34e6f870a15e4092819c829f0eb40a74e6b8b9a1c42734c22d112f0f0444b4e678fd620b41654e65815a395a72fd3150599396e00880190105395e2bf838b1cde083a701c26104ba01248604dfb8042004c0624dd99bb23a0c6a24dd98e3e1c846e849ab86fe092a05ac0b51355375e81a86d3207102d605a8c4d989a1e246284db7801a04ca6c5c017001a031a56ac023002a030a3b0c5a3076a06d211ec3b515a902d605a83b91cd20e641e6833d047a0a060748bcc847b39a41cc8767047a4c2c1958da5112602d414081d10b26485c1f9867b0df21c1417182d5035a0de411980c7002a1aa43b047b38c7a0fdc21e47619812314461e8e810e3e149c3fb87b30ec218dc3724cdb8a56149c6c54cd78d5e4cf2648c3f518e716ac6fd4c5d81d21abc1464bcd8d5e2f2693d828c97771f8c3fb4b8d8c0a1a42528c1e703ca0a2a429c80910a5293622390b492af49748fb82432195254e17485470405235e30386908d631ac435985e891a7175c348489781d20b4c17d8073051122261c68e9690a70a349ec821500511ec63b4889685f70a3c144862d2899026e04d92e484e31ec41384275a916010400b80c2816b09d40eb8e6905f6063c14083990ece02d442982b5077e22241bc40ed9cca399c07680f5219922262c98399242e0fcc8d58e9c90a709d41a280b485f7076413ace6907321d9c05a8281079208f413a8593242e0fcc17182d51dd206b213ac281016a0cac734889317d607446ec83c9067a0e647618bdd044e2c2c6288c09187a06241c388530eca149c09082f7106e1fac3f181810b5e0bec13a427184e2376a3d8c7810f612076a5e948b0359) (ReplayFast.packedGroup 6 0x11fa002cf770c120fa43b585650ed2156c1b58371000a1c64111897b18961c7c60393190641088e38c876b0ed20dac1b8871d0e4226346078321275644ea002c6091eca1dac3b3822316ea1a3c34b86b70472116472e8f3d01fa001222cc76928fa4cec3968f2f1e1218a498042239f6e51f401a41f3897a1844369942e807311943b3803903e611549a941f3807207cc27b85610aa6088c26c84650ece116422993528a8f1844364941c88b313dc22c8547097a3d942fd92230c0e3edc799861d115622a4990938d269917ee27b85f708b217ec5ba8de91c6917ee7a887551f6d17de7e58b751cb1151e2f885f91f7d116625e84f707d217ec22c85471d1a13545ba85f91f95151e2fd86031eca156c1b583710ac210dc8648c2d282a521c2878065064630940e28c0329461c9c76744d59eca3a345ba8e0d1e66015c019945b01fe17da22cc76708a630dc3b78546807307cc27b8fa3007213547cc403983e6088c2328f29097a23c47ce861109ee3e8c2fc804b1eca1b2c31d88ab2642516c01c84591c01088e0f984f707d23d943b382231f461d5c750843d18461bec6154ea189ee3e8c26ac5fb09a93a6e61b86fb185d30163b3876f18551d5e11181f31e52012c996846509ee3e8c7a48c050eae3e52602c8f109ee012c7b28c0505e63e62602cf491f3a3e8c2fc861124f622ac990803908b3390c04180170d3d00e601c845891e313dc7d18607244613563a88f48844707cc27b846507d21dac3b3822308a61154602860311e212fc34786db227512fe3018f650ed61da40f18fcb1e6612fc2f486270c423c3426a8fc6897f25c44bc8437097e3eaa478c6031eca1dac3b481e31d1a2dd47068f33006603fca278fc70c4223c42f44e8d8c063d943b587671bc63944019868f1c621b6c07f944f1ca9301622a845309ee301474d808b1d1a2dd47a88e0d02de50d47644e9b88a6301402583e9087a3a6c72d81329d37115427b81a31d1b38d472c8de98eaa3932602c4f707d23d943b3922305be181c7e59161268210f2380c3e92275151e7aa89770ed61da41b5837103c6180c2f486270c460c847898fd705f23012111c4650ece4d4a0f9c4651d361c0411181f3185e1d9c61b8f770df63ab2111ce9b0e0211947b285530ac212f426f8eb30c12151c1118ea08e03114c22a8ea516ea388a2a3cc21187214bc618947d0e3a3ac2111c76b0ece18441118e2302761adc364868f1d49088e2f88f6516ea3a947468453293e088a0f9c4651d36151c3b487670e1e3a6c1f48f650ed61da41b1876706e2078c75682ed22c2081400a8045009217a46f4843d1c4607cc3108ea88a8f0d8c2a9876706e2158430386090a8e3a9475684df08a630bc61b870117e94d4e61c8781186d4d3e9c6876b0ed225c42f486310ef23be29a6c3e5000206fa85ec60921794d1e3c9878918ad4d0e3b48631062a1cba8b0d16118554d06022932d85be396c09b52238096488a85ec7690ece13dc85e5315985a1e0461550bd9d661c3a7b2d0bd1eca4c54208840b1ebd4c5670084051bf13d9685e8f651bfa3d6c20e8f7c88cb15942a9846716ea1192972cb750dc542f685e80650ab63d942b28480a17b100c85e4f6588063d949fb931483ff0dd41b181ff040a181c1304f65a5ca3d347b492e508561da47b28749265a3de23a4c7490e763d047bb8f74a62b37e4972d2e50836108c20193f71c014b967a693151c12100c9fb4f4d83c6180c7764e918ed218bc9724a119e9a3d047aa8e910d922842930c03329d145363b5876907ae4532307d2611ea10c767a08f691eb6183c7bc816f1d76140c18e5319a75611fa280c50126751cde9899318863b1da4318831d0e6d4cee3b48f178c621cb2782d33b1e0a3ddc789933f0e763c5a99fc76926594cee1eb876b0aca0ddc2ad855303c61d1c78b8f610c121d4c789532f8e9a3852996c62f09fa1cb246bc76b0ece00d472e825911ad4c662f8842328b53dde3b487671eed185631d861524b53dde1708f76a62b10747cc531182d23a82980c4d51f754bf63b4872d0e5e138417a92fba7b6494a776c76b0ed20f5c77652f78ed615941bb855b0aa63de47ad92ef87ae3d82973c8a3271a5264914445988b24e42972c4fd0e6d3bd67d387491e91295e78080631ef922964528ef51e82184c52b941c914b0f5c3b585650ed20ddc2ad855303c64b947b085e90c5622943a48f78914b22943a48fd4a5cb181c304927b0c261d54789527b844649863aa8fca94af1b5c7a445ef8be217bc7ba44a788a617d452b84a680b7016c133802f8c2600ba75fc36d1d7d497e090827f1c5549760a19375065e1cca73fc4451cfd496e02a8080a4a7187c9d74ad98aae16f2567d253159e122c56c52538932124c6c24ee5871a3b9224bc497093a2b2a6dbc0191b6d490e9218c2885730e3c15c524380fe2a1291ec19b263a16da91cc3930ee513ce2b6859909e64c0a91bc587035913762c0852d09b948d67439465036924261c98da4833b0e140ce406f80de24220dcc3b503713a2e2be8e8a8c9b017432652258c020802791c38528010afe15f8f22a4430dcc001865d06c2098290fc585248548762d59352a42b0e0c90a436f870e0dba39ec0750e793c7e0c98f1ea4374dd4607426b8c0209aa90cc4ff22c5484e82a841b20ed483e1c3819ea40f)) (q (ReplayFast.packedGroup 6 0x18ac7848fbb04d2115a100c089006601ec09d8f4d05be077422084651eca17c49c1884d2642228c4558c39040207ec28086b71fa1080609d808904023c34309805504220bd438f8e910069080609d81e3229a182499f8fcb0e7600d20eec4651eca308209dc08900f60b7c23280051eca3d6c09d843d03ba3e145ba8fc51c7d07760028f5b02760b7c044807b087a11947b28453184104ee04480051eb600cc16f84651eca078c301813b1f0a17d4229939110a222d40ee8239044608047c442238d7252720eec0051eb60b7c09d8f8508a602240198f650bea4e4442688a30c060f3c3b5876903c61f1c85d80150bd2188c31381dd1f223bf47c693b705c23d12044c2df08ca00140f180890c063d347ad813b1f0a114c89d82018ed61da431085e90ece07fa09dc0051e9a3d6c30182df08ca3d943b587690ece078c5ba81fb044638fc7c4845503fe17a4311863d1d463e42044c005011237f416f80051eb63e040228f2502763bf42e08edb1ce104ee100913a81130b7c23284c109ee02247068df916ea07ec2808de30d6e183409d450187ae0b7c232876b0ed2078c5ba860703f617a435b860b0c5604ec72a437787ae1dac3b481e31eda3dc4303862b0bd1022604483d708ca1da40f190bd06ee1d4c3a38fcb1fae07ec176862f23fd0dde1eb876b0aca0ddc2ad855303c63eac7d786070e763d847d9408980d6011404444f789820f5c16f84650ed60dd43b4836b03c63edc7b48b750c0e39348a685e91e5e1154784862b1f760a2c26ac26917d1130626084d4811310cc04444d589aa0f5c3b5876903c63824708862b0bd2182470a873b0ea6386499f8e0489ab0b7c2608df908a61ae434d865d08ca1b8461a44c1808a01ac04144bf8e924bda0eec60b0c42188c3138f891f223bf432786e903ba1e9a017c055005d11669d1925a88af03e402a91f485bf00147be8f4d1f320b7c0028f7d1e9a3e641eb876b0aca0ddc2ad855303c618247b08f771de90bb63b5876722390b7e7d1873b0ea63e9c99f8f9484471dac3b386db0d1d017602e80f10cd508062b2855b044507fe50e8781142907ee3b587671e6d07ce2b291b880731d247bc400588ca3d940028f5f03f63a5427b80391ed218442f781f31c722dd47b686c90c7622a49c681ff280e39b20ffc05d037d07ce0518039000a07ec74a84f7009607fc16f8200807300142328f650ed61d9c0f1860300723db40f9868e84033d047ba87551ed107ee0028f5f03f63db45ba8e391e4203f43b382010f022a1a100c0fd151107ee08d80051ebe11947b2876b0ed21d9c0f1865d00723da430885ed0d9218ec454820112e230ac6108c290cd22f6437081fb269e4eac7bc82ed1df107ee7b285530ece158430481fb09be45847ba4201800a00e47b486111eca3d7c1f48439087a08042e6860908ae3de422c92fd1df1116608d940d0a0228440b58eba88af001401c8f690bda18447b28f5f0d9218ec454846507d215942ad876705da1c0477c8223819a1202100c039000a3da42f686111eca3d7c364863b11521974232876b0ed21d9c1118f790e020bb477c820127550bb69c688a307a2077491492530e4a1c9c3d38c570cc230e2111c00500723da42f68f5f0ed61da40f182230bd218c43148ef900a63dc2111c039000a3da47af86c90cba08063738982807300142328f650ed61da43b381e30c0607cc01c8f790c4617a44c489770cca260a01cc1e31eca001430181f31ebe3c843688c5504021c7c38e92fb1df1001623283d11eca1dac3b4876703c600e401e80050bea088c30182ed08a6308461b897712e630e49c885e9109a182c31086230c7a30d435c865f1faa1c6c3d342ed8446180c00285f5007200f408d84651eca078c1768459097a3acc1f28f77109a3d249c681751c02011421b9387290e3b0422b8fa688b31da43b3870e85db046c3b587690aa61d9c2b084df1f4630142618e9b188225e433285e90c7a30fa111c005007200f408d84651eca154c3b385610446182426f82ed0c2211647d184c3188230bc332942e88b353a4989854685db3e647df8453098630ba111c0050bea00e401e846507a23d943b587690ece078c17682231f32114c61b897712e630e49c88c350cbe17a442686b90c16228c7dd87a7275618a47848fc30e4648a2111c2ed000a119411184530d9230d2111c611000a00e47b287690ece3ca4365822285db3b1c002c03908ca3d943b587690ece078c0028f9d0c0e1a3c35b81f31f321844111d42f097a130c3878fa283e71dac3b48767262a18f42f489890f022632002c005217a00e408d80051d660fa47b281f30c6e10e461184c109863eba0f9c03902360014759846507d23d9417685f70986308c4bc843b08720f1425f4005807211947b2800503e6088c17685f70bf2130c6118979078a3edc25f84d4878b1dac3b4876703c62dd43038e4d0bd218f434742ed82360d8c2a980a308aa06b46178121160d088e232800503e600e4308822308aa04ec61786d709863ce2111c039000a07cc308811b1eca0d8c3b383710bee0f14261873b109a3104a17938d0dfa1adc36b8bf711ae1de417693431de507ce3b487670c121c3a002c039023611947b285530ac2137c0f981e30ab61da42b2876b1eca0fa430480050a5e14b44b88c21184e17a42488c290d56) (q (ReplayFast.packedGroup 6 0x17a600a939e8bc7005499b45e1802a4dca09ac0150269176e00a85e88053005401440db808e036a191c7cb0646086a2e9c76b0ece17fc34745c18c4e387a2c7c7c51089157630881fa8047008c7ce455380824fd22a6d38f271114fe2e6872c833704840cd41a1871602c40d0422386720cec5f8421184460842280c501187a146461d45018a46145c6224465802a181c2f14087802a021c01b445780224faa1efc87f10d907fe1db81fe87b30cf49ae43d787724c3a176c3871c5507fe19e9202804f0ed41374015802a0f5c4c04023800a002411f8f28803b103c2149050802b0f7c1eb8981002a0734011876d0039008e1eb8981002a0bb401185b90b81008e2a989e8803b1e042a989ee802b0f5c4c080150b06009c22b868507b21ba200ac50103fe14fc28083d713020bb42f085d3002a008c2dd85b9018a007434b8ff1260a119405880ad11ed11962328e5108a638e229fc50107ae26041768015004616ec2dc80c511d200744a085e10ba61a5c4938ff10cd202bc7289304803b007401b930506c60dd4002825a8a030f5c4c082ed0b7216ec013801d002a008c3b391e5260a032c01b44bf886e14da23ec4ab02420a4441e446585da390472185bb0b724c121ebc78b13190dde848845522b10a161c685ec8443148c1bb40a981aa0a5c887402781520f641eb82210902169c4c080270f16291a110c4650bc2174c1ec847d0b1e318c2e086908153176c2f086b50e02009c4ae8a4708ca1c6c49e80a9019e08f425f87f503aa4d243f489c5148102a638d83d707b212042d384be804f11942ed85e10d6a09942e983d707b2140401385a70b06115c240865d050a000c98287670d2208e405486d9000a0f5c7928ed51e42088477940a9800a0f5c7808a571ebe3df4004861f007e17f4054402793021e3c4c085db0bc21ad43808501093a11942e98027003a0f644b284bf18c61c6c34889b10b820a8c2d5815f146205148db45018f122472232c5010bc2176c29f85a7130211f42ae854d0d6a11943b385e10bb6174c00e83b907264af4349822d06f20f341448309289914fe2ed85e10d6a1d9c29f93050b0a170438081d08e4b04847454299870e0a62391c00506ea0d8c12e471b87b2164406084668e030f5c1ec85af01d212022c7c5e10ba60f6456a846708d2163c34844bf87b212fc2c781d50dd32b5423346e182ea457234ec5730d39125e5678491092d1b4620b90528d9738ac0908ea68d7f16dc437889e8d73048c92e469d8b6e4c7479146658fe616da330c11f0301197e9798a8a8c9f0e7434187728c3b0e748a846159cde4694264460fa356051439945fb82860cbc88845f98b1617de34192bc8beb1a7416542c7a132425c84982c7047e1dc22f7c39f035917b619e91648bcb162c26d45c18ece063c2c99304863f0ad419e83b7063d156e06781b286ef048491e42ed86ee0bb22a9c78d0f2e292a2a3c58528c50bb6a31854705da0f5c00e83d9004615342c28a0109020f7c3578a050f0e27440e580ea8a8f169c2de85850a0314045208789149514fe00e8015277600da280c7930f02291a27bc5a50a0d13561dc939689831614253c5a50b790bb600a8403003a0214176446588ca27943c88a4688cb1e8425342ed85da119225fc5e10bb6174c2f284bf132228fc51d44bf897e1e3c3c28a40897f291c3cc8a4a894f1e3c4f7446587ae119482a9061080a41aa232c3d708ca104420e929c88cb0f5c953840b257d115e2c193cc87bf169c1ef42ed85da0f5c22b4459884639f222bc45720a2103482944578832101c82f42ed88420bb21e2c31d1d110dde1eb801d002a020c21d431d815a20ca187c7eb10fe131a176c3d7084e105494d42df861e500a155c6510caa0a3a136c5cd0bae1a4a111c123023e2c22108cbf702422c0a100c05101ea10a404041fb8be618ea0eed1f303ad04ee2f9861c81131944781868e80b716147784055816a2a0a01cc5330b7900160f1813b00aa45342f581dd1e9a022416f8f65000a3da4797803308a64e4407f86d129cd00160f1813b00aa453430481dd1e9a022403d82df08ca3d943b3800508a600e479c8c210e76110499f8f3c8073114c01986c901fe30e461b8785094d001616f81dd0d92078c09d8055229a17ac45e82651e9a02240028f651e4203fc01c8f41063a18ec4568825289500e609d805528de0c5401c405583ba04ec7a6808905be3d940fd86c90bda08047908ef900b6015473688c908f63dc2100c2df03ba3d94044813b1e9a07ec3649261264222ac29f8ef31e0a22920fdcf691e5e3c2401985f508a603fc22c939083bb04ec7a6808905be3d940ee8f6d1f6e00cc2f881fb1e1a3ccc30980ff0dae18520fdc1dd03c61da43b5813b07ae07ec7e3862b0bd218247e580891eda00cc7a68fb705be3d9445e80cd04ca3ccc73d80ff0dae014404087bf104a0aac39d83c3006a448430741fb83ba04ec7a68fb701120b7c34d86bf245e3cca0eec1dd02763d341eb808905be11947b2876903c62dd430381fb05da47fc8a6862b040211547268e551c6238b42f8826c8403078c09d86071e9a001425f8f6883bb04ec232837506d6078c0ee8f6d06ee181c34d914d1e420a2c26a8ef883bb077409d8f4d07ae02242328f650ed2078c01982011f6e181c0fd82ed23fe0f148a68f2f0c16) (ReplayFast.packedGroup 6 0x1604a3141f983f21de23e4c2bb259915763018625086a191a20bc4170ab9155e2ac855726ee37ac9994799896239fa3bdc58b06110c4e1cf877a861318042ff84ba82330c4c18481188f0b45f40b490468bcf0ef42f34257800a095a2c8c5910f3117be1d685ee833715e40cd41a18afa068222cc41b08b11dde1b28ebe8ea7033c8b9423f8b0208fa0f4c1e90fad1d2602194d88e0314b43c246df871e3a5a1ecc3b707b106e62d181b883a70d9c0e946bb914a2d02352c7671bbd1a7e3b38f8e8bbb17743a4465b8726487a2fdc39b1ef5179e52887528b9f16ac2e745d58d8e196a1d1c37d0745127619987c885b70ccc4f8426b8bfe09aa0f1c00505b5074e1ba870081d71e6c3c58c5481870af437b40a98ade409a012c4af0a5e213200dc7671e75004e009876701520e7400d930b133e074a010c0ad11e5006e054839d0026078c01080c312220f241dc83b70dbe24644c8897301d6313424e80a30d3e23a42f3801b0f1e0a7447989608037009400d815d113e25642ea85fb137d179e1dc89b50f1e26ca075c01b0042070407545d59302256217ec59d0d4904e61c281a8815302a4061c01312fa25bc3c8898a8027006c2c2801312e20e7c09c892f035a072406183bd1e6a1752061c013073e04e46d291e5039224bc17e80c28bab52f407642fd804a006c0ae878d139625844d68a1902860a7c05790aa83cf14c435d41e587ea1f2a09cc9010187004c0e6896e802725cc49e8013018604e44f0892903ca433424a934913a5079605580ad132a07544e9413992e62462009c973123247944b981e51dd61ddc49e85d5002600942f389291372079c38a813913ae049437f90a483cf24f44b98eeb13a647943bb85850bba179c11f84a713d61cb44e689db0e3a123c87b41e5a3ca24f44b985850ece0e644498da50eee249448c89d7132a24a40f181e905d20cac2ee81e503ce179c1c385a70b7a14440e781a724be04844e1872f212a0bf485349258026009409947778eee24920e1c0ab0385030e0f381e31232030c1ce825a9233079c0f1839304b602a2488c1910ece2632480c78d0f3a290a24ec493093a2832479c85301aa1ed2474c1e903c60e541744777815602b44cd47118a52336a14ac295078d17be0a188e8894f169429685bc858f14b425342a18a4e497a134c0ab0331090e3a690a08483164c2f740c38186262447982a11221030e48089e105462652054c24101860ee41db83bb0036009412189ad01522582121c5e701860edc2ee872f04820ee41dd83a103ca006c012815d048625142d189690e3e050c8d9826704d2489a121c9450e3e050c8de424181860edc4b640a982ba050c4da801b004203ac0548918847f14cca3140c381861d9c065c9850f02262a061c01303ce006c0f4802101860e4c4b88379000600dc32e87770195030e11f81e7003607a41e580c2847f249c11f838d135217542f3871112ba0e344c983910f2a268c4c18941067245fa11fc23f124d030e1bc818f018600da11fc391071a0b1c06185d50bce078c38889670482090c11f87512171090e32e81e30ea2255a120c1e3048609043a891f692cf259c12182412409030e00980210185259e863823f21a5249e0f381e9134a0de2163c2c711dd248620d911a858f000c9858391071a0dec009802503c600840618131124e24844b5898512ce083c2bf811f0fe2236c1e582c6922703dc48949a58026006c010818f018600da4cfc1e703d20e3c88f90c106f12646346839d223d26361dd83932615262614f82a51349260e0098025039a04c24c0c91101aa26ca4bdc1af039d1c9e393830292f31be416644a78b02129a4bbc97712f2462420e918092f3102c208918292ef40148018405200d24be009802123ca36940634925924a02bc49749758a4a1b2a4b9c0130042030c0ea8dfa92e3063c3b3839f2615259603f8f4a92bb264c37e89a89283264c08f8924927b1e344c5492792ce02ac4904303855e0c0a232c3bd045a0a3c0c7839b06f20aec15e8465016e02ec01440ed81da45cc7ec8ff501f2423248ec0af015a2ca247bcaed0e3e2aea478c8f1202e470c0ba915a91e323c4803816f22f523c60b5816920890bee17d8017802e003406248e98a2a3aba46bc581264e14cc2af84da8f9b1a343e648d18ec615dc41d48c98afa04840cd83dd0fda1fac437887f08ba152426348b587ba15d426648a98aea37ca452c89f1a3a1e346a4489f913e07346a048a3a42a1fd244fc78b1a9121b637f84c890a71674545485181563b8c91647f3a6061fcc137484d87ea459a232c22d05124c24232825a814308b405b80e3014120ce293833b24bd1cce39981b490130e643ba46158af2049430a420b828a082a3f9c87f0fed095e128825706f11f5e31186f30bb51f2e9b193e6837f103c24f939b037d005604a804700291f1e31493230ca204d20b3c03b02cd1efe328862b0bb51e9e08092eb033d1e6605e84668f0b16948d443ef8b3a1f5c2db4015802a0fba175c01505d5196e00a865a8ef30054574476f802a25d23abc0151f911d5600a8fa0824f00540934753802a214a358c0150d611d2600a8d748b9f00542e746c7802a1b1a3a3c01510111cee00a89f48e3700544684701802a267a374c01523fd1aa600a86a88d2300549fc4671802a4e922f6c0150ce1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf3c1ea83d107a625c4496818b0b4601fc41e8863085e1de42928934878b0f3c1e983c4936b16944da854f0b7926d626881cb129a26d40a189c7027a169428485070c5e1ca450d87890f02283c5098671089926d626881cb129a169450d87650b460ed42a5856b0b7915ee2bd893f0afa284a497c3d507a224ba265c6ff09950c3e18789b50f1a286a4dac9b514d61e343cb8a48936b1e743c68a44936724dc28e892c93634dbc27649ad8d0240524d4c8671349264e28b89f8863b149428e8a1e861f0c743bc830e91a30f3c953430f8f1a0c3a2a3c48f11cd0c3e513854712860c3c1aa85251405151e2c39463063b14443c68547145e0c744688962863b1e344c9878d06aa280c18e891a8aaf0e942ab431d891e0c724d2c3cf07a201fc21745478a5a1e342888355079e0f441e98a03144e246c03f848f0aea0c3c3cb842f128629244328547242d268e24789f69337168c41e499586aa27f44ff91e51331241622d83df87be1312468c5a112c24dbc8d5488f891a1254482455787020cd481185c88a8f197446843a382920e8a1aac355111e155c4ca854712be072449f49958aae223c1aa89950a8e257a4cac557111e16a44ca8991122926562d48557132216a42ab888f0b7a160c2c08a13133628924c8c5850b79155e2ab85110a6626443c68994933f1bfc30a49958aae289c187c3cf07aa15e4090830f1cc526461aa899112c6264e0e4894293231e342ab488f8f2e155e44781cb0aad262e2bf8579144924be497888709d9155e2ab835511d5259e437846092b315fc1e783d502420c3c183494fa34a38aa2cbc3cf07aa26222abc3551322223c2ab81cb12bd155e4c581cb06aa25644a785330b0216f41c5857f03121d8c1ea83d30b2e20f43f385571d1225324acc57f133d223e4f6899113ce0d544a4899313ba167c4ac8967031215dc28a888e93270d544a4853107ea16a42de854f11aa06ec2834991932227b41aa89490b521d942c283d507a616f44ac853103922774495859f031215e486183cf07aa15e42938988932316141aa805b03961be44b18355079e0f541e89463047e144429881cd129e254448f8579098a1c742cf84eb131b221443d498b86aa25c60e581cd123d259e0e4892a863b0f3c1e98d4d0afa0c721aac3550b0a25c2474c5a3076a09bc28b899291a321ac22d483f907e11721aac9a311d2259c1aa823f079e0f544c588d1143e24dc2bb899491a31d8c46889350afe2642468c5a103160f541e9851711a226324c5c7630b0e07342de8597144e28bc4f68577028a0e9c2a548e99346259c1aa876303160f541e985a31316051411f8a1f0aee20f43f3830711d224da4c5c5a3076a259c1aa87631316152a4d1c96706aa1d8c2d285bd0a9e15ac1fa9167027a268c1da85a30a95268e1638a2712ce16942de85870ad60d544a1899f879e0f544cac121132a0c1a2a5c18b07aa0f4c2a587fd03690d564b38355145a16942de82c70b06161c5128a13127e24544cdc1210ad60f3c1ea8e8b132b1fac43f8527098d0d564b394630b4215ac2c08a250a2e25841aa888693271fdc98d89609323062c1ea83d30b42147c41d898d910e25824c5c56b28c525f60c583d507a6152c3fe87f1036e03c40cf457b8afe15ec498497192ce518a4b4c577111d259e29985310a2225a443e89670b42258444687fd235625c44be89831309262609084c6930b0f3c4f6805b0df23b440e68942930716844b0888d0ffa009a4c0c1cd1262242449d497d8a6214cc4b4887d12ce14442d08961111a1ff40a28761144d25c6298853312d221f44b385110b42258444687fd23560d544b88a2513b215fc4b9c1cd126925c60c583d507a623442bc89e7039a24fa1aac5a112c222343fe818b125e0d5413749678a220f3c1ea8a1f12ce28b44b7c6fb0aee13124b3c9670aea15e45048937073e07344ee8da50f3a28aa4b4c5330a62144444389690a76258450f8579126e07344ee878d145d25a6299853112d225b62d185a1145d25ae0e6893692d3221c288818b07aa0f4c4b08a1f111e28b44b3887b107a1d9451749678a220f3c1ea84c5098e1be409083f3126d223e1e783d507a61d8c37d8ae7111d25861ea83d1028a13b24aec6f900b5256611f89d8899b0e349d644cb899614f4266495783463dcc09b427184e21e7c13887950f1635fa0f1c24f03c5251605a8ac4928302d4575493d845a0d7415d825d2612012401447b5815a2a2c06a829d0f690c0e2e48e2f060524be1e983d5107519d633a85da925301c446f4927808e3c5409944e78d0a4c5a271c4e709c64702492c5a7034924668e091cb09c64712488c911023e048c5ab49119662048467d40158c0a194c2ed4013802600523dfc0130f7d1f1e00987c688cb004c232490180263bb22eac0130ba91bc600986f08eab004c3aa41278026049a34fc0130d3d23ce00992ee8d63004c35845cf8026173a363c0130d8d1d1e00987468e77004c39d46a580261a92374c0130dd11aa600986a88d23004c3484671802619c22f6c0130bd917a600985e88bc7004c2f145e18026178209ac0130269176e00985da8053004c014420384ae080a477d46d0ee923a62c39462914b05b40bb900e8197036429b40138196004c477489f87321c523ebc3812046398a3e5c52d09a100e62c080388ef3) (ReplayFast.packedGroup 6 0xb142938a21112626f449c83f30e06485c28f8a29095e14ac4fd8511189a19c47a789c90e564f9a265c1bb090502f631184c50c8502e605c80bd0051131630085ff0625118629482c488bb12bc1e242c5858a1e2c216445b8e561782217c781147110b60d9897e861f1e3418743df88f2143a162c1b3058a28f21e2c52f27cd0c762c987bc858b0f14162879f0f360f7c2c68a4913da291490b83f3038e24242fb865d12c6286c4d7818b0b3a246c2b783cf07aa0f4c24980af063a443426b8f6287bf1e6c3cf83c5058a0f3c1ea83d3149227b45138a45242e0fcc2b689090cba1be450d84c5110221bc22d849312350b163ca82c4878b06cc1e28938863b15bc1e783d3063a09021e8c79f0f1627b21e2c78b12850d563cd8a44863b028c35f845c861f071c4ef42c5836628f20e1c123099506ce1e281b30386073418782c512e224dc4748942861f06cc25e83c506aa0c744c942c58386072c18782c512c50c3e0d9857903120c3c1e783d507a61d9441e887b13110b1618783c5145e0514162430f878a25b40e181cb078a25442cf8962858b06cc2bc818903860f3c1ea83d109da24bc443876310fa29244ae84c4838706cc1e2830f13ba0d544e78513079e0f540e1892b031215e409084c710f627b41ea83d30eca167c41e41c383660f1418789dd0392252447489ec83670c3c0d981c313d906ce0e183c506aa0f541e88a2f1406072c4b1891b0b42051428e84ed1116223443387fd134a06cc3e8848f0936033c4db8a1b148a169c66b41c383860f14187835507aa0f4416289cf13ba24ac2cf81c912920ed40a2851d136209ba162c1c312e20ed41ef81c3058a0f141aa8145036a1fdc98d8961039a26ca1efc1c3078a25aa162c3c50b3e168c49b81c712a1070e0c4830f06aa0f541e883df085a167c38e82c5139e276423089d50a3615fc27589e7110e1fa42bd830f1b4a4794449890306f6265c0e189ba858b10b41ef835503960b1428f87810e3a167c1ea83d109d6222c44688670ffa260c4af88eb121210bc4a5849b0a8d0b1638e83d513e6253428d83b5028a0b12217c02712b510b61ef83c5061e28244ee842d03962542216c3c5061e27741aa89f90eca168c1da890d0a5601fc2168a2d12121e24515442d83120f3c1ea83d107a615fc1c5883b12fa219421743df831215f421683df031215f40e58460885b147c2164461878a0c3c1aa89cf13ba146c216c76507aa0f441e9859f0e3a13e21efc765078a0d544fc89510a9624321e2c4610aea15f40c483df078a14b428883cf07aa0f4c485842d024223ac263887b11061fc4715834f1336246a2bac46107be0f142968511079e0f54483890b0af2048426388830fe20c1c176891503aa23d2216c1cb085911861ef883f11cd0f7e21683c50a5a14443bc83df0aea118450389a510ca21f42cb887088c315d41ef842d078a14b42888461134a21944358973079e0f4c056857d08b911861ef842d078a14442308863110207342cb8869127d218e2ba83df078a14444d4457587be1de421683c50a5a14441aa89f313ee118446c89fe88c315d421683c50a220f3c1ea83d3089a016c32e86f912090f7e3bc835507be11844f9888f13f91186247849b141d0f7e1aa83c50a5a1de4431842d0d6e23441ef848f142607348f28931133a165c8d282ec87bf1de421683c50a220d541e783d507a627cc4ff89950aea113402d80af0cba1be41ef846091a30d541e2852d0ef2218c216851111a223664ac81cd125923461aa83c50a5a1de4431842d0a22123c4ac8871839a24c2431c9a3140d1de621683c50a5a0d543bc89f710c6126c5118909144e1e045124863878a14b43bc886314461e245134863878a144429683550ef227dc4d288650fd210b44848a25039a24d44c5820f26f2028c4d0868509451de61e2851110c625644318597130e220c3f8888110ce218c21683c50a220d5448481d505da26643bc89a48b2f15e41e285110b2d218e41f844b085a0f14288830f06aa24b443189a510ca21f4434893f13021e244c24869879e0f544b7486386aa20fc49683c5085a144424d893b039624244a1891f127e168c0c58968907f07342164779934e126c4cc442d861e10b44f3878113d910b6216830f12060c3c1aa89cf091e126c4ea8a6b13c510b641f800d061e0f1429689d906aa273c28883cf0ef2279c216892b120601fc8299409282a090241fc30f06aa273c1e783d1120601fc94d905307fe0212216c30f06aa273c1e783d507a215e409084c71102220c43387f1085a0bb431c899723ca278a3bcc30f06aa273c1e783d50aee1bec262888110ce269448143c5878a0c3c26889d50ef20c3c1aa852b139d152e24785a30a951de61878355139e234424789028af71e244f1454b8afa15ea2a3c52b13490f164da85a506aa0f541e981cd078a16f4163856b0b0a072c2a381890a9623ac48d890b122a168c3b294d5060d152e247894b13fe280c46c85a3076a0e2c4be45478a8e24b21e2c9b507aa0f4c1e281cb11ce23ac48d81890afa168c1da8765107a152c3f381430b9223fc14288fc878b26d42d281cb078915ee1e783d507a60624056883e878b112c4c8857b0ef2250c1e28a488ef3112c2bd83cf07aa0f4c3b28779031202b422e886910e220f43f885a3041e257a3bcc76506aa)) (q (ReplayFast.packedGroup 6 0x21c63cf878b0f3635f2434c6c707fa069217cc2f914ed219e3178623087d0a6e152829b17d921963c58dca8d4b04846d546358c7a18d2217c42f0d4921261ce854f096a1dd42b69322908b01249de484388e213c23c1c1930f051cd639a8a59023e2aaa411c33b1565203e9b1850e8f771ffc085477986760ccc19c8ce08e174f8c67a86fb19dd1b461998c008d170ad419446798d1619e42ed411d8e561ca408e40538be6014a095c12b1f5a12d428746a1a6d21164368929a8c8712642498d888a1312d428445fb808609022d7c4b50ded0df605b837c8adb1a2438a45578576006a2a5c2df042e1ba4391451d8f161e5457843c78f161e545e9428b85be165c354828a86df002c0e6835b988a0d363c58c4a860b0064006813684571aac37241ef845a17ea09fc79b0f16374a052d0ed24de03bc8a1400b846a152c2c285af069a002c0e7854b0b4e08d42c285af0b7a479454080a50a3a317407486af09061b9421883f0814b152c2d782350b4e16142de8a8123ca002c064813f0aae0c140f7932306b60d7c05280e90d5e190c11540a5860a0cec2b680a506de1e345b641ef846a152c2d78a8123ca002c06485a70b0a16f409f85570cba07bc11f833b0ef20f1c07486af09060fc462e41ef867607bc3bc85370c8602941e38d051b460bdc5ae464381d21abc9ac8482878f07bc2b680a5078e0dbc4228b2b102a4bd22abc54b0b5e08d42d385850b7a0e644498775264614dc38587050ce2130e36383a78c7a1b92182c78d1b610a4e879877d21ed08ae8d18292842743d487284c3213904fe2d385850b7a14448f287791aba31ec5a58563070e1fb43f587d9102e21fc3218d5100723594090813f19e2023419c81c3213a397c2298357049504fe1cc877526461c2c382865d0ce21b1c1258e79044e03a465c40a599262c846338c5b0afa155a005cc17046a16bc2a591e51502002c14f88668017305c2a585af046a47941f992170cf619bc2d385850b7a219419d81c90cba0e7c0c786b70ece2a04411823f0eaa134c26b86ab089209040518d8b018e5024015860b074e219c1bf83051086211442492f3102a1f6405292f51356077c115886910e208f43b08e0b019e034c09f84830aea002c31283f1101e230c3dd82130d4249448168201249d21c65dc8643176121a66d886431b31208e1f9921706760e9c37c865d10ce0c14422878d1b62370c4118d0c90cf1e3465148658e1a0cdc29b4823815e048c90a43378e0a17a436387b31cf20fdc9fe806508fe0904224812685ef0cdc17b8e5f0fd20d4441148478f8e0a4a2d7c5af108e1e346e948478f3a16be6b887891ae5152e2d7854b14d608d22d7c1d910ce35bc2a581d71b5a2a0405a8d0b046a16bc6e883a910d228d416980e90d5e328409e829f015e0cd41828849108e1f643f186431b2639e4242844707e617846df852710c921a611a8dd1075236b454080b51a1633444348ca1015e0cd41828845102a3ad497a48699bc208d2433c79f0af71e2c6b9437d817600a20f7c38106fa2cca0f6c1ed03de15ea432c1230301218e37f81230c891e8634486770bb51e461fb85da8a9731342a587a10f22374a3fecd730e3e346228ec51d0ff920fe6e9871f1a791eb63d68ca2907b301c38f8c4a8ffb316c14d8c7a833f0e140cf4021892600823d7c5d1260d15b61d4856c8af715d42bd47ad8e3e31c23d4d03916d910b62168bc68ef31de405780ad16411de664980ab16b908d611a8c488dbb1abc37185cb907e1b922cbc76926bd0e9e1d483a7178d06ce0d987ae801706cc005457b8366172a2bac1b30f5911860d987a8846b1e5c23085970aea08d42bd86dd0ef21f3635784d126b224923dec68529651de62bd84610dba1de411a47a59176057a3bcc5a70ef11b7611a84610af6072c54086dd10761ef441e87fd0f4a1f9c97987cc907b1e04651483b8d0a1e3e2c194e0846b20f42bd84610dba20ec5408e890fe2236c1dc838b0afe169c35786e50dc619742ff8771107e1a5c11a92e905160fc401c86fb0f1d20fe32e80030bfe0e3c36f822d27860f5c33986271142176c3b482de907720ec41ec7811b6120ee5408e890fce4bcc0e587bd0f9a1ff63c08cd48f9b225462547bd8f022f1a3c7c7811b851de63578cd70dca24a449246dd8f022db235fc227052e092a329c0ad091e149629288c88c8701fc7ac459788c207342ba457b8f261e046e945758f0235ca2b6c3a519a9152e6b9878f1ae1151e3c58dd48a3b0a7c5ea44618a3a11846e8451d8f2a146e2308dd489f31abc1eb44618f161e046e7442d8e3e2e721eac6e912790f4e2c985f687a3383c9ba43cf8c9e1a0c74987050d8e175431e86dc86ab08b43e641b3885a1e2c1e7851b09f20f441aa8909143606cc91c92bd0b16147451383d513821c1436343cf86aa10b41e8851b12121e2c50d86e3036706cc2168573079e0f4c32e868308c1147628e842c8a430e4c3aa451d8a421e2c51344f989f20d56216878b06a913e61e8851b0cf639cc27c451b8a361e54216451b885a1e2c52445138c7e1b9a27cc67b247113ae2c585e109750f461e8842c88c326bc058856312ce1fb21eac1b307aa267a217c65326450c3e15783311cbd0b161fa84451c9506ce23081b3147a11840d98939058a0c3c4aa42c58366118421781b308c2) (q (ReplayFast.packedGroup 6 0x7be47d80c1117507964818008817721cc00481e501ce03a407189390b6224ec0e886df077208b43b3859307e6006c0f781d101760df43ab82bb06850796439800909aa4f0c316890312720ee4116838f0b62074449d80298ece485c2c98028801300240ea81aa83c744b407a9036801303ac00486e30d0606ae3c5879518ad04ae37286e3090617fc1fa83fd0c8d0476294912b18590336394872b1115022648d850a80771e6c5e8402991de1e82009c6510c420b72004c939005211d4439838f0b620334004808b00ca522c041874b001e010c118825f04b60eec0e3836d11ce009400983290e521cac37486b480270e3c0e385ab0b623c2c17880eb0d561a0c37485952701002649c802908ea11ec2d58873071e16c40048013007602241e68ee7118e0d941b3836b0776221c7b383d3087a53cc15c82611d3a501c095401388f6004c21e83b7019a53cc31f87230d8e24bc39482bd06510226004834300760f3c0048873005211d449c803b08f616ac06785b1118e00946d4843d29e618fc39186c7096a15a48b385950a22071c18a83c70b3a19942db889b25e608f49ba8cb6807700a423d80139f3610f2004c029127211d4439838f0b6200241e68ee706d60edc7b381e4801300a423d80cd127216ac43984e10b6202243558013076e00ec37486e700124fec327403b876e1da4394892f27e1002649c82390e461b9c49786470cb217ac4988603280e243400492df12ee01fc01d854d03c5004e04480290b62004c341802908f602242d88013121a1b6c47f401386861aac23d85ab0dce191c9fd85d11262180c7ef930d00264fc2044c02908f624e42d588730b6249040d5811d0ece0224391411d87920e3c49793f10e56047418841e5918e11ec0d58539096a459a0f1d05f03fa40a20d5c47b0b564c3446393f080f31c8c1c7880d079900a6439838f09c216c42d580791dce23a410d834303ca1884a79881f2726191c35b840307ea06ac24082591e36112400b8029005616c41c78ee706860b0c49c83c304720f240f19027092600240f887ff10064e344128497054e093c03e80f307da450224bd24724a649b2244c78b19b907962d88873071e01e4773832b0b56122403d808b07ea12040e881e50792110c16481c51e161444297813d120a197407583cf062a2d6c81381830fc221ac22f8795015a2c3a244c5b110e60e3c03c8ee7127203b400b81d107921f2478584890d561b9c37482530f6112262d88873071e03b400b87c903a23c2c24483f5087912262d88497127614a444985391fed093e81482671fe908c61188a0a82ff02b4872411d84621ad203cc5ab127221cc2d881c701d60f4c355817f0db606ac12c8571034601e41fa863f26c6175408e824f062b124c813424f878e093c18a411d8e52047218ac5ab0629093e1e3838f1d6e093c3d883a1079223c409e852907dd0c561c782b904ba0d0c1b682f10e0e4cac294850f0cca04f45f183ad07dd01e62d586470c06180415c8fdf06861f2448a83ff00f20c549f842598116522c21b8067192106ae49880ed04be191c482855d086e31ca0bfc17f10e6071c07583d3078e167435589390d360e3c37386e904a61da425a81ad0356124c486857507ea1fec21e88e11cb6214c38c86f306f20e843bf8c38835b0edc2cb41ab81d61aac37386e9096a1da40bf825304b221cc0e383d3078e24e434d838f03560fd421e8e5b1bde214c01287190de61bac244837907923b920d5c939011614a496f81ab1fee210c350417f81d61aac34d8873038e0f4c1e3859d0b560e3c07686e700f6022c37483f511aa079425a81ad103a1444297811b060a1d24142850f0e322364249857502fe0ed41d88cc88aeb16742ba48d98ae2199446c814317c515c62b8856f0f1636f2429c5ab06fa39841ff850e82ff1fdc3fd87e311c205fc3bf81431a6115d64299375196912262ce8da90a5219942db889b091223741da877e823b245428740d3823a0ca2068c0d301a215d249fc3f50a1d24f63c08dba8ee74c8c3b9858b273124ee3cd879518a50f5610a83d5010e0de2232c4d5042a1192422c22d071e211249cc003014e200632e880087ab0af410b83d4926f1bfc5e145738ece15ca445c30d111515ce2c590b4844315cc11049358f16310a2f2c4af0bc924c62ff8e80920b48c471494d883cb324448281e4925f06ec007838f118e389403684cd1ca64f248ce464b8ba2192a496d13524b203cc822492ba4e241b40799144923712d439744db895e136c48d8084923f36f409c8d1489b7010c26d491b80ce01ac8b4491582b61f22061c4b5018523561fa88d48f930b240e8815586fa068c0aa87c881871ca4061415da7da005c0ae490d8f16190a422d317108a0972485ceb904c1241e83590ed01f249ba0aecf1502b92416281843892073dbc73448ff8d424b7a47ec22d071e467498b48f59f623ea40bd81791ffd23ae2e68ae491d30b240e848e78376074246cd113215e03bc8db48078326201a468c0172811122665b83d11961086e19392992362086c96d84888ccb167433288529193068c47848c3a31a41ac0b491d89177096c911888f84c2181c12d488d8b2e19e2445ca9b0bb5221e05d800f01d921ce44388710d06485c43948878b6209c2440c2af023e3d0a43dc42b083e414a0dec1bd1921) (ReplayFast.packedGroup 6 0xf5c42282170f4103763908ba4804305240a2871d174900263c58c390012124c01081fc805b124c28e4009801200844384009823a002401081af032207c449d8153015e03743c5879b005903761c985730b16111c95e826d0ea900b62b787fb1b9613640164021892e047401082d3027a505c35780e900121adc1e081af04ca16c40e3830101920d7c1e6832b0f161d2429482b9052214e487d908f0b8a23143e980dd0116386a15cc52905721dfc28e92df0ac6209c895429986660e0c15781231ddd0a460c8858b03ca0a4462e42318b922a3208ec11d0f162e1a0e2c78b14dd04762d881d7023a03aa0a9c78b02a504761188021127206ac17e878b023a124c2ce856f0a5216dc44d92f32435047605785b103a2485c337867b0cba0fcc1c98e970ece0ee4249859d0ade0cf4145836d023a14a42db889d10d621f45ff8c43038a117a08ec32b077216742f0829105321ab439583290fee04f43f1863502390bf6004878b17c10ae63c5879885330ee429082910d5a1cac194828d027a156a148c8930a42085c1a1424f94a602bc58b42458d5a0e9a10cc2190519088600282b8843713e45a941c58a92218a01dc78b007506ce3c587ee828f15bc3e483ad0d3905062e4856318d50086010878b17dd04063cd848881531e543c58cde804302a40104093892602b4016c1210442066c2a285430fda1fac437887f08be198426440218f160084401878b0012008464d822715ba0a5c0d584970a52050432185b30932024c5b2818f038e164c90b83f30a46157432e867b1516341c18a87f50fee0ce41c18449102a1f8c016824b1b5603ec09181848127285c0559379070e17ac3f387ed0fd619743ec881710fe4af491c82450b16235437c8dab0d4a033c2648ed1020215242568487006601f404981b310a9050611382970cca2efc0e38b6526f217ac3f587e90cba21fc44e92bd247216dc2c586f90a8636ac35284c88043051c24b878b0356050400480790e4e054c01082fd0fde071c01d4021844e008401d83bb05320e1c2f591230cba033c29492bd05923b742c587c9027a372c199925e82a71e6c656414783e2050624b878b101e050417e8147038e2e1a0a3c78b0282203c14b8009019202bc24990cc8283125c3c581ab101e0e4c00483370916190c2d985b50282297c0c78593038e485c1f9855d0cde19ec18a8449046e00b43ab821a805b009401684d482830fd42d58917044e0e4c3b384e10312065c0588563070e03243f387ed0fd61edc979887f088629bc0c883bb02a62b8c0908291099a2af412783ab0666497c09e81470282071406780e501c2026c2df876f06f200ac156846106b221641f68e3c899b06442d582c90136069c1bc8ab1055a0ce472f41538a5e054a221c3f5076206dc0da80cf027a120c46a87c70ae10cde24b878b0356203c40f8a5f038e29bc1d892170cf6197424b81c7235a29bc1f98593031e0e4c3b385290b6e0fbc44d889d027a050c979886b10fa2af40db80cf066e090405191ed08be13342218314866f16ac1f986f9242e19ec337865d0b26063c3b380090236135457188a90c8a2b4c25483f5066e15a42b89399085d207e05885630fda1fac3f4886f10fe227429485b70a8a150c22f865d257a48e42c586f915c60484322480f80122f82406c20f0ac632ba401c79b1b7520060a183330e651fee5b881c717a11a762ce869d0922344c6a4811f24b91a762ce83ef0d3a050c67447ef8f362dc23e4c79b1a911ef63cd8d128cc3197433047998f2a32ba3bfc79516e51c1e0c487ef26f1026e04d92e910211b1e2c5857303ca027a330c6f92471148e0e38bbe863b1d9c36384490b16063c0f283fd07fe178418e44d98a46372a16cc3390cc101e6249807882a712bc9f380250b160e4c3b381910776054c0ac857303ca112411b83790e0e3e0c16c84d88eaf06b438a4749923a297c0588a9e8e4f0a5c14e8cac8e0f162c9f741ef873607ba321c6432231181e25788488407181c101462d80c218b216ed24105b91b1e0c78f668d830e1444041c38a4e070a35ac5f303e913361db84cc8d3f1da43cc45fb875e17ea18cc3191efd0d36004834c82cf17c40b346598be22482316c61f25cd13ce28c84f28bbb1d1c2ee45fb82921c9a2f5c38710a1172e1cf869e89ab1c0c38484d488b71d9c0c88f67089216ac0ac82c901ca116a04fc09f046d0ea61d283a91545165609e80248a9b0ed42a64575823e48d22b8c5ab101d157690b866f0cf6164c30e83f30b560cda2a6c3f50b564bcc46e81b7036a033c09e8c5926c61a6c713850e8a97124c4a3450b873217a43ba44f98ac6320218ec5e30639135636385ce88b7164c3b384af0bc607941ef845b063913160588a90896b048467744978f1612063cf8c1e87ab452c65e436ba7ea0c9e02085fa862b16ac2b9908486230c9c9a286ab09050b769e987be857308b41ea42a78e3e294a12cc00310024882127cae31562297c1878abc80130024118c78b1511086e5378ae315621ae455e41fd8f1601e20f8c79b0f162bba0f2c76b149902ee262864080f32bbc2488adc8013002405d87bd10e6002449c838f07721b7c05d822d03ca01e41a1854b10e6002427c80ba80f30ee411686c100f21aa42e541e58b2e1ec41a140bb90e6002436f822d071e16c405d81e503a2)))) (q (q (ReplayFast.packedGroup 6 0x30722dbcc570f2e307a2dac7970f261e046be45b38b661e243c68d7a8b6735fc3ce8ddc8b63169c2b4459d8c3a31322cdc78d1a29166600489408583002416040b5801202d22c7c0091289121638e84848af700246ec456f801231322aec6ed07b5156e222948284f709ec2cb40a18736063c0504221845a0ef42cb86a90441028605086af044308b41de8597261e085c11086e904b9156619c896481d708b41c7931724422232004c00901d506ae7e68c78801306ac00485b114d609c20d5c1ab001114f629e87a88aaf454ca0441ab921206aa0cfd2ed033d093e033815e82030404127454d8dc617fc372454b86ba481a25ac5450969151e38e87211a3d151608f8123169114f638e87211685049609286ff116914be9c082be8a530ef45e441fd86da07f2137c38704dd148e1b986c680530e6c01443d598be0f52217c559085d147624a87b48a3315e474c45158b3e4bc21f7c51107dd141e1c98e96838b064c0e2428b877a0a2a27cc95701190f7e2d583de85ef0e0417b4029831e00a2217c551085d13ce3b488ee849f093c59d44d981622a3a16ed1a105ba4d8a26ac74915b9037638e80dc85cb164c90b866f0a15098e1728262866f0cdc5604101815a0402266c3871dc6483a263c38724bd130e38e8c0e8933104496441e39f6a078c7fb4497853e2f7a10cc6ad043111be38e846e8113022428344938dc24062248c29727bd122e78b8e7686470c8c18f44898bb239aa03cc0791c55121e38e87fc890b1c8455e44818e42352a23ec6ab088a1a7c2f6858888df1eb43908c7488cb01049ee43ab855e0eac3e2846e88c30abc1d585f488871ebc1ed43cf879e0fbe1f7887b03e10fbe20c8425084e415a1f6d06d201a104c82f43cfa42641aa03ac07502bd0f1e53988a522aa05c47ff437f8c52176a066c3290c020332098c00d02610c4e344870906250d3e09085791c6d0d361da871d0415053e08f8181029e054a196c26d29e1053e0a787de85fb0064006895284fb0de413e832885831e3468841e1895614544cf41df83be078441b42b98c4202ea155c92909090a562d1854c85231c1433842838ce24c8a13fc5850a1509be0588ebd0ac500b61d2832d055e163c01642479d9a1f9a08ec05b089a18141c985850ece0ee411686df04b2006c47781cd05aa1ac408e82c100223c6c47e421b8a62248a0fece131c0507c695492cf084241b20e2c22d077a155a0d9d25524b2115486541538436172201dc03b0b91053e29e87b8828f05240a28b9a827f047c0908d0280f301e43f340098012409a080cab7015631ba01dc11f067209fa016c37f074a0a52004c79f001200b443840098076071c0044079910a13ba004c009005a071403c856f027e054c0d985990ac61fa444e85b7092607c203cc009005a01e43cd81c5069a16642b781f1092616dc44d889d0fd221f40d985c905060404449886482031e2c3de4079805a24ea01dc02d028e053c3c58079001224ec1b7921707e6181434981c50b3615bc2db889b25e600ec137861b07420ec406782ab0201053e016893b028e00240e2859b0ade0dbc0a7849303f9053e43882470b6e226c979803b0ece09bc30d93750762033c3e484650201051e004802d127607142cd814f027e0a44248878b17a235f45b88393028d0a462b782910b6e22743f487ef0ac6054a148c56f048f00ec0a283b507dd053e016803b001200b40e2814f10e2002449d8491027e0e740e2878b16e2051e0a282470f92051c2f788931b95091e1db8285079a1ef41958f230437047c13f41c58a3204fa0a7c59b027e00ec2b781450b6e0fbc44e8349076a1fa43f781a903e105060a48145172d024e35785e6805b00b404981c7092d024e016878b090200242cd81ab242e19bc1f9856f06de14640a085e9029e124c2db889b25e6024a0a7c89306de071457185ef050a2af20a0c00906de14642cd856f1512124c2db889d10fa05045ff834f1885050600481ab06de146454484930ade166c2db889b25e6485c33783f30bc2024e28c8b870cca053c30d8bef181e033c7cf402d801200b40d5856f0f16024c2cc85190282086c3f4889d0a9616da0a0c519001206ac2d887490192050444985351c92391458885190b3215bc17e87e70fd61fa443f889d0b6e124c23e8ae282832c4428c85990ade05043f587e910fe22742db8493224e2ac41a7824715c5024e2b7857b19462db405885630a522a043f687e90926024c437889d1b8616dc2c58545218a4af2123c393048d0a3e1db9330848f162c95e87750cf619bc38184c30bc102a61af83cc805b00b41a680a90c3a162c294864f0df21a0c90b82470f162d4c6b684ab024218542798cf709160f3c6ac4247815218742c585290d06485c2b7878b15122c440498934815315bc00485b104e208d428e81c70b32146424985b71136227441887e90f161dfc1488285057100b60168683242e536a016c0090b3615bc2d88271078e1e542a3851901521e541e38547028a146401640a9877208b4357828f0a3a033c24982470b6d00b62b780a9076200b41f743c18292051453243a786722a9a141c189095638ac0cd812105050d3e37f8f52866f2a442b18a548603201c09b42fd8ac620340cd8893193d0ae60d48e8906920d2c24e8d4a85233a2448f4283898e0d3c141411da786) (ReplayFast.packedGroup 6 0xa8446c813d127d07f676f882b0fa5033651a83bb03220b240ac80e50dce07f410f80cc905706bc24947638eca1d8c3ab48098f122a123ffc84f0f4d19d634386748da302d4428424783120cbc15782470b911a863c48baa874b0e943eb465b8932103c83b449987da10ac212840d20c510ae214842709310fb61f6900d08561054960462d86761b42271c62d0ffd1166271928c803b196c350845900390ffe1ff83f90a6d200680190070836402a261c72109851e560a381431771196e350865b083a1014831465ba0ae104494f45758cb61e544048d5f0aea36ec0e58893177a07346d383b50b462d84293812110020a14697465b927a36e22bac8091abe1e542ba813d03962ef40a281431b5e34bc2d283b7127a36e42c2805b257a1814415852d0cb61c5408e86070dd61bbc28788bd065120ae3ca88091abe15d40e58bbd028a36bc49e84c11b7115d65fd8dbb1012357c3ca81cb039a2ef45428b61076a168c3b0811f070a15d43fa87f71b721fa441587e30b0a016c95e8e2b03321be46d380ab0d821c0c64b8d2f0f420ce44b28f931b0a36bc1fd872b0e01206619c8f9289df263427748098f1a36ea402c78d17a11fbe3c68b708e332fec0918b6887573d5c1d54137895e12dc09b46b9850a2fea2a3c5851011121e24385471ae5183e31c8c248a2f0e0441943358a2e0cd22fecc8f004e321a2c7c5fd0b1e2bd40e587ee8b1f2ca43078b190b1e1e2459241b58b460ed473a81b48c1f1ae43ce8b24866b0cd4091860e8d73163c2fecb190f1a2ca22c7c1af0b1e1fbc16386b90bf9163e5278af5164205143f7851f039e163c11f8b291636009c3fb87810fc62c9c895889306722c522c7cb210fde163c58f834d165117f62fe8b130fde2c7c02d844d1212161437c8b290cba2c741a68b21149e22543fa886b10fa518c2988b1b091e22a235cc6b916521c643c08b268e331fbc1638b1f163a16942c28a4f0b7a14c458d807f07ba123c82982f323f91ae648485fd964e1e04594458f83962bd2266c4cd19561e0465644cd8f121e4c65744938f5e071c3fe43d1870e20641254383823e3bdc2664373892a3aaa1b0c5cd11a505ee8ed929102d6463a0a5c14b092605ec0bc8ffc829740448e2817722ad046e3a480ab16c900de0c980370e8d021e0a28149174100de0068037010e0dcc1b080030cba052a04bc1cd0722164c991866f0236090404b838282370e442c9932302361dd437c865d12120cac0e387fd0f4e20343dc88070f52200c44a80af052e228a1c1c3c90722164c991865d12121d9c0e3818f06f20ab43fe87a7101a1ee440387a91006062c1da8765015e0e0c14b88ec84330c9c05a8e5b02ca090409b83910b26207476d856f26461dd433785e10432201a1e2c3c50b461ee21e2c32f0286156c9ba83d10fee1c643f1858f0bfa44ac2bd86b90e3e12bc1e286e08d731c7c44645fd8e860f422c7c5270d71156e0e388711206215439985a311ee0f42266c2af023e3c421abc33b0672163c428428f9f7a4fea124d2d921fe115495d420988f61b920efc7f3021b1e043dc40d186ba391a01fc3b50eca149c0c58387015615e409082ed0fce1fb43f592f303be205c437882d10fe08f43b08ed1099204342a484a9007e03cc07b80030d96117c147855b1a5d00fe0558387099a09241ab85fd007e0344402820903e9246e03f838712e900260048f0e922f002479641bf801206fa02ac00900a923de00488f6909f0024427464d8012193248ac009265124360048d3a920b002451b490380122aea47fc00919b1128600484a091fb00246da48f980122dba477c00915ad1e8e00487a2894b002425248e980122cfa470c00919cd23760048d2c91b3002469148d58012346a462c0091a8522ee0048d44916b002456f48a5801234ca44ec0091acd226e0048dc4911b00246e3488b80123282443c00915f522060048b9e90f700245c9487380122e9a438c00914d121960048d7690c70024634485580122ab2429c0091a1121460048cf290930024687482780123442412c0091531207e0048ca6902b002464a480f801231f2406c00917f1201e0048bea900700245ee47fd80122e0a3fdc00918111fce0048c4e8fdf002459147d380122d323e4c00916bd1f160048b348f8300245b347bd8012296a3dcc00918a11ed60048c3c8f5f002458547a9801230ca3d3c00915051e7e0048c26893f002424f479b80122baa3ccc00919751e560048db28f1700245e5477f8012366a3b7c0091af11d5e0048dda8e6700245764727801232a2370c0091b391b1e0048cc08d5b00246444269870e09a2044c0890d56379209fc13f16ca2d1c3c38b628b6b463c20491888b6716d42d946a581d2073a34fc0951e0d088632e867f000608820a7c339029d1a762938800841716840a2851704161fcc39f87328d2715f405687a68d1317fc3e046658ed21dac2ed46618cc22c040578b068cc302ac0568bda8c8b01ac200447388e613c2092d1a502490fbe1f78b910df62e521f7c6fd126d0f3e00488f883e30f3c1f7864503e21074958464588524492321d02f24b203ec865463581ea44a230dc009183117d60048d5300121e346ce45eb925a03dc07f8ff28bd317a462086fd17ed17a637d86ff17f9179e2c9859d801216722cdc7970b3516de2db87810f1a)) (q (ReplayFast.packedGroup 6 0xd7409f83990036023439a80c9213a1e3426a4061890606ec0268191005a3794298851101d207240e581e9124a018409281b3827e2b1c3c08ac8827f06cc0bd412586be0d741cc801b024a2afc3c68ad2824b04fc52a8ac315820cdc0928aa6827f0cec1d4813f0f1a2b8c84387d6827f1e3452f4061890606ec0268191005a3794298851101d207240e581e906be0d7449281af09c204fc1cc801b00c2123c0a881e598f233b46ad8b470672246a0a8c78d1a0e0f546d58c9b05ee2d92030c0c9011a24440f290912146426c030861707d621743ee81f9168a353c675830f133e12b40a841f986761e346c88b59198e0f541d241e582fa08343c68d88827f00b424181bb1bca14c40e5817b090606ec02683631f7206442d6847f0abe0f7c016892503d2072c0e492e91bca14c409f872b0e52176c2a681e4827f192c09f83950d2e1b8c2d9413f811a0d043bc813f02f507a601685ad0a5a132c8b441db97f6047c38c416782fa22da026c4cb009a0dd401689250b5a06440e587cf03923ee423f8de50abe0f7c0b38623085e16cc37182c70a6219740bd81a703671e5c3c68dcd15e236f43298b72834f069c5a88ac71ac2194c6b541a78f0242a46b68e5716a505ee0bd8d570f0235620bdc7970f1a36820b3c6e506ea3ee40c885ad08fe157c1ef802d1bca14c416992e9039624942d99323026a47b4395808b068a00745f38c21119606ca08aca850f3a1e2456440e18d8a1b548cb404da27601340c88379005a16b40e580e10b76120c23f81bb0abe0f7c3798115061a059a08ac19106f200b40708483037616ec2d6847f0abe0f7c379852d0a6207240e5804d022a069c0b3c72f0c461b942d94115805a249408a817b02ce166c675417b95621e045574167811a088c34c813f2526166c3854115811a0ce408a816700fe04fc045904482cf1a64046891122c245fa09fc48f027e45e42029176822b1a64046873515c245fa070c48303763792029d27f250a102c822404d83220de408a82b70f62069c01681cb0b0a24942d684e1009a08e48f2848308fe4ba407080e503761cec2af81f91bca00ac1ef85471d2609fc2988ca503d2098c16a860b00a6208c46581e502f6059c0ed41e5891e126c2ba41dba30605ac8e641678812106c2da816b23a9014e0f280532516482c942917924fa1b0c20d816680a7076c93f92832412014c92441db88120fac42c885f26a222bc0ed94cb2839079694891c725124a049259211080a138c085404d805a072449280c903220de415b85850b5a16f424185470a621cec13182d70116013208ac02d0b0a06441bc85ad022a11fc3ba932309e600520abc775264613cc2b641158b5a00b4066858527321dd2066c52d0e0204548b4409b87363cfa016c02d03220ecc2b98449019a0c7422d839f0ece16340f2830300aa16b42b783f30c3a1d5438187090d56173c07280e9013607042f183790482007c42b402d819a071c02a856f076609340ab83470059055e0ab941707ea03342c98767032206ec27a8c5908921a44193843d0026485a016c7a7019a071c2b7824d282e0fd4201835700aa138418a80e506d61ecc21e87ff043e3c6492a92571e3a190c9228eb70552531c8fb861b101a4bec01687ba86d70c5406683b3064e3b6a18ac0cd049a0fd41d98593073e15c43e38c5882af03342c9839f12460c9c40e8edb02ae3242126c0cd0766164c3d381c70ade0d5c02a85ad032214e438885f507e6485c03f9399247e19ec2e58315049a52840ac836b0682411a1d9c0cd038e09c2181c445019a071c2b789ad04e1033608680cc85671fac41686fd0d8109be74e86e6848f19f443485ec83fb048442940cd819a15bc0ec81ed92121fca066c7a9019a15ba0bec0ad015e163a066c0cd02f9067e1ce8f0a82fb015440640cd8f4e01540fe8385035215f43f587e3105a03340cf830308961e9c064838503521fac3f187ed0fb215f405681ed219a047c3d3838504de0b4c07481d90a0e505c09e832b02fa01fc07986e111b238741d7824684df1e9c0ec83bb07263b9c195826f027a239c0be807b01d909be3d380550f9e033c081807f056600941f041ed8f4e0e140d487eb0fc6047c2d6848f04de07640f6839301fe3b9c195817d030a04f428882b301130fd404442b38d5a0a5c363426f85a6076477d850683db1e9c1c281a90fd61f8c08f81d907760e4c0f680cf01ea1f3c09e817d04ab0cac77341ed8ece112c3d380c9015a01540c883bb0726425c844808d118e12bc2c5852304aa0f7a0cfc7a7019a07f42be80ad023e0e147b782c903b2033c0f6839304ee09bc0cf4277900e09ce14b880284df123c0d487e7103615f405688070f72200c3cf83b3044e09dc1e883f50d3619747dc932283db0e140d487e710361fb42be80ad023e241447f87630eae207c1d98297044e0f442488693119a1c1c13782730cc6186403e844f05660ac42df81ec819b1e9c0fe838503521fac3f1811f00aa16540ac80cd067225943bf80251136023448b86990a4e464c8ba80ff0d9503360ec838f00aa1a0c3278ee70ee603322cac1d90f4e07f41c281a90fd620b43f1857d00aa16b43e98303918a1d5c36083af065e047c48b89650e3e1dfc2ca83028fa70e3c1c281a90fd620b42fc85f70c9e3b9c2a786f910720cac36088a50ca6) (q (ReplayFast.packedGroup 6 0x2eb40ea8b8b0156299a01fc79f007e072c5bd403f8f3e4c5402d86f90fd621fc3f392f305aa2c140b38893007e364409f81210af213242a1937505670a140d8403fa62a059c3f392f30ec21e2409e803f1c1606c201fc79f0b0a016c38288930df2113432e83930ece0b5458282f5063e07fc31893e10ce21e846c68c8b007e2a120b3c16717e507de14e81f682cf0acc3cf8c2d02ce072c16187e725e6009c3c48d9485871e245d942af8f3e0b545828d970a3e0b640a282ae85671e7c16182990582059c3f587e3185a1e246c683390a4e490c0c24299858e1e7a0b3c1670f0230b20b3c2990fd61f8c1598c2b05860b54046879f0582113402d839323ca24242c2867b0cde4e6438a8135057a1bb419c82d70a6e059c06490a70e86427a16bc79f0726113433d86470b0a19bc09a83b70b4a518c2888181027a143c19491fd11790ace3cf82d5160a1fac3f1858105660ce408f946312121e7c8f2805b05aa144426b818502ce032484e909701fe29ea159c79f0fce4bcc0e58da1176a1e7c2c0802705ad0abe0e58bb485330acc0d882af05aa2c141c282c30fd620b43cf8331061e0b6c16082991b1d0b6e15981b10f3e1fac41687e305aa2c142c0811f0d820b6c37c805b05af129c6cb42b385aa2c1415981b085ab0b5415fc2bf18210b560e6879e857f1e3461641a983521ce43a6919a835346643a0919e82f70b5c2d182d50b0205ec0d4889306061e2418682bf062a2c1409c87e725e6518c29685fc862b0b540e6817a857f112c08e91e519862a2c3fa87e9057d0c3663091e517f50c0e0d482d505ae2a4c8f28808835306a43c08ad0835305ec16a82d7060606a43c08c8d0dba33120d4c5810b460ed454587f50fee1fa441a878128c607342968b05046a04e40d48cff06960a1424e81b086071e243c08d9e857f04e415f417b85aa0b5c3c6878902f631dc8f28d5485ab0b5c35682d50b16167216bc2d70f3d0bfe013823485af0b5c3fa8027058e309216bc79f0fd2158c58281cd0f1a304216ac7810efd0b4e67c8e6f1b010b060e68910857f0734582429992f2016a14bc54f15b10a36400828d230610a48c2428d884610748c74261830e427a121ca6114fe29d419a8a78847705140a18c06844f0ddc8ad41fd842e47b416f4009801207f43e2416782ce24ca0d8c1b11a2e2ad446c82271a4e34a411d8b3903962e641218c6d04c234944848d210192158c3f392f3112a08f465980cf0d5e1d4c37285c1051909863c48d28848706c468b88d9044e349c69481cb1732168c11d8b39156a47940ea8d251a42047428e8cb2847706c468b81cd11b1089e3c08d2883631e34694419f856a0edc19141898312263c0cf8189057e089c13082970b2616740d886d1058623541978873101e0d0411d879901d244a211dc8d50ede1c7c1618341065e1d94016800b0e6205241d541b18362075c121823a852f06240ec4261833e06240ec85e7044906c605a81b0848700b4005857b0745089e0c481d7005a02d411380f706ae15ec39883412529089e05a822684771e3445d42278af60d5c398834124c508961e7861a815f05f40578814833f0624432878d0ead062615f819f118a1e2c3cd856f0b32212415781c711f20e1408f81890eae1d8c1d7822511fe089c1ac87b703323a2c05180ab11fa139c40f42278ade1664424879b044a3b0c47f42258eae0ebc3b1832f055e071c47c8385023e15bc113881f071e08ec112824303321f9c41885fb005a146a121c81f014602b4130891511f908ee1c282af0ec61d5c1d78227103e06241ac84610f6e07ac0cc8e8b0146379c47e4227831202ac11382fe833f01542b782bf04760f4c32785f70df215ac121819f110e21ec79586c0848715bc11d83d30bee15ac2fc864f0df2242415f82991102237447088e9114a04e408f87eb10fe4c0c016890c847708ec15f84928477065c0e887fb0ade0a64484823b10c6205409c87e7106200b439385fb111508ee2b78299101a0e1c2b78909032e02bc064818907260f0c157832f023e0e0c0cc87eb0f6e20b416686f924721dd42c5808d1c42425c14b823b06b20ebc3d188e31172171485194c504850a664848393120623bc2ad88550f7a0abc197811f070a15f40ce87eb105a0b3437c864f0eea20942c5829911690afe33682bf00aa1fec7a7880c857f06bc0e888bb0e6602d41e2882683630b04428418b875a062c41b822503610ade1f684990856196c83042a98e3a120213fc46f0f59051e3ca81471a55098e3c4879317a509362e8853e841b199438d41f9867220320f4c48927f5070640681230f6906ce2d782bf02bd06ae2c184450b6102be05788ef01621ef2057c0af01561f2208dc239023613520b3c23902ce22dc0558b54830f061c0bb816d1fb9061e84881711fb505463b385b2809b0134241413f8a4e3642092c78916a501360e0804c80c3433c84b816d2155013601681c9039607a4026835f06ba24940c8848301d206ec6f2853100c204940c3813f0732006c04680c902a243a484e891100fe3f9487282f3081243ba0a8c17d02a1061e0d98186834f05f40d580ab168d061e2d9817b030e069a0d9c35f06ba0e6400d808d019206cc84e81e5896a151459741b382fa0794106412586be0d740928abf14aa2b0c56081b30a4a006c262412586be) (ReplayFast.packedGroup 6 0xbd636d86888333066428542ed8a8e015213ec3bd04f90b9614f82f685bb199437842db8f1a1e5c66f4131803204c216cc4570e250b5e20c803e85ab15dc2bf87c085a74c8c44f84ba859f01b497c42cd845a0e3c1dc837880ff01fc01f417189721ac20a5c14b02e10b2e2f5892d0c6a40ba0d8c0f71fdd05e60bc864282df23d40b7817983623f820b7c16f01fe03e4425416f82de05e4165416fa00e03f47ed414b82de052a08dc11b19350b2e85b8906858716ec239420984120072160c625057f11cc20042b98c42161418485b90a66190436d84bb09d6133ca05401f87e6007c218862527f50ace7ff900701ee3fb2156c78d153d059e19d83a6803f0ab40e481cd0b72059c2988437003e002c0b9878d0f3a315200fd2170d0619bc31e82e50b960d1c111800b02e60adc159926324ae190c2748d8b003e057c8da42b3856e0a7c3c68be082cf0ab490b81cd0b0a0c2401f82b30c92022ca43868302ce0adc03f907520e2414c3be8c3907ba310a0b3c167056e123c5ed829f18250ade53c878d1511059e0b391f9083a104493242b38db60ae2158c06307cd0ab61f99217039a16e43b384d3112614cc38180150c4a014e01f8223068e022c02942a1a20e05b488842938a3e0cec0c1417182961e140b68171200108be461822f02da05dc80b428d8c6609ce313801c84ab014c01f422fa31a456c0b8900683e307c4220803e83f711e423984cf0ab907b6246803e83d70b7435891a082e72de460f834d182905be0b5817302de40220e1c33917f506fe19d8c1a834312cc26f419d807e0a3446f89768333161402a403187ea10e2000c49f037e21d40008030805f065c06480af0566047c40187a9034200bc3f94191856600bc37e87f2831b0acc08f8197015e032405a808d031a429437f87b4831b065c05a808d0566047c06480af03b20ce484c83c90796388c84b8939070a06643f587e30ab200fc41686b70df21a649cc82cd0eda0ab40c4827723fa18fc38d86eb214e1d0c16c81850f7204f407f827d052500be159811f06720e4c09c838503321fac3f18559007e20b435b858b257a1dd433786f90bc20b3c31e8191212e42841398277031a17cc10b8185005e42520c8c60b05660ce41c2811f03321fac41686f9059e12f43f1855909ae06340c290f921ce1cdc0fd418d8a3e1d643a190ff0e560d6a09cc197021600b40e8410b821a07b203ec51f05b100b601686830cba0acc3d482bf1cca1fca016c2b3023e04e40ce87eb0fc601f408581850a3e00b428085f9046904e62b5857f0afa17dc47e410b871e065c12a407d80fe01f40d78191071e08e41db82f505660e1408f80b5032e07e43d4857d02721fac416887f056e08bc15f82cd059e0ac40f5825f018a011c085818d22de03fc8c1410b870a047c79881c305421f6c08542bf8dfa1bfc3f985f90f690ade3918e6704b90ace05a880c855f047c0908c6485331214540427f8cfa0a642f6418b8e62062c243829f04fd0a663328f6a84f7416c95680ff24d509a62e4811f1d4d095e38885390d32023448b80092329083e87180fd252907760ee8af10f1a2b1a0eec7810f2e2b220d8c0ff01f2436a0c5d29501fe413a029c05326ce4104208927c82f703dc07e908a82cf40cc81a8405206104fe21f82b7007d007621e801d007d0336377827a81670f7401f40a38bc6077201fc2bf0f3e072c051803f121203344048ad2807f033409f817b0f3e028c0c5805b089a059c01f82d5160a02cc16986b70afa158c2e4830c8317028c0ea80cd02ce00fc16a8b0503160b4c2be85c91551062e05181d5019a04fc0bdcad302f62b2a066c79f0146016c2268167027e0b540d88703019a07543d0818b0b4a14b41fe870122d21cac9f687130bc9033616a8b05007e04fc3cf80a3089a1974066825702ce083c63089090272320a12bc38701564de435f853b0cbe204a107cc8b0f12323a0d8c79f0146059c01f82d5160a0b047458269041e0b4a066c79f0146059c01f82d5160a033416082690362083e0ea8c851cde3182066c0a302ce04fc16a8b05019a06c408f8d0102f633e20d8c03f0f3e0b545828e8b04d232fc08e8c8283170b545828c2d076a05ec67c8d8301d7047c40c40cd8146059c09f803f05aa2c1448481d5053230b41da80cd023e1e2467e40cd85aa2c141348c611032321a051c167027e00fc3cf82d5160a083c1c28e8f0b9239bc08f83390a8215f46c781991b0e028c1598269191a0e3c1618cc5077208b498b80a704b607ac12b82ad059620a4417818b0fca06c415780eb0b4a4d2c06642c3807e0b54582820f1d1e17242be8d871cde363c19c811f027e1e7c1d88f930f96365a159c03f05aa2c141078e8f15a1083e0b38aa902ce0b54582803f19fe083c0558c611d1233e4051879f09461a143c98cfc82cf059c09f803f05aa2c1416182b315a6364409082ed1d16323c0ea8d8885670ed42d182d5160a0b5c090869d05650b5e3cf803f05aa2c1416d8d810ac632148f282d685b7242416bc7891b190b0e0b3813f05861e0416a8b05007e0b0c1838d908587363c6d0803f05aa2c147158121050a06c41a485a30d39059e4499314827f2edc09f8781176904fe01f82d5160a04fc5c78893175e04841768b8b03aa2eb47458a66827f00fc16a8b05070a172408f857d0332))))) (q (q (q (ReplayFast.packedGroup 6 0x9c63b68270865f08dc408942a8123245c29a850101210c8e038801c86030724177c1c70503186c3c687b8849b0934140415f802e3c6c0af42cb86c60dd42ba429d853a4ab214dc29b24cd0b0622b9386855f0abc953905306ae4a6a157c2af007e0c8c95f42afa0be0c54835428185024aaa011c7670e46008c26640cb88e2210c06542a18f262a1214ed073007e4b4a14dd035064649b2140d2c3064641ba13fc57506ea2a12126c24d061e0cdc82c424da5420d7c832422588f60072107d18f0e9a464a0a7c20f029e0d7c1ad9048841f49fc82283832521053e820830d250103ae8ed835f239d01f60a285a10a3e03ac08f833900fa053c1a887e10e723d1a0fac79d0d4107be37c82ec82e305c4962907306464ab20ebc35b070641ca0dec24d290d069696b835f20fd062e1ad838320dd05ee1af8359256505c60b892a3066e416a0b8c35f0539058e208883e8277130c41e41178242048c57b40ef855e163a06bd2d1258648648ee40c1a7ce0c5c42640918d32002404691948113430406b4067845a0ef497f830080c7000c36786cd1e4d013e2d3858319ae1abca3187cd01ce00dc3c786e5034a19f448082c0809b14c42684043808640fc07b9074808703cc07a92768057045c7304025909e29c414d91e50b6d000604883450c5a0004427829b005600946f78e3b0086002c39884c3227a03dc94a4025805600044278091009a0094031804f0392522c02083f90131018e29881bc809b00ac0008a71109e02440728ee10e96013c12f853107ea10e4009804c8057000414d884f0c5a0d14048841f0056231c021800b0e62130c94a404f8c5a0d1400587310986083a021c5a70a620222012c7cf07aa058a000c0010502225c116840e8003010c31683450122073c9b08025081e2f34073823f0002013c40e839f072e1a642f49292809f18b41a280910436062a012c04326c2073c316834501220e6c02780f7005600046f7881d0a66009403283f9226e002c39883ed2221013e0e7839b045a4d843168345012203bc073881d02f24114060940722f623c40bb81610a624a3a000c62d068a000401540438ade0a040eb402b883e07bc048823f005618b40bc403d8e8e06ac0b88924805700ac0218583007a0a6c20c8a7080872084112403d81221f3420781d50b650006015844b01fa024401e84370866013c86f90d721b21b5c000403d81ee010c770803d226d010e07e803d21b900ae31680910056144401e841f02f2501c0a581bb03ae086c0b0403d81ee03f401e817b1db6010c84c816d215a06ec6f7403d9dc2522c0338407054100ae07b80fd012200f401591371dc24372015c0fd086e10cc027817b21ae436486f8edb00ca1d2c2f8802b008642e484c813b11564c849a883a502461ad2027c433086e03dc770948b226244cc89c804f0c221b5c2f886a3075500f607f904701fe107c0bc940720020244820803d00c6412400e86d70be251bc812861307561964455845326424d4482583a516ea048c0fa902080c703fc20f8063012107be3ff80e903ad018e21890431d06409430f80630db20e8c42d886110ee50141ca8453209653cc1f1904c8123022c3168091127201fc20f81ef068a37d4822904105ae0d6c18790472092410c2dd827b88e624a2048c09103df1ffc112822d112e075a048c091081e0a6c116862d0116030444b81ce818307bc06081788123022c20f827b28de024441d85830c5a0d14a70818b02f2169423183fd04fd09ee41d808b083e160c31682cb0cba19f43408003068a062c0bc85a508c62dd413f85d9058e1c3c06d827b05de17a2165c83b296629c2077c1d7083e44d407790db0116073c0d1917b2462470c0b6928f086e14c494887310e824a520d8c1b1202d08ee03d823b00aa102416587fb065e2032204c409047708ec07980ff083603cc20e423b80fe01ec20f81cb01e603fc11d42fb819208b417d423b8a621cc40b091492226008411d8b80883f0d1431682ca883b01ec7da80ff0e9e1d0c8a3914910ce3bfa20dd143007e44fa20cc68529c1105682e830f20d1104e95792c7064641d213dc27b053a03fc19192c4853b419c187907285230a4417640458082011406840998b4e1c5c04c93a685370a6c14e44118e421c746a4440f881e0a8c1528bd6881f125c60d42b18c3e0ac2206c29709ed102e37580550e29102602a8342880f068c6db44058f121e746b1440392320fb494384e9252d0fb6272845887d7298c54b834d153d0f9e22b91530f490f96a608b75264d0f8676c934887bb07342c743d58a620fd4a6b43d39c76120c219828687a3022c1ba8fe4813f4e0404f84f2879f14c426043c58c56458a1bfc6eb06fd0eee37c84dd0bd10ece3078c4687630bdc54243af8f42097a1d6c2f717090a7660d8a79053a2f92040c40301010eae201863a8753100c25043a7880612921d2c40307c90e8e20193b0872b100c24f403f884200fa1c1c423007d0dde20f803e86eb123c01f436b8a5600fa1b1c49b007d0d7e20e803e86b7106c01f4359884e00fa1abc415007d0d2e209803e866f104401f4335881e00fa198c40d007d0c8e205803e863b102401f4315880e00fa187c405007d0c36214803e8607109401f42f78c7200fa08dc749023500062078000833f0cf40cf42478b56091a084c41b0211) (ReplayFast.packedGroup 6 0x22131c40d001109161f28008809f013c0044243879e002211fc3d30011026604c800884670f54004422187c2002201ec03d00110136026800884370eec00442198586002210bc78f0011085615c8008803f007c0044205a98200220fed1eb001107e6a6b800883db0a5c00441e7a74e00220d5c1ab0011077e4c8800883a3086c004411d823a00220e6c9250011072e85f8008807300e400441c983ce00220e3c2c70011071611f80088313235c004405b80b600220adc4fb0011055e143800882ab538c004414189a2002209fc44d001104de8f28008825b169400441298a5a002208cc533001104462988008821f169c00440c18b02002205ec5a9001102ee0e58008816f16f4004409b8b760022041c587001101de2c2800880e7160c00440678b720022029c8f30a5d012e025805320ea0d6c841405387060d7c96c404ba576417418692ae804300242c1868729c1006600481cd067a1cd2006c7670d324cbc70440018012161c0c7822d073604ac000800d003220740109237016e0df402583bd0b2e085c15d81c5041a0de42b08119044637d47a4805307e20cdc7a240538b660884289404b851a5132014d46300110086004812b03920e6c116948504b6012c0ad401980120064182812b000208543bc833f00ee00340e480bd0a66014a00cc009000201a447d80730256085419f839b039248dc0148077031e014c00e801f00410036004800102560e6c0e48587001a48dc04d91030032019c10a8073067e00a4298805280cf00640aa827328990066a37807702a9003600480010032003403b8073060a04dc29684f6803300641be839b045a056c09684f880330004095839b031e004400c84b7022204a408780670012169431886330a1d019e116944d077a165c033820d02a219fc3914029a90a052a010c00906821de42988533001605840108029029205140a08797174500a680880c12369008634c816115c20f048e440018002006e09585b68003002400081c9003600840048327011637bc041853100d6181c27b4021801204ac1a0877923ca072400581610e6200a439881610042472c9318141054a021a010c161090e058c01082a5236900061aa8001017600240c7801f003902ee0048001003604ac1a08779039202ec05ec00b02c21cc420140bb801247942d2813f1c66181c28240018012161c0009462805312141e091ca8003002409580290a62002c00d8aa10a660d043bc81c90276090c00092628053002400d812b06821de48f280290176053a014c3410ef218940a7401b801206240e283bd031e08b400d839b005202f491b837d00da1dda05ec009031204ac0e2818f045a0ef41cd85970392055c1b48313040a08b4a4280bc82af00241cd8587031e055a014c00903120ef41cd822d0b0e063c014809b025a055a05ec5dd075d00a6004818923ca04ac1a38325017a08b41de839b0b0e00a476d8846805300a4317801c83130ef40c4812b0b65070616581ed14f90626357930e82ef4d24004415b845a4674984412b839a0022086c38d05e103ce47594f0801300243d340d3917a01bc24140b5a2d609ba004c28101a6002405a81d081a715bc35b810d0311011602282cc819b098c5e88781179d030603d80f901fe232485740b58126077a051c177012f025c07980f522e1025e88480ff2209024e0c7921704e207341c885930eea18143b3876d04ee0edc1e6856f016a025c145836d0cde024c051815b2476034a051c093038209c40e680b50ade0e443b68277242e0edc1e68097031e164c3ba86050ece0a2c119836d03f219bc0e380c10bc6028c290824503fa1cac03f83290bca04f428881b50ff9031e0d8900e8183164c1c88775039a15bc05a92170c0a1c5437693990816024c0e082710eda09dc1db83cd012e063c0fc81c70d5e1b9409593fb019a030409e85110ffa0a543ef80c6838307343dc40c7816a07040c0409384e2073405a856f07221db413b9217076e0f3404b818f0b261dd430287671212099410c8093018e14d428093990e2a07c40f186ed23f64fea063c18f0722485c2c987750c0a1d9c3b68277076e0f342b7828b04660db43378909038e1c0c05185210d52031c0fe86e508ae51f419440938032003404942778ade1adc0c442718b2607342ce4257a36e1b4c8dd4239913a47946b487891ad908c61ce91eb26461e84375850883db07b413f419183220a720ecc35906620b5c828419186b20b5c82d418d873200ba09cc71d1511042e06182ad1521030e3d381cd0f4e042c54e81cb14c62a7c1da85a301862a0402d86f90b1e1e245428909079e2a54163857d152e0484059869d1da22a3c44182850fe208c2061c2ad1522030c3d381cb07d5030e1568a9101862a344498a9d02171e0454f40c38f4e0f741c287a700fa072c53140b182d242c2057c4d914a5024656d8a5d01622a7202ac14306d63e2a017c585050500b62989462801315bc0ec81c70f5e1e9c09c81d9021607643d381c70f5e002401780af01920642004c56f005a1db417787af05aa0e2c02a8009011a063474387a70fe2236c34c89170122095c8ba8771018604e432e86e70dc618fc3548276831b09c4016c7a70502071c3d78239005a04e440f402d8502071c3d78909005a063211cc281038e1ebc11c87f3121206320ecc30103b1)) (q (ReplayFast.packedGroup 6 0x49c435e9272830306041a88eca84cf15f413442618cba09ba089c11100fd011e089804702ed090605d816081530d9c0544091812209040be80ab16c50906048817d193108a687c874121f9081e0948272840305140a4828a82cf07d45d4405780ae03ec335414d886210cc8f191df203e1b4c1868033029a46bc0b38207222a03d41009233074d053603d814d0e9a47a2019c03323a5059e4568877061a059c1d342078be6105c1d591d70c1a11ec8f3416781fe46f20a6d01f061a046431b860902ce0b8434c8229009205341038035026e46f436480ff150908a680f830d023242cc07d83470256023439a915e82cf478c1868119239605d48af82e7299a0234859812b01f6059a02ec09b1085016608882231cb6093c08c8229001610cc21b81cf048201648fe8e3a80b31a6435b805d0636016494990e101e2077210ac8990bbe1cb2107d10f00b244ba0c3c5e9042246648ba910b232619348c5405da37e42b48e191c100ba4442058c18704c202c47f341d783ae083c87483571fc9083e1ac83311fc5075e87690eb066e3f9a0bfc375016605fa0dec661101506c6148826e834b4c4476241a182d2463c1c191828273111408782ab039904bea04817681d7021c69e8143178901f68e9845323bd00161c7822d04b6001498b865d0772210444440198a3e0064570919480471eac0114063802a14da01fc03f1c120d6c6fc403f861a0d7c7b44023802a007427f8536802b04a400a82350232022c03e801d025e04ac05d80670182008c0038063034a1b941049419078a005c076803f028a032e14180eb07060c348e64063803a018c8b180cb11d5018e11a806300fe099c0de4063846a0a0c0a28063054229b2065c3f122c60f14222933906c20f5c0ca406380fe051410a906d06c62e12011c0630232022c03e801d025e04ac05d812901821974011855f0aca11e410b865d0dce022c0e080cb00fe03b4495903502be08540d840cb8cba1b9c1d880cb1509008e03e865d0dce018c08c808b003a04bc05d812900ce03042c481c10046134c06c81a1041e01d409c807f02d206f61d880ea8273075c3a6906c80c701f42b380030cba1b9c2c4806312722a1200ac119011601f400e812f00b61c0c384813f0f7e19742678067025203043b386e50006134c23c80150c5e012c13d813901da118c165874120d901f60978119011604a403e828700b60e4c9fd83cd037a18941db813b05710a1e03e812f023204ac094808b01820a1c32394870c4a0ae43a28254850f022c2ff8601050e0ad412a407d825e046409581290116030403e877b0bfe180414381710e720a6a143c08b1252237ca70801703d303b42e1407d825e046404581290c8e47c4a43828d057201f41ec813a80fb04bc08c86490c8e1884371808b23e20a3409580bb00ce030403e813103d252541eb8017013907a60e68898826324242fb80c880fb0464094812f0792019c323808b23e2521c15c827b0c9204ac05d80c1026207a448485f7027209346188bf5160e2df41c2807c82630d0c0458621051a0a1c09882d906520db4970809c850f030447284de825f04bc15f8346825f0a1c08c808b025204bc1f8828d04aa4fec15ac75102e104be08c8287011604a41618255044618b415a812f058e073a097c1190c921f54519812f072e4fec174862125c90b1e1df81bd26b90b0e08c82870c4a191c3bd85b6850f04640458287057f224c2db429b8232022c094801d037a0ae213dc07f027304e45404267828a2982126c17d07a1035e06b829a842b0ecc0a283ac82f701ac0bd41a58dce1b9432e800308f9062e03b830882f71434a0c86e481af035c187835f2065035e818833724c9032e367927080b305141f74007800e093201fca6f0f0229b2003c00702f6062c0d2400782f60164003803f20de0b5c04d9078807f05ec02c8007007e0d7c04d92d080b338341af8f9c800f032c06b83f12056237c003802904f63fe423b901d00b241bc08786250c920ffc35b903b0dc603dc1338471042a1abc2b482db09621cb49e7803481af00a400388430585032e0bd8029000e0d7c1f485110c4a035c08781692322192406586e282f73db40bd8471057e4ae4161c6e30c9105ee82c92ab02f60afc95c847723a2043c00382c305560b1c0b480cb230d0b1e82c92ab013605ea161c007013613c215fd059061a4aaa140c2bf05020d6c19a92a4857f4b2c96c830f25750aee15f82bb25aa0d7c95b42bfa0fa417416b907485770d6401f92ae8573104c20a835f066e4a9214bc29716790abe1a3868b06890ab603b8134853b01dc99142978292050c57c428b97461e045d2428784460d1c0a74283a02e404c1ad901a83af42040eb905a85034b1c96c831d255d09fe03882be84e704b406084da84e33ee4014423184e208c20ecc2af03b20abc1399055061e4182139c2af066e0d7c94e427184e60c0c138427384e60cc416b929e84e709cc954427798fe02ac5a74273862a4b02138c23106960ddc94d405f83be017a0d3c11b0f0e069a0c8c29d032241ec1af92b481f309c413990f501f241ca139c0ff01fa3fa2138d0d324ea03ec81e408f811e1d3c3ac914e846308c4953929d066a4ac2118c231257e0c749674231861e0d6c9644009846200220c6c18d001100be017800884df4c94004402d805a) (q (ReplayFast.packedGroup 6 0x4dc0d8805b072600bc11b93e1035a06f4108813b214d023e53e8a810b8604dc0d88393005e08dc39a81ad0782089a030ce3b011605ac0b1810f03be05cc21a83f9291652f40bb9467038a4d4c2e1823500c2067c398851f014a08a422a80fd24d1018634c8061011e147c07b80a480c31a64030820f01e24f020b9ce3b03f105ae72d808b0466093a0b1c111192104b603b8130823f456c8aa80fd212102be0578a84822b31543b08b84821304a403f836b05ee081c324907680f316840a2851f024215e410583490082497c39f807880a7064c374867f0ce6014a03ec7310aea03ac0b1807d0069037e6fb8dff06b6381a06cc5032955032e08c81ed266501960328322818b1b5c07e8108810f372c6be8e6316e1012e045836b022a01fc043906b002a012a057ccad053e35f2025c11500fe0dac043906b0a6e1924836801d0e8213f40254087822a1d7c2d9807702a20d8c0e081d5088a021c08781410a6e224c26980d908ce0fcc8a9811f0339021e03b8151025a02dc27886490039019e6068793181500e601c875d0ea21d141958067010e0ccc19c80c5015e0e4c8b280ca815f04ac0e38bff01760a141c68ba51a722af45a18d4b1d2e0f342bb8307024232dc1d087e70fd60354979887f240206da043c03900ce1d143c08087015e0ccc19c8c0d019704ac0e380770486242409880cb154a3394596817f19c5032e09f867b00b606c438280cb0c46189404582b881971b9431487bf050102be19583b7050a0f341c9833917f9019e03380af0666302a057c0670f120ccc6074067810e019c3c483390f2602bc19583b71dd1021e062803880cf00e406283390d7100e6043806700720cec19981cd0f123472043c03900ce16cc3a887450656021c19d81cd038635c42cf889305da35a438280cb069a059a065cd710602037c0658b4e810f019c3c481cc80cf00e43a8874506660ce4033812b0d7202ec3c4808702d60a1459b416b8f124d1c5ff8b87112616840a281a9188502be1428d14810f0a14686406780ce35245fd8d3d0d761e042cf8d470176224c04381a91a69019e3c48c0e8083253c28c40398eb61d4401c80410b6e00e4398875b0ea2010419c828517fe1e045fe4041808204fc02d81a128fa1b92020c077067601040338029023202bc37591010dc902be1f982ed011a07948cc404180ee018c01440398eb61d143ae8041015e1d4401c40af826e0cac05d890907260ccc09583cd01920edc120816b15022adc05783c1216505ae08090f721fa43fc85990d5028e3fac21b837480831d443a280410b6e08d41998339025602ec0b5878102e60a145ff41739a720a2c5a181450b4206a20b5cbfd050a0a2c6a5834d1a6d032e09e81a8808316dc3ae8745065602ec0958041076e0f341ae838f0a960c841f391a7019604640c481bd21f9032e39e82c105710106199823501761d743a887450eb60904145814523c2478c8f4811909ae032c8af91d702ea143480f4039807237b411140398676010401c8c128083019c02080630575019e31e81b10445010603b8041097e02dc05e8173182d01064498222807304dc03b876725ba4b8c0338041007206540bd804a808301048f1816b233609240d189268083019c7e088cf0082420c0ba919b286a0922020c24900820e22062c62d039a1e240df8223018a1cac0d885b6818b071c270833306761d743a2875b0b6e30541218ded0362304c0ec80b30c4e189495280c52499076696e8fc11f86026c088828110861b920e6c33b183d037e1df848b01bd06a62778518834b2eec14941a18ca209ea0cac0630461059e0b381f5100905a63c4879d2151047e5fd811f0fde2d3a06dc57504ce2fea065c08b07d201c60318070818b0ac49144095950a2a0414c83c10d86479a008c1cf001b025409580bb0022032434f80c5280e3a7c141838f023a08b4024884511d6032c1eb80db03e2026c36f8ed7034218140ca856106e24d0c26f810d001a06940b481a8834b3a140d381da832b00dc116838f0329068601b8665032b0b7c45040db80220832065c2f50449004605d812b042e0044065806508ca4f24359822e8197004423d8217003a1b6c102864880e310ec0ec4011842e111403980bb0256043c0e68195009e00dc03893dd08ca004414680cb0bfe240423c81fb03d9032e0398217039a04ac05d810f088a0654027803700e211949ee8011051a036c45381f103f615841b887670ed62e3426f810d034a0b1427f803f0196068400641a58ece02ec09583e7046a00340d282191d823a1436981da84331d9c0a280cc83f7086423c827f03f6071402d8442851b0d84312876700b607ec0f84071877201c4129934b045f0ee405d838f017e4df433c8f1f0e8d0816087820d02aa111421884510409083605d812b021e032400b8e9f05060e3c12c811d26fa211436f85ff0ba60bd434783d725d20b7ca3741b3996e333c2f78cd48297055c11f81c51c9e3e1c00785c70266052a0b7cdd70db21b5483640b182de02c41e483cb048201b4460830b050a0c5c0e2820d0d3206ca058c3c7045e03f4058428781da04ac0e289268477031c11d813b2379025e04b82b2850704ac06486dd1d3d095e0608015016d069e12b86d90daa476a048c1a70121028e05181e284f718141bf427384e61b0c369927884e7) (ReplayFast.packedGroup 6 0x600380110dba28d407180e70032073c003822d0dba04dc00780150d5e020c0508001068a09ac093827905d61b8c6f88012803347f40034011800e1abc372800f000e1abc008848308621894323818b01fd0046007800701d200442db809f039d00460038011001e1abc371866f07261db40748283013600640d88135000e1abc007812b002a023401183c304ca1adc012877d042206f485340258b8a1e8c44888be8047005410881bd21450066007809b021e001c35786e30bfe004428391f108fe157c179832b00b61d9c0748283006e04ac06780150a2218f4311939900c60f7c15c8285027a006403f824d03061f7c9798b7d037230e200cc10b0032131c55c871f15c500661538a5e8023001c35786e3001e011c047400f801e043c0ef80070d5e095c0aa80b704e2055c2a88555010647f407486a500221b741dc86e30bbe17fc0e9864708d6393c21a8285011a02c42e1400f821e077c003800f29a21b74023400f800e1abc0748156800f003c00380bd0032077c2db40198072001c05e8257001e0c0400c8111004a010c53886e70dca008c72d88b104ea01240bb802f03620184108916c805f077410a8091005d0126012822a8047009437286ab0045010e00781370b6d00be868874121a9009600c863d086e008e01c800f000e0c042db82b7026e06c41a3817914d6032200cc063011600e400780070032008c00e814f117a13f41a283bf055d006600780190c4a191c0c585b68033018c0458039001e001c12a8345068e0efc0ac82c900de1a2c3948623031a077401280d680273f4c34c400f8176001e003800f00e61062007c00700b200bc08786b700e201b435380a50256096400c80430026014c02e8063046a18fc03a80490136170c076800f08ea230405a82dd050a080409d805723bd012609582830092026203ac043003200bc02c800700e20294095806d00260964029805d002a097c141892702be170c11a809704220a1439882010475017600a811127f6191c0b886031262249c7ef821a80a71c8c23d84710862018c04d921c80870064003806d04b201c401786e70dd21da4021806300ba0072021c02f003a006408886e7000e01b4038810f08e2010c03a809b00a5010e036847b00b20064088823500e2001c05286e70dd209641c7802f0b8603b412981ad02761cc4100814c803300bc0f8810f014a02dc06081ed000e01b41c7812b00e201640178013011218fc2ea843b08f60fd411a80430d320234485836d01521bdc1a1801901b2028c0f180c702da025a021c059005e001c03880a502560e3c036810f016e0304009808908760a1423d83f50e6204ec2e18043050e028c7fd4089851e191c0c88603126209744938fcf0bd101b6052808900e2001c02c802f021e1adc09586e5071e096437181c501a6197437480a7022210c411a847f090602742af800f001a01b46db80c301a2096c1b385c326a603e419480f10402043609d91de81f31cc4a3e831f0bd203e2078c2350dee0ca437c820100ae12141548e650a79030e0888235086209641c786b7016a094418f87b10e620f2447882010276015e80f91d723a6015c85940a78dc6001c1c786e50256043c05b827102ae08142a883f9001e4df40a5825b079202d416882028113001c03886e50c8e19fc3714071805e1aac04480710dc9022601787b280e3043c311862508fe120c04e855f059e01c2003c059000e011e35585d90dca1b8c31e8899048e04e2003c059005e029400384450112091405386a70186011c2e140c380e619f4a70404782820054087844500e604ac33285db03564e0437a8047021a17a410880f9001a025a053c12b021e088499e4007814a04ac02c802f0192001c01485510aaa030405380c302ae1b8c0078f870bfe04cc2e186471c9e02c2061c059005e170c09580c901da4d4c23d817d0876075a053c6e501e21b9a003c0a50256032402c802f000e08240f4400780b2029407f86a7025600bc04780070c7e19942ed85c3002a04ac0648059005e043c05380ed001e11d47c3809b026642ec9c0856901f21bd408685e8800f0324003807f049a4d4a003ca7d000e030a07fc6e5011e1b8a003c0070cd22a1a078c6db03e1029602c85b6811f043c2ef85ff0bb647bc98f4059805e043c09b8a6b03be016404781b1014a29c43af81cf0446007c8179259041218d415b40a580ee04dc0d8810f03be0054535812b027e016c1c983cd0262023433886eb076e06f410890a7043a3f6c84b909d212a426407f82f8811f016408781df002a29ac09b85d90b9a1aac052812b0dca016c1c983cd0c4a1c541b282fd0139016608781df002a29ac09b806100b217642e685d7065e023c052c1cf0dca027e3af801e811f01dc169865d0ece016c1c983c900064e1438a4059826e01dc08781b1068e04fc02d839307921974337805880c304dc03b810f0d4e1aac0cc8347027e016c1c983c90cba01663388003013d00be087808b1c760184219871709061aac017808f026e06c40b2834700b1023e2db802f9c76022c03084330906483435581e70892195c0878717222e10dc00a851102d6058c72d807b0256385c458808f005e029418f8699030d029611a80a5040200e40c187df25e6221407887d1036a06ca078cb7f0242145457f40a5846a080408f402f8256)))) (q (q (ReplayFast.packedGroup 6 0x224c00a805e804f01fc07685630fd61f8c02a828500cd008603f819705ee1e243c9811b004204fc02e8dbc80430dac06480f7002a43e2009c197000a009c0098021017100de057807100ea3202010c077027e00540144013804e02e409f865d00b6008422280770026072c0ad87bf0006030a011c44500ee008a013c027038a013411a807901de02a43c98dcc804f4d4c05681970192029407681c50ac61f9c3f892f311b6009c01b878108da1bec05440378162026417f4027816e3b4a002c049004e00dc05c9353004e065c0d780ad00a2001401d823502220fd404c81f9016e1e2474f90ed0a4e07146e6403b8b4201e40e280a101b23332002c0510afa009c0cb81af0772026c11a81450a3e00ec5fe800511120cf400682fa8137039c1dc822d071e0fd404d8163051207cc18c8378813708b41c78845001a03ac44780a6813302c414a87e700c207140504051804e034c3c987e725e6026411a829500a102660d78145020500de024803680db03e406d403780fe03ec013808b20a64d4c059803500d600da013c027017204fc33b808b00ee00a403f836b007200d406d8893033214dc1fe802f003900d6017816e804f01dc05f802902320444074813f006a1974013809d013633546d8806d0131026e090878900de026c0689465019d02766e187890139009e03c80270ff21f6404f80bd01de36ac05480ad01a903be03c8789006d027e6678789013d009e0138fa5199d03a611c8079001502fe0cb81af116502e60cb897a809301240ea934700a101263c0878903aa0122042c1190281019603b84450b22008e061802280b300bc01fc44500e619740888177007e000c032403f81e200340f38553007e0162032c177088a01cc088921d09e202e4032801d017e021206fc7670d1a02e62228073022205dc05c8557003a13c403f80de817305dc222807301d2063c05c8065243903961fa8263046606eca33405d81da0e1c03a80ee807b01740e580e5025d008e0108767035603d433a83f707b600f47c340018002008a030c72500c10056000801500c100660008018815f0004057410380020452080c06100020422033c00100cd036e00080da810f0004043404b8002012a07fc00102cd03f6000827700c1017e000810f00bd002608780088127024c03040cd8002033207dc001038103e600081c281ef0004a2440f5800207aa04bc09700c103ce1b1806080ff01fc03040f180020542077c37300c103b600084cc81d7043c98f40e9821e1e0a073c93900c1038e172806081b3147403040d79a9a018206ac10500c1034e744806081a33a2c03040cf912a0182063c0012449031608788ce8187043c9c040ab8156018205ec0d500c102b60568060816f125403040b5800235f2058c0011bb902a60008dca814f000434740a580021a52051c0011ad102860008dc8813f0004665409d8002370204dc00119a502660008dd2812b00045fd4091800231fa047c001195902260008b4e810300045b8407d80022bf203ac2a300c101c6152806080df00042ba406d83ee0182035c10f04ad01860008a850f122a2202ec55302ed016600e81f100b23e647cb84f080b301642788dff07063d7202cce0107063d7a01ec03d0395015e00083ac803f063c00f4031822200c2029c11127cd01460008c54809f00045c240498002314a023c0011619010e0008c1a806f000461f403583aa0472019c001294d00be0008648804b0ce440c851f028a0d240c0402381de1cd415181da802b008c3c48015004a032408d8dab023201fc0174025802a008c3c480390a22101405d8c9b16ca2efc1c380790d96044c6d8401580461a5432e80c902fa125400a84bd002e163c15190cc802b008c3c480150232310a00ac17d00461e24064807f002a00bc64f4023807209b434a865d019214442ba817d0046070403f8025005e32745b483870ac6036c3f681990fb2205c3288655020e040c35f829f019e332c5668d68805f51240e0826d02523f943228194804b02cc87240238aea1a5432e80c9022204640118b6916d62dc43c6834d169e02ec57e4023823204440be80390046370464e85630fce4bcc6e5878d004e35a405d8bc0804715f408c81110a2204840cd87e70fd64bcc3f1887f030a005c07a80190956002c6e980bb047a2f1200cc86d099207bc5fd401783361fac43f87ed10de15f422f85490a22048426486f905da0234109401582fa112c06484950d6e199c15190f128920bdc868400f8e62003c00b812b052e2a0411a8015028634fc3c485a3076a03ac09b8909025a0404638814721ee43544898562802b00545e34017801e05240a28ba5002b1e24008c00101d5003e0b08731237a00440078015203e004c22591df222a005c1af91d2802f01441d488790f8600cc04040158e6205848de8011001e043c00a933d039618ac03584010866055200ac73102c246f4008800f002700340bb400f82c21cc48de8a7d0786477c00791e30dae2a14372812b0d5e474c06290b3001a005c88a8311121e46ca008d1df01fa03dc008400f8e6205848ef8001001e2a1404a86cd29e600d2007c0010c920584007849500fa0cb407994f3023a08fa007c73102c2003c09d901f01ea03ec008d115001a42ca007c7310219001e72d824e8003001c02780070d5e004400085292669) (q (ReplayFast.packedGroup 5 0x1cc41db801d00074e6400c40018026006c0038005003e0024009801b001e0edc0ff923f0d324e643b38093027e0e4c046865d0c0a176c15e8329220601a4063821f0006011413e804f04e60004070401f838a022a00dc08b08ba006c04581c90026022c0158052803700241db801b0d3200761c6833d0799006e121808a80331a6491f83930559003e007800501ba10b200bc07d0f122bfa009c0bb0011002e079906c8013001407f83010016002409280888017001407f800906021e343ce80808013007400c8013001616dc00487890f3a007c00b80851ada078402081ef19ed005e00487890f3a320405580190b6e01dc0cb801b019202dc33381c50052005c6b6401f80121e7400e80190026002c2db839d03fa1be402081c504710076009800b0b6e00241bd838507020e1c3c4829d03fa33dc64086f90e1a1a3411c801b069e018200cc00901e60bdc03f8019005e41b200cc00500120bdc07985b7032e0064017879d03aa155c87780ab007a2e2200cc19711a2065c01782f701e60082009c009032e006400980f305ee0074468801f004305a4877401d8012004c08080f300321e243ce8d63003a35b200fc013005d00662db8243003200bc00482f701e649c40048789006d00660ea85b680130024021401382220392004c0090f1a1e5c05840098086006403b80210676008c04a801f0af2145c731852703c21bfc134813d0fd6002c03f87e310fe0444009800880470064010878d03aa0bb4137806f0df21c142be80d70f421fac3f1887f0152004e19d85170a4e04842648519027a004c254800b02220fec8b3401980ee00840cb80390046028c07e80910af2149c090819b070e1b2c3f5807f10fe0064255802d0015008e01c8021032e0e043c680a9010e00dc04787d70fda02ac0718353102e0254130824a80270dac0094021838a012a00ac74d20ed00160108789002a00145884021802a00140234015825600542db401d816601fc8294015802a007200fc78d01510076049804a803710140374015810600b41b781450b4204ac0148511038a063c0d7802100360e7c90b81fd00ca007c011878d002a46ac03d87f7003a4c6c1f484ed095602a2011c0a3069a02d2010c083005a0dbc0a2812b035e00842db8083005200b40e2818f073e485c0fe8065003e069a010c7890f3a020c0958029005a0dbc0e2818f035e115c2db8767073e485c0fe8021004603143828605003e00942238790804b536400e40219ada33dc09186ff004900560a281a52355004e03f8184800b001400980150282018c0a0802f007e085a00ac0b900fe0dac0cb802100de01b4013813f00b6) (ReplayFast.packedGroup 3 0x41b2001c00901760024142800500722dfc29380070012002c00a8579003201fc5bb86ff03c218540a98b81095204f4088922b0006465200cc00700023ffc13480950db2401a00ac005001204ac579400b800a00240958116800f002405d8005000e002c04680c1001200a426b805b0199002e0958008800f002409580070016002419e80138176003a005c0090176001c00581c51b6e4f54444819f001d002e0318012800f00140048001000e01fc05d802f009e015c005401380fe0dac0008039208e0b8c017801520f5001e0e88001800a0024000805b00260332000c007011600040198030800f022c0e280090002))) (q (ReplayFast.packedGroup 2 0x408c812900fe03ec01a8011202d001e0398029000e0444009c00300260022003c00500e600a400480bb00d6001c29b80cd01be04fa003c015000e032c0174015800a002405d8b7f001b003400280090176001c0958001012e048400b400d801a0022001c06b0005002e00280090176000403f802f00ae) (q (ReplayFast.packedGroup 1 0xe00480bb000a000c0058111001d00160028009017600a403b80cc8003001400480bb001a2dfc0608029000a002405d800d16fe04ac003800302ba) (ReplayFast.packedGroup 0 0x400280030026044407d805908d1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34446 : (runProg 6 (evenMask 217) (s34446,get4 s34446 0) p34446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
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
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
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
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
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
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h60 h64 h72 h76 h80 h84 h88 h98 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34446 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,Z6753,(R u1 Z3 1)⟩,⟨(R Z931 u84 84),Z4584,(R Z7506 u88 88),(R Z931 u84 84)⟩,⟨Z1815,(R (R Z5352 u20 20) u84 84),Z1815,Z1815⟩,⟨(R u113 Z2550 113),(R Z6000 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3712,Z6871,(R Z164 u20 20)⟩,⟨Z1191,(R (R (R Z4793 u20 20) u72 72) u84 84),(R Z7691 u98 98),Z1191⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5463 u127 127),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2774,Z6162,Z2774,Z2774⟩⟩,⟨⟨(R Z374 u16 16),(R Z4006 u72 72),Z7029,(R Z374 u16 16)⟩,⟨Z1382,(R (R Z5073 u20 20) u84 84),Z1382,Z1382⟩,⟨Z2225,(R Z5616 u127 127),Z2225,Z2225⟩,⟨Z2965,(R Z6420 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4296 u20 20) u84 84),(R Z7248 u98 98),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5202 u20 20) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2356 109),Z5754,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z6580,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3545,Z6795,(R u65 Z29 65)⟩,⟨(R Z986 u84 84),Z4655,(R Z7531 u104 104),(R Z986 u84 84)⟩,⟨Z1833,(R (R Z5373 u20 20) u84 84),Z1833,Z1833⟩,⟨(R u113 Z2602 113),Z6035,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z244,Z3763,Z6911,Z244⟩,⟨Z1216,(R Z4816 u72 72),(R Z7736 u98 98),Z1216⟩,⟨(R Z2052 u39 39),Z5494,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2810 u39 39),Z6212,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4126 u20 20) u84 84),(R Z7087 u104 104),(R u12 Z472 12)⟩,⟨Z1408,Z5096,Z1408,Z1408⟩,⟨(R u60 Z2254 60),Z5663,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3009 60),(R (R Z6456 u88 88) u98 98),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z696,Z4343,Z7307,Z696⟩,⟨Z1553,Z5254,Z1553,Z1553⟩,⟨(R u45 Z2395 45),(R Z5788 u127 127),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3284 64),(R Z6618 u104 104),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R Z6829 u98 98),(R u65 Z62 65)⟩,⟨Z1111,Z4716,Z7559,Z1111⟩,⟨(R (R Z1870 u98 98) u104 104),(R (R Z5401 u20 20) u84 84),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R Z2675 u124 124),(R Z6070 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z293,Z3823,Z6952,Z293⟩,⟨Z1304,(R Z4850 u72 72),(R Z7770 u104 104),Z1304⟩,⟨Z2151,Z5546,Z2151,Z2151⟩,⟨Z2847,(R Z6264 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u12 Z515 12),Z4184,(R Z7137 u104 104),(R u12 Z515 12)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5134,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2300 45),Z5698,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z6496 u98 98),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4467 u127 127),Z7344,(R u80 Z758 80)⟩,⟨(R u93 Z1593 93),Z5294,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2491 49),Z5839,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3357,Z6666,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,Z6849,(R u1 Z103 1)⟩,⟨(R Z1145 u88 88),(R (R (R Z4768 u20 20) u72 72) u84 84),(R Z7640 u88 88),(R Z1145 u88 88)⟩,⟨Z1949,Z5433,Z1949,Z1949⟩,⟨Z2742,Z6106,Z2742,Z2742⟩⟩,⟨⟨(R u103 Z341 103),Z3885,Z6989,(R u103 Z341 103)⟩,⟨Z1348,(R Z4887 u72 72),Z7835,Z1348⟩,⟨Z2189,Z5587,Z2189,Z2189⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6370 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4250 u127 127),Z7202,(R Z561 u76 76)⟩,⟨(R u93 Z1487 93),Z5161,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),Z5723,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3076 60),(R Z6542 u98 98),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4538,Z7381,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1734,(R (R (R Z5326 u20 20) u84 84) u127 127),Z1734,Z1734⟩,⟨(R u113 Z2516 113),Z5954,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3433,Z6720,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3498,Z6757,(R u1 Z14 1)⟩,⟨Z936,Z4599,(R Z7512 u98 98),Z936⟩,⟨Z1821,(R (R Z5358 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u113 Z2557 113),Z6008,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3719,(R Z6889 u88 88),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1195 u88 88),(R (R (R (R Z4798 u20 20) u72 72) u84 84) u127 127),Z7699,(R Z1195 u88 88)⟩,⟨(R u103 Z2029 103),Z5468,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2778,Z6182,Z2778,Z2778⟩⟩,⟨⟨Z406,(R Z4016 u72 72),(R Z7045 u104 104),Z406⟩,⟨Z1388,(R (R Z5081 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2238,Z5633,Z2238,Z2238⟩,⟨Z2989,Z6428,Z2989,Z2989⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4308 u20 20) u84 84),(R Z7257 u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1509 29),Z5211,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2360 109),(R Z5760 u127 127),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 (R u60 Z3269 60) 64),Z6588,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,(R Z6810 u104 104),(R u65 Z34 65)⟩,⟨(R u29 Z1050 29),Z4675,(R Z7539 u104 104),(R u29 Z1050 29)⟩,⟨Z1837,(R (R Z5378 u20 20) u84 84),Z1837,Z1837⟩,⟨(R u113 Z2612 113),Z6048,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z256,Z3793,Z6918,Z256⟩,⟨(R Z1224 u20 20),(R Z4828 u72 72),(R (R Z7742 u98 98) u104 104),(R Z1224 u20 20)⟩,⟨Z2083,(R Z5502 u127 127),Z2083,Z2083⟩,⟨Z2817,Z6220,Z2817,Z2817⟩⟩,⟨⟨Z492,Z4146,(R Z7107 u88 88),Z492⟩,⟨Z1412,(R Z5101 u127 127),Z1412,Z1412⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z5671 u127 127),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3041,(R (R Z6464 u88 88) u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u80 Z711 80),Z4362,(R Z7312 u104 104),(R u80 Z711 80)⟩,⟨(R u29 Z1557 29),Z5264,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2412 109),Z5800,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3319,Z6634,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,Z6833,(R u65 Z67 65)⟩,⟨Z1118,(R Z4731 u127 127),(R Z7578 u98 98),Z1118⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5406 u20 20) u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6075,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z297 u72 72),Z3854,Z6957,(R Z297 u72 72)⟩,⟨Z1327,(R (R Z4858 u72 72) u127 127),Z7776,Z1327⟩,⟨Z2159,(R Z5558 u127 127),Z2159,Z2159⟩,⟨Z2852,Z6276,Z2852,Z2852⟩⟩,⟨⟨(R u12 Z522 12),Z4211,(R Z7150 u104 104),(R u12 Z522 12)⟩,⟨(R u29 Z1468 29),Z5141,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2306 45),(R Z5704 u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3061 60),(R Z6504 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u80 Z807 80),Z4495,Z7350,(R u80 Z807 80)⟩,⟨(R u80 Z1638 80),Z5303,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2498 49),Z5848,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3373,Z6678,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3671,Z6854,(R u65 Z117 65)⟩,⟨Z1155,(R Z4779 u72 72),(R (R Z7645 u88 88) u98 98),Z1155⟩,⟨(R (R Z1973 u98 98) u104 104),Z5438,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2754,(R Z6122 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u103 Z346 103),(R Z3980 u72 72),(R Z7001 u104 104),(R u103 Z346 103)⟩,⟨Z1354,(R (R Z4893 u72 72) u127 127),Z1354,Z1354⟩,⟨Z2209,(R Z5597 u127 127),Z2209,Z2209⟩,⟨(R u49 Z2895 49),Z6382,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4258 u20 20) u84 84),(R Z7207 u104 104),(R u12 Z567 12)⟩,⟨(R u93 Z1491 93),Z5174,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),Z5734,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6548 u98 98),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4548,Z7395,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,(R (R Z5331 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u113 Z2521 113),Z5964,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3452,Z6728,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,Z6768,(R u65 Z21 65)⟩,⟨(R Z960 u20 20),Z4608,Z7516,(R Z960 u20 20)⟩,⟨Z1825,(R (R Z5363 u20 20) u84 84),Z1825,Z1825⟩,⟨(R u49 Z2578 49),Z6016,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3735,Z6901,(R u1 Z195 1)⟩,⟨(R Z1199 u88 88),(R Z4802 u72 72),(R Z7706 u104 104),(R Z1199 u88 88)⟩,⟨Z2044,Z5474,Z2044,Z2044⟩,⟨Z2782,Z6192,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z440 65),(R Z4034 u72 72),Z7057,(R u65 Z440 65)⟩,⟨Z1393,(R (R (R Z5087 u20 20) u84 84) u127 127),Z1393,Z1393⟩,⟨Z2242,(R Z5646 u127 127),Z2242,Z2242⟩,⟨(R Z2994 u124 124),Z6438,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4316,(R Z7267 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1529 93),Z5240,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2364 109),(R Z5773 u127 127),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3274 64),Z6596,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R (R Z6819 u88 88) u98 98),(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),(R Z4692 u127 127),(R Z7543 u104 104),(R u93 Z1077 93)⟩,⟨Z1852,(R (R Z5384 u20 20) u84 84),Z1852,Z1852⟩,⟨(R u113 Z2616 113),(R Z6056 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z267,Z3800,Z6925,Z267⟩,⟨(R u29 Z1260 29),(R (R Z4837 u72 72) u127 127),(R Z7748 u98 98),(R u29 Z1260 29)⟩,⟨(R u109 Z2115 109),(R Z5520 u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2829 103),Z6228,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z506 u76 76),Z4155,(R Z7118 u98 98),(R Z506 u76 76)⟩,⟨(R u60 Z1417 60),Z5117,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2273,(R Z5679 u127 127),Z2273,Z2273⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6474 u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4368 u127 127),Z7323,(R Z745 u16 16)⟩,⟨(R u29 Z1567 29),Z5271,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,(R Z5806 u127 127),Z2435,Z2435⟩,⟨Z3328,Z6646,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,(R Z6839 u98 98),(R u1 Z89 1)⟩,⟨Z1128,(R Z4755 u72 72),Z7619,Z1128⟩,⟨Z1931,(R (R (R Z5411 u20 20) u84 84) u127 127),Z1931,Z1931⟩,⟨(R u113 Z2708 113),Z6084,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z302,Z3868,(R Z6976 u88 88),Z302⟩,⟨Z1335,(R Z4866 u72 72),(R Z7798 u104 104),Z1335⟩,⟨Z2166,Z5572,Z2166,Z2166⟩,⟨Z2856,Z6350,Z2856,Z2856⟩⟩,⟨⟨Z538,Z4231,Z7165,Z538⟩,⟨(R u29 Z1473 29),Z5146,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),Z5711,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z6516,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4516,(R Z7357 u98 98),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5309 u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2508 113),(R Z5856 u127 127),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3385,Z6690,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3679,(R Z6859 u104 104),(R u65 Z127 65)⟩,⟨Z1167,(R (R (R Z4784 u20 20) u72 72) u84 84),(R (R Z7661 u88 88) u104 104),Z1167⟩,⟨(R u103 Z2015 103),Z5448,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2763,Z6136,Z2763,Z2763⟩⟩,⟨⟨Z357,(R (R (R Z3988 u20 20) u72 72) u84 84),(R Z7011 u104 104),Z357⟩,⟨Z1358,(R (R Z4903 u72 72) u127 127),Z1358,Z1358⟩,⟨Z2217,Z5602,Z2217,Z2217⟩,⟨(R u113 Z2933 113),(R Z6402 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4276 u20 20) u84 84),(R (R Z7230 u88 88) u104 104),(R u12 Z574 12)⟩,⟨(R u93 Z1495 93),(R Z5189 u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),Z5739,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3183,(R Z6556 u98 98),Z3183,Z3183⟩⟩,⟨⟨(R Z904 u20 20),Z4553,(R Z7493 u104 104),(R Z904 u20 20)⟩,⟨Z1789,(R (R Z5341 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u49 Z2525 49),(R Z5982 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3458,(R Z6736 u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3533,Z6772,(R u65 Z25 65)⟩,⟨Z981,(R Z4618 u127 127),(R Z7525 u98 98),Z981⟩,⟨Z1829,(R (R Z5368 u20 20) u84 84),Z1829,Z1829⟩,⟨(R u49 Z2588 49),Z6024,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3756,Z6906,(R u65 Z227 65)⟩,⟨Z1205,(R Z4808 u72 72),Z7725,Z1205⟩,⟨Z2048,Z5479,Z2048,Z2048⟩,⟨Z2786,(R Z6202 u104 104),Z2786,Z2786⟩⟩,⟨⟨Z455,(R (R Z4046 u72 72) u127 127),(R Z7083 u88 88),Z455⟩,⟨Z1400,Z5091,Z1400,Z1400⟩,⟨(R u12 Z2249 12),Z5657,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2999,(R Z6449 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z692 u16 16),Z4331,Z7280,(R Z692 u16 16)⟩,⟨(R u93 Z1533 93),Z5248,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),(R Z5778 u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3278 64),(R Z6608 u104 104),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R Z6823 u88 88),(R u1 Z42 1)⟩,⟨Z1095,Z4703,Z7550,Z1095⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R (R Z5389 u20 20) u84 84) u127 127),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u60 Z2645 60),(R Z6064 u98 98),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z282,Z3818,Z6948,Z282⟩,⟨(R u93 Z1287 93),(R Z4842 u72 72),(R Z7754 u98 98),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),Z5536,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2843,(R Z6254 u98 98),Z2843,Z2843⟩⟩,⟨⟨Z510,Z4171,Z7122,Z510⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5128,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z5692 u127 127),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z6484 u88 88),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z750,Z4426,(R Z7336 u88 88),Z750⟩,⟨(R u93 Z1581 93),Z5279,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2468 80),Z5812,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3341,Z6658,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3644,(R Z6843 u98 98),(R u1 Z99 1)⟩,⟨Z1140,(R Z4761 u72 72),(R (R Z7635 u88 88) u104 104),Z1140⟩,⟨Z1943,Z5422,Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z6092,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3878,Z6983,(R Z322 u39 39)⟩,⟨Z1343,(R Z4872 u72 72),(R Z7806 u104 104),Z1343⟩,⟨(R Z2183 u98 98),Z5579,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u64 Z2860 64),(R Z6362 u98 98),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z557,Z4238,(R Z7178 u98 98),Z557⟩,⟨(R u29 Z1483 29),(R Z5156 u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2319 109),(R Z5716 u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z6534 u98 98),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4527,(R Z7370 u104 104),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5317 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2512 113),(R Z5865 u127 127),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3395,Z6713,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z139,Z3696,Z6864,Z139⟩,⟨Z1173,(R (R (R Z4788 u20 20) u72 72) u84 84),(R Z7674 u88 88),Z1173⟩,⟨(R u103 Z2021 103),Z5455,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2770,Z6150,Z2770,Z2770⟩⟩,⟨⟨Z365,(R Z3994 u72 72),Z7016,Z365⟩,⟨Z1369,Z5067,Z1369,Z1369⟩,⟨Z2221,Z5608,Z2221,Z2221⟩,⟨Z2946,(R Z6412 u98 98),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4288 u20 20) u84 84),Z7239,(R u12 Z581 12)⟩,⟨(R u93 Z1499 93),(R (R Z5197 u20 20) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2336 45),(R Z5746 u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3208 u128 128),(R Z6564 u98 98),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z926,Z4567,(R (R Z7502 u88 88) u98 98),Z926⟩,⟨(R u103 Z1798 103),(R (R Z5347 u20 20) u84 84),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2530 49),(R Z5992 u98 98),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3464,Z6743,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,(R Z6754 u98 98),(R u1 Z4 1)⟩,⟨(R Z932 u84 84),(R Z4587 u127 127),(R Z7508 u88 88),(R Z932 u84 84)⟩,⟨Z1818,(R (R Z5353 u20 20) u84 84),Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z6002,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3715,Z6872,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1192,(R (R (R Z4794 u20 20) u72 72) u84 84),(R Z7693 u98 98),Z1192⟩,⟨(R (R u103 Z2026 103) u104 104),Z5464,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2775,Z6170,Z2775,Z2775⟩⟩,⟨⟨(R Z375 u16 16),(R Z4007 u72 72),Z7039,(R Z375 u16 16)⟩,⟨Z1383,(R (R Z5075 u20 20) u84 84),Z1383,Z1383⟩,⟨Z2235,Z5618,Z2235,Z2235⟩,⟨Z2978,Z6422,Z2978,Z2978⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4300 u20 20) u84 84),(R (R Z7249 u98 98) u104 104),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z5203 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),Z5755,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3266 64),Z6582,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3546,(R Z6798 u104 104),(R u65 Z30 65)⟩,⟨Z988,Z4659,Z7532,Z988⟩,⟨Z1834,(R (R Z5375 u20 20) u84 84),Z1834,Z1834⟩,⟨(R u113 Z2603 113),Z6036,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z247,Z3765,Z6913,Z247⟩,⟨Z1217,(R (R Z4825 u72 72) u127 127),(R Z7738 u98 98),Z1217⟩,⟨(R Z2053 u39 39),(R Z5498 u127 127),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2811 u39 39),Z6214,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4128 u20 20) u84 84),Z7088,(R u12 Z475 12)⟩,⟨Z1409,Z5097,Z1409,Z1409⟩,⟨(R u12 Z2255 12),Z5667,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3012,(R Z6458 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u80 Z708 80),Z4350,(R Z7308 u88 88),(R u80 Z708 80)⟩,⟨(R u29 Z1554 29),Z5256,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2398 45),Z5796,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3288 64),(R Z6620 u104 104),(R u64 Z3288 64),(R u64 Z3288 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,Z6830,(R u65 Z63 65)⟩,⟨Z1114,(R Z4718 u127 127),Z7562,Z1114⟩,⟨Z1871,(R (R (R Z5402 u20 20) u84 84) u127 127),Z1871,Z1871⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6072 u104 104),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z294 u72 72),Z3824,Z6953,(R Z294 u72 72)⟩,⟨Z1307,(R Z4852 u72 72),(R Z7771 u104 104),Z1307⟩,⟨Z2156,Z5547,Z2156,Z2156⟩,⟨(R u64 Z2848 64),Z6270,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4187 u127 127),(R Z7145 u104 104),(R u12 Z518 12)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5137 u127 127),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2302 45),Z5700,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6498,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z767,Z4470,(R Z7345 u104 104),Z767⟩,⟨Z1606,Z5296,Z1606,Z1606⟩,⟨(R u49 Z2494 49),(R Z5842 u127 127),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3359,Z6668,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3652,Z6850,(R u1 Z104 1)⟩,⟨(R Z1147 u88 88),(R Z4769 u72 72),(R Z7641 u88 88),(R Z1147 u88 88)⟩,⟨Z1960,Z5434,Z1960,Z1960⟩,⟨Z2744,Z6114,Z2744,Z2744⟩⟩,⟨⟨(R u103 Z342 103),Z3887,Z6990,(R u103 Z342 103)⟩,⟨Z1349,(R (R Z4888 u72 72) u127 127),Z7840,Z1349⟩,⟨Z2197,Z5589,Z2197,Z2197⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z6372 u104 104),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4251 u127 127),(R Z7203 u88 88),(R Z562 u76 76)⟩,⟨(R u93 Z1488 93),Z5163,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),(R Z5724 u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6543 u98 98),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4539,Z7386,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,(R (R Z5328 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u113 Z2517 113),Z5956,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3434,Z6722,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,Z6758,(R u1 Z18 1)⟩,⟨(R Z957 u20 20),Z4604,Z7513,(R Z957 u20 20)⟩,⟨Z1822,(R (R Z5359 u20 20) u84 84),Z1822,Z1822⟩,⟨Z2575,Z6010,Z2575,Z2575⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3721,Z6890,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R Z1196 u88 88),(R Z4799 u72 72),Z7701,(R Z1196 u88 88)⟩,⟨Z2041,Z5469,Z2041,Z2041⟩,⟨Z2779,(R Z6186 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z408 1),(R Z4023 u72 72),Z7050,(R u1 Z408 1)⟩,⟨Z1389,(R (R Z5083 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2239,Z5638,Z2239,Z2239⟩,⟨Z2990,Z6430,Z2990,Z2990⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4310 u20 20) u84 84) u127 127),Z7262,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1510 29),Z5212,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2361 109),Z5769,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 (R u60 Z3270 60) 64),Z6590,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3564,Z6813,Z35⟩,⟨(R u29 Z1051 29),Z4679,(R Z7540 u104 104),(R u29 Z1051 29)⟩,⟨Z1838,(R (R Z5380 u20 20) u84 84),Z1838,Z1838⟩,⟨(R u113 Z2613 113),Z6050,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z261,Z3794,(R Z6920 u88 88),Z261⟩,⟨(R Z1226 u20 20),(R Z4831 u72 72),(R (R Z7743 u98 98) u104 104),(R Z1226 u20 20)⟩,⟨(R u45 Z2084 45),Z5504,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2819 103),Z6222,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z502,Z4147,(R (R Z7110 u88 88) u104 104),Z502⟩,⟨Z1413,Z5109,Z1413,Z1413⟩,⟨(R u60 (R u12 Z2262 12) 60),Z5674,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3045,(R Z6466 u88 88),Z3045,Z3045⟩⟩,⟨⟨(R u80 Z712 80),Z4364,Z7313,(R u80 Z712 80)⟩,⟨(R u29 Z1564 29),(R Z5267 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5801 u127 127),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3320,Z6636,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,Z6834,(R u65 Z69 65)⟩,⟨Z1119,(R Z4732 u127 127),Z7582,Z1119⟩,⟨Z1924,(R (R (R Z5407 u20 20) u84 84) u127 127),Z1924,Z1924⟩,⟨(R (R Z2680 u84 84) u124 124),Z6078,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z298,Z3860,(R Z6971 u88 88),Z298⟩,⟨Z1328,(R Z4859 u72 72),Z7785,Z1328⟩,⟨Z2160,Z5568,Z2160,Z2160⟩,⟨Z2853,Z6278,Z2853,Z2853⟩⟩,⟨⟨Z524,Z4215,Z7152,Z524⟩,⟨(R u29 Z1469 29),Z5142,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2312 45),(R Z5707 u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3062 60),Z6510,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4510 u127 127),Z7351,(R u80 Z813 80)⟩,⟨(R u80 Z1644 80),Z5305,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2505 49),(R Z5849 u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3375,Z6680,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,(R Z6856 u104 104),(R u65 Z118 65)⟩,⟨Z1158,(R Z4780 u72 72),(R (R Z7649 u88 88) u98 98),Z1158⟩,⟨(R Z1974 u104 104),(R Z5442 u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2757,(R Z6130 u98 98),Z2757,Z2757⟩⟩,⟨⟨(R Z347 u72 72),(R Z3983 u72 72),Z7002,(R Z347 u72 72)⟩,⟨Z1355,(R Z4896 u72 72),Z1355,Z1355⟩,⟨Z2210,Z5598,Z2210,Z2210⟩,⟨(R u113 Z2921 113),Z6386,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4262 u20 20) u84 84),Z7213,(R u12 Z568 12)⟩,⟨(R u93 Z1492 93),Z5179,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,Z5736,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6550 u98 98),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z883,(R Z4550 u127 127),(R Z7489 u88 88),Z883⟩,⟨(R Z1786 u39 39),(R (R Z5335 u20 20) u84 84),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2522,Z5966,Z2522,Z2522⟩,⟨Z3454,Z6729,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,(R Z6769 u98 98),(R u65 Z22 65)⟩,⟨Z962,Z4615,(R Z7522 u98 98),Z962⟩,⟨Z1826,(R (R Z5364 u20 20) u84 84),Z1826,Z1826⟩,⟨(R u49 Z2579 49),Z6018,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z218,Z3737,Z6903,Z218⟩,⟨Z1200,(R Z4803 u72 72),(R Z7709 u104 104),Z1200⟩,⟨Z2045,Z5475,Z2045,Z2045⟩,⟨Z2783,(R Z6194 u98 98),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z441 65),(R Z4036 u72 72),(R Z7060 u104 104),(R u65 Z441 65)⟩,⟨Z1394,Z5088,Z1394,Z1394⟩,⟨Z2244,(R Z5649 u127 127),Z2244,Z2244⟩,⟨(R Z2995 u124 124),Z6440,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4318,(R Z7269 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1530 93),Z5242,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2365 109),Z5774,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z6602 u104 104),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,(R Z6820 u88 88),(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),Z4694,(R Z7544 u104 104),(R u93 Z1082 93)⟩,⟨Z1853,(R (R Z5385 u20 20) u84 84),Z1853,Z1853⟩,⟨(R u113 Z2617 113),Z6058,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z269,Z3811,Z6930,Z269⟩,⟨(R u29 Z1261 29),(R Z4838 u72 72),(R Z7749 u98 98),(R u29 Z1261 29)⟩,⟨(R u109 Z2116 109),Z5522,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2832 103),Z6238,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z507 u76 76),Z4156,Z7119,(R Z507 u76 76)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5121,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨Z2279,Z5688,Z2279,Z2279⟩,⟨(R Z3049 u124 124),(R Z6476 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4406,Z7330,(R Z746 u16 16)⟩,⟨(R u29 Z1568 29),Z5273,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u64 Z2443 64),Z5807,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3333,Z6648,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,(R (R Z6840 u98 98) u104 104),(R u1 Z90 1)⟩,⟨Z1131,(R Z4756 u72 72),Z7625,Z1131⟩,⟨Z1936,(R (R Z5413 u20 20) u84 84),Z1936,Z1936⟩,⟨(R u113 Z2713 113),Z6086,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z305,Z3874,(R Z6979 u88 88),Z305⟩,⟨Z1336,(R (R Z4867 u72 72) u127 127),(R Z7800 u104 104),Z1336⟩,⟨Z2174,Z5573,Z2174,Z2174⟩,⟨(R u64 Z2857 64),(R Z6354 u88 88),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z551,Z4234,Z7174,Z551⟩,⟨(R u29 Z1474 29),(R Z5147 u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),Z5712,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3066 60),Z6518,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4518,(R Z7360 u98 98),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5312 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2509 113),(R Z5859 u127 127),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3390,Z6694,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3689,(R Z6860 u104 104),(R u65 Z128 65)⟩,⟨Z1169,(R (R (R Z4785 u20 20) u72 72) u84 84),(R (R Z7663 u88 88) u104 104),Z1169⟩,⟨(R u103 Z2016 103),Z5449,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2764,(R Z6138 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z359,(R Z3990 u72 72),(R Z7012 u104 104),Z359⟩,⟨Z1359,(R (R Z5057 u20 20) u84 84),Z1359,Z1359⟩,⟨Z2218,Z5603,Z2218,Z2218⟩,⟨(R u113 Z2934 113),(R Z6404 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4277 u20 20) u84 84),(R Z7231 u88 88),(R u12 Z575 12)⟩,⟨(R u93 Z1496 93),(R Z5192 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2333 45),(R Z5742 u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3205 u128 128),(R Z6558 u98 98),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z906 u20 20),Z4555,Z7494,(R Z906 u20 20)⟩,⟨(R Z1791 u39 39),(R (R Z5342 u20 20) u84 84),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2526 49),Z5986,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3460,Z6737,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3536,Z6773,(R u65 Z26 65)⟩,⟨(R Z983 u84 84),(R Z4619 u127 127),(R Z7527 u98 98),(R Z983 u84 84)⟩,⟨Z1830,(R (R Z5369 u20 20) u84 84),Z1830,Z1830⟩,⟨(R u49 Z2589 49),Z6030,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3758,Z6908,(R u65 Z232 65)⟩,⟨Z1209,(R Z4809 u72 72),(R (R Z7733 u98 98) u104 104),Z1209⟩,⟨Z2049,(R Z5480 u127 127),Z2049,Z2049⟩,⟨Z2787,(R Z6204 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z459,(R (R Z4047 u72 72) u127 127),Z7084,Z459⟩,⟨Z1402,Z5092,Z1402,Z1402⟩,⟨(R u60 Z2250 60),Z5658,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3000 60),(R Z6450 u88 88),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R Z693 u16 16),Z4334,Z7281,(R Z693 u16 16)⟩,⟨(R u93 Z1534 93),Z5249,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2385 45),Z5781,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z6610 u104 104),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,(R Z6824 u88 88),(R u1 Z43 1)⟩,⟨Z1096,Z4704,Z7553,Z1096⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z5397 u20 20) u84 84),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R Z2651 u20 20),Z6066,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z290,Z3820,(R Z6949 u98 98),Z290⟩,⟨(R u93 Z1292 93),(R Z4844 u72 72),(R Z7757 u98 98),(R u93 Z1292 93)⟩,⟨Z2133,Z5537,Z2133,Z2133⟩,⟨Z2844,(R Z6256 u98 98),Z2844,Z2844⟩⟩,⟨⟨(R Z511 u76 76),Z4175,Z7125,(R Z511 u76 76)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5129,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u45 Z2297 45),Z5693,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3054 60),(R Z6486 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u80 Z755 80),Z4427,(R Z7337 u88 88),(R u80 Z755 80)⟩,⟨(R u93 Z1582 93),Z5280,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2474 80),(R Z5813 u127 127),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3351,Z6660,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3645,(R Z6845 u98 98),(R u1 Z100 1)⟩,⟨(R Z1142 u88 88),(R Z4763 u72 72),(R Z7636 u88 88),(R Z1142 u88 88)⟩,⟨Z1945,Z5425,Z1945,Z1945⟩,⟨Z2731,Z6094,Z2731,Z2731⟩⟩,⟨⟨(R Z323 u39 39),Z3879,(R Z6984 u104 104),(R Z323 u39 39)⟩,⟨Z1344,(R Z4874 u72 72),(R Z7810 u104 104),Z1344⟩,⟨(R Z2184 u98 98),(R Z5580 u127 127),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2867,(R Z6364 u98 98),Z2867,Z2867⟩⟩,⟨⟨Z558,Z4239,(R Z7180 u104 104),Z558⟩,⟨(R u93 Z1484 93),Z5158,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z5718,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z6536 u98 98),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4530,(R Z7371 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5318 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2513 113),(R Z5868 u127 127),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3422,Z6714,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z141,Z3707,Z6866,Z141⟩,⟨Z1186,(R (R (R Z4789 u20 20) u72 72) u84 84),(R Z7680 u88 88),Z1186⟩,⟨(R u103 Z2022 103),Z5458,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2771,Z6152,Z2771,Z2771⟩⟩,⟨⟨Z366,(R Z3996 u72 72),Z7018,Z366⟩,⟨Z1374,Z5068,Z1374,Z1374⟩,⟨Z2222,Z5610,Z2222,Z2222⟩,⟨(R u60 Z2958 60),Z6414,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4292 u20 20) u84 84),(R Z7240 u104 104),(R u12 Z585 12)⟩,⟨Z1500,(R (R Z5198 u20 20) u84 84),Z1500,Z1500⟩,⟨(R u45 Z2337 45),Z5748,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3209,(R Z6570 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z927,Z4571,(R Z7503 u88 88),Z927⟩,⟨Z1799,(R (R Z5348 u20 20) u84 84),Z1799,Z1799⟩,⟨(R u49 Z2531 49),Z5994,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3465,Z6746,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,Z6755,(R u1 Z8 1)⟩,⟨(R Z933 u84 84),(R Z4588 u127 127),(R Z7509 u88 88),(R Z933 u84 84)⟩,⟨Z1819,(R (R Z5354 u20 20) u84 84),Z1819,Z1819⟩,⟨(R u113 Z2553 113),Z6004,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3716,Z6876,(R (R Z189 u72 72) u76 76)⟩,⟨Z1193,(R (R (R Z4795 u20 20) u72 72) u84 84),(R Z7697 u104 104),Z1193⟩,⟨(R (R u103 Z2027 103) u104 104),Z5466,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2776,Z6172,Z2776,Z2776⟩⟩,⟨⟨(R Z377 u16 16),(R Z4011 u72 72),(R Z7041 u88 88),(R Z377 u16 16)⟩,⟨Z1384,(R (R Z5078 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2236,Z5619,Z2236,Z2236⟩,⟨Z2979,Z6424,Z2979,Z2979⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4306 u20 20) u84 84),(R Z7251 u98 98),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z5204 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2358 109),Z5757,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3267 64),Z6584,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,Z6807,(R u65 Z31 65)⟩,⟨Z1042,Z4667,Z7533,Z1042⟩,⟨Z1835,(R (R Z5376 u20 20) u84 84),Z1835,Z1835⟩,⟨(R u113 Z2604 113),Z6038,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z250,Z3767,Z6914,Z250⟩,⟨Z1221,(R Z4826 u72 72),(R Z7739 u98 98),Z1221⟩,⟨(R Z2055 u39 39),Z5499,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2812 u39 39),Z6216,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z478,Z4130,Z7089,Z478⟩,⟨Z1410,Z5098,Z1410,Z1410⟩,⟨(R u12 Z2257 12),Z5668,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3015,(R Z6460 u88 88),Z3015,Z3015⟩⟩,⟨⟨(R u80 Z709 80),Z4354,(R Z7310 u98 98),(R u80 Z709 80)⟩,⟨(R u29 Z1555 29),(R Z5257 u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),Z5797,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3317,(R Z6622 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,(R Z6831 u104 104),(R u65 Z64 65)⟩,⟨Z1116,(R Z4719 u127 127),(R Z7567 u88 88),Z1116⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5403 u20 20) u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2677 u84 84),Z6073,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z295 u72 72),Z3825,Z6955,(R Z295 u72 72)⟩,⟨Z1321,(R Z4854 u72 72),(R Z7773 u104 104),Z1321⟩,⟨Z2157,Z5549,Z2157,Z2157⟩,⟨(R u64 Z2849 64),Z6272,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4190 u20 20) u84 84),(R Z7146 u104 104),(R u12 Z519 12)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5138,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2303 45),(R Z5701 u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6500,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z776,Z4474,Z7346,Z776⟩,⟨(R u64 Z1624 64),Z5299,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2495 49),Z5845,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3361,Z6674,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3653,Z6851,(R u65 Z115 65)⟩,⟨Z1148,(R Z4772 u72 72),(R (R Z7643 u88 88) u98 98),Z1148⟩,⟨(R (R Z1971 u98 98) u104 104),Z5436,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2748,Z6116,Z2748,Z2748⟩⟩,⟨⟨(R u103 Z344 103),Z3890,(R (R Z6993 u98 98) u104 104),(R u103 Z344 103)⟩,⟨Z1352,(R Z4889 u72 72),Z7844,Z1352⟩,⟨Z2198,Z5591,Z2198,Z2198⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6374,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4252 u127 127),(R Z7205 u98 98),(R Z563 u76 76)⟩,⟨(R u93 Z1489 93),(R Z5164 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),Z5732,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6544 u98 98),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4540,Z7390,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,(R (R Z5329 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u113 Z2518 113),Z5958,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3437,(R Z6723 u104 104),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,Z6766,(R u65 Z19 65)⟩,⟨(R Z958 u20 20),Z4606,(R Z7514 u104 104),(R Z958 u20 20)⟩,⟨Z1823,(R (R Z5361 u20 20) u84 84),Z1823,Z1823⟩,⟨(R u49 Z2576 49),Z6012,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3724,(R Z6893 u104 104),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R Z1197 u88 88),(R Z4800 u72 72),Z7703,(R Z1197 u88 88)⟩,⟨Z2042,Z5471,Z2042,Z2042⟩,⟨Z2780,(R Z6188 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u1 Z421 1),(R Z4027 u72 72),Z7054,(R u1 Z421 1)⟩,⟨Z1390,(R (R Z5084 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2240,(R Z5642 u127 127),Z2240,Z2240⟩,⟨Z2991,Z6432,Z2991,Z2991⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z4312 u20 20) u84 84) u127 127),(R Z7265 u104 104),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1527 93),Z5217,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2362 109),Z5770,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 (R u60 Z3271 60) 64),Z6592,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,Z6814,(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),Z4687,(R Z7541 u104 104),(R u93 Z1070 93)⟩,⟨Z1839,(R (R (R Z5381 u20 20) u84 84) u127 127),Z1839,Z1839⟩,⟨(R u113 Z2614 113),Z6052,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z262,Z3795,Z6921,Z262⟩,⟨Z1254,(R Z4833 u72 72),(R (R Z7745 u98 98) u104 104),Z1254⟩,⟨(R u45 Z2090 45),(R Z5505 u127 127),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2820,Z6224,Z2820,Z2820⟩⟩,⟨⟨Z503,Z4151,(R Z7111 u88 88),Z503⟩,⟨Z1414,Z5115,Z1414,Z1414⟩,⟨Z2269,Z5675,Z2269,Z2269⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6470 u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z722,(R Z4366 u127 127),Z7314,Z722⟩,⟨(R u29 Z1565 29),Z5268,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2421 109),Z5802,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3325,Z6638,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3632,Z6835,(R Z87 u98 98)⟩,⟨Z1121,(R (R (R Z4752 u20 20) u72 72) u84 84),(R Z7595 u98 98),Z1121⟩,⟨Z1925,(R (R Z5408 u20 20) u84 84),Z1925,Z1925⟩,⟨Z2681,Z6080,Z2681,Z2681⟩⟩,⟨⟨(R Z299 u72 72),Z3861,(R (R Z6974 u88 88) u104 104),(R Z299 u72 72)⟩,⟨Z1330,(R Z4862 u72 72),Z7789,Z1330⟩,⟨Z2162,Z5570,Z2162,Z2162⟩,⟨(R u64 Z2854 64),Z6286,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z528,Z4219,Z7155,Z528⟩,⟨(R u29 Z1470 29),Z5143,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),Z5708,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6512,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R u80 Z819 80),Z4514,(R (R Z7354 u98 98) u104 104),(R u80 Z819 80)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5306 u127 127),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2506 113),(R Z5852 u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3382,Z6682,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3674,(R Z6857 u104 104),(R u65 Z125 65)⟩,⟨Z1160,(R Z4782 u72 72),(R (R Z7652 u88 88) u104 104),Z1160⟩,⟨(R Z1975 u98 98),Z5444,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2760,(R Z6132 u98 98),Z2760,Z2760⟩⟩,⟨⟨Z354,(R (R (R Z3985 u20 20) u72 72) u84 84),(R Z7009 u104 104),Z354⟩,⟨Z1356,(R (R Z4897 u72 72) u127 127),Z1356,Z1356⟩,⟨Z2211,Z5599,Z2211,Z2211⟩,⟨(R u113 Z2927 113),Z6390,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4266 u20 20) u84 84),(R Z7227 u88 88),(R u12 Z569 12)⟩,⟨(R u93 Z1493 93),(R Z5182 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),(R Z5737 u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3158,(R Z6552 u98 98),Z3158,Z3158⟩⟩,⟨⟨Z900,(R Z4551 u127 127),(R Z7491 u98 98),Z900⟩,⟨(R Z1787 u39 39),(R (R Z5336 u20 20) u84 84),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2523 49),Z5974,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3455,Z6731,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,Z6770,(R u65 Z23 65)⟩,⟨Z979,Z4616,(R (R Z7523 u98 98) u104 104),Z979⟩,⟨Z1827,(R (R Z5366 u20 20) u84 84),Z1827,Z1827⟩,⟨(R u49 Z2586 49),Z6020,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3738,Z6904,(R u65 Z221 65)⟩,⟨Z1203,(R Z4804 u72 72),(R Z7710 u104 104),Z1203⟩,⟨Z2046,Z5476,Z2046,Z2046⟩,⟨Z2784,(R Z6196 u98 98),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z446 65),(R Z4043 u72 72),Z7066,(R u65 Z446 65)⟩,⟨Z1395,Z5089,Z1395,Z1395⟩,⟨(R u60 Z2245 60),(R Z5652 u127 127),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z2996 u124 124),Z6442,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4326,Z7275,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z5245,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2381,Z5775,Z2381,Z2381⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z6604 u104 104),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R (R Z6821 u88 88) u104 104),(R u1 Z40 1)⟩,⟨(R u93 Z1083 93),Z4696,Z7546,(R u93 Z1083 93)⟩,⟨Z1854,(R (R Z5386 u20 20) u84 84),Z1854,Z1854⟩,⟨Z2626,Z6060,Z2626,Z2626⟩⟩,⟨⟨Z270,Z3813,Z6946,Z270⟩,⟨(R u93 Z1281 93),(R Z4839 u72 72),(R Z7751 u98 98),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z5523,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2835 u127 127),Z6242,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z508 u76 76),Z4163,(R Z7120 u104 104),(R Z508 u76 76)⟩,⟨(R u12 Z1425 12),Z5122,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5689,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6478 u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4418 u127 127),(R Z7332 u88 88),(R Z747 u16 16)⟩,⟨(R u29 Z1569 29),Z5275,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u64 Z2452 64),Z5809,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3335,Z6654,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R Z6841 u98 98),(R u1 Z91 1)⟩,⟨Z1138,(R Z4757 u72 72),(R (R Z7633 u88 88) u98 98),Z1138⟩,⟨Z1937,(R (R (R Z5414 u20 20) u84 84) u127 127),Z1937,Z1937⟩,⟨(R u113 Z2714 113),Z6088,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z308,Z3875,(R Z6980 u88 88),Z308⟩,⟨Z1337,(R Z4870 u72 72),(R Z7801 u104 104),Z1337⟩,⟨Z2175,(R Z5576 u127 127),Z2175,Z2175⟩,⟨(R u64 Z2858 64),(R Z6356 u88 88),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z554,Z4235,(R Z7176 u88 88),Z554⟩,⟨(R u29 Z1476 29),Z5148,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2317 109),Z5713,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3067 60),Z6524,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4519,(R Z7362 u104 104),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5313 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2510 113),(R Z5862 u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3392,Z6696,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3690,(R Z6861 u104 104),(R u65 Z129 65)⟩,⟨Z1170,(R (R (R Z4786 u20 20) u72 72) u84 84),(R (R Z7664 u88 88) u104 104),Z1170⟩,⟨(R u103 Z2019 103),(R Z5453 u127 127),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2768,Z6142,Z2768,Z2768⟩⟩,⟨⟨Z360,(R Z3991 u72 72),(R Z7013 u104 104),Z360⟩,⟨Z1360,Z5058,Z1360,Z1360⟩,⟨Z2219,Z5606,Z2219,Z2219⟩,⟨(R u113 Z2939 113),Z6408,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4278 u20 20) u84 84),(R Z7235 u88 88),(R u12 Z579 12)⟩,⟨(R u93 Z1497 93),(R (R Z5193 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),Z5743,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3206 u128 128),(R Z6560 u98 98),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z907 u20 20),Z4556,Z7495,(R Z907 u20 20)⟩,⟨(R u103 Z1796 103),(R (R Z5343 u20 20) u84 84),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2528 49),Z5988,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3462,(R Z6740 u104 104),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3540,Z6774,(R u65 Z27 65)⟩,⟨(R Z984 u84 84),(R Z4620 u127 127),(R Z7528 u98 98),(R Z984 u84 84)⟩,⟨Z1831,(R (R Z5371 u20 20) u84 84),Z1831,Z1831⟩,⟨(R u49 Z2590 49),Z6031,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3759,(R Z6909 u104 104),(R u65 Z233 65)⟩,⟨Z1211,(R Z4811 u72 72),(R Z7734 u98 98),Z1211⟩,⟨Z2050,Z5490,Z2050,Z2050⟩,⟨Z2796,Z6206,Z2796,Z2796⟩⟩,⟨⟨Z466,(R (R Z4048 u72 72) u127 127),(R Z7085 u98 98),Z466⟩,⟨Z1406,Z5093,Z1406,Z1406⟩,⟨(R u12 Z2251 12),Z5659,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u60 Z3005 60),(R Z6451 u88 88),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z694 u16 16),Z4335,Z7285,(R Z694 u16 16)⟩,⟨(R u93 Z1535 93),Z5252,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2386 45),(R Z5782 u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R Z6612 u104 104),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,(R Z6826 u88 88),(R u1 Z44 1)⟩,⟨Z1107,(R Z4707 u127 127),Z7554,Z1107⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z5398 u20 20) u84 84),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2660,Z6067,Z2660,Z2660⟩⟩,⟨⟨Z291,Z3821,Z6950,Z291⟩,⟨(R u93 Z1293 93),(R (R Z4848 u72 72) u127 127),(R Z7761 u98 98),(R u93 Z1293 93)⟩,⟨Z2136,(R Z5541 u127 127),Z2136,Z2136⟩,⟨(R u64 Z2845 64),Z6258,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z512,Z4176,Z7126,Z512⟩,⟨Z1440,Z5132,Z1440,Z1440⟩,⟨(R u45 Z2298 45),Z5694,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3055 60),(R Z6488 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u80 Z756 80),Z4451,(R Z7341 u88 88),(R u80 Z756 80)⟩,⟨(R u93 Z1590 93),Z5281,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z5816 u127 127),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3352,Z6662,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3647,(R Z6846 u98 98),(R u1 Z101 1)⟩,⟨(R Z1143 u88 88),(R Z4766 u72 72),(R Z7638 u88 88),(R Z1143 u88 88)⟩,⟨Z1946,Z5426,Z1946,Z1946⟩,⟨Z2734,Z6096,Z2734,Z2734⟩⟩,⟨⟨(R Z324 u39 39),Z3880,Z6985,(R Z324 u39 39)⟩,⟨Z1345,(R (R Z4875 u72 72) u127 127),Z7821,Z1345⟩,⟨Z2185,(R Z5583 u127 127),Z2185,Z2185⟩,⟨(R (R Z2887 u104 104) u128 128),Z6366,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R Z559 u76 76),Z4240,Z7181,(R Z559 u76 76)⟩,⟨(R u93 Z1485 93),Z5159,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z5719,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R u60 Z3071 60) 64),(R (R Z6538 u98 98) u104 104),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4531,(R Z7372 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,(R (R Z5322 u20 20) u84 84),Z1723,Z1723⟩,⟨(R u113 Z2514 113),(R Z5871 u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3427,Z6715,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3708,Z6867,(R u12 Z146 12)⟩,⟨Z1187,(R (R (R Z4790 u20 20) u72 72) u84 84),(R Z7688 u98 98),Z1187⟩,⟨(R u103 Z2023 103),Z5459,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2772,Z6154,Z2772,Z2772⟩⟩,⟨⟨Z369,(R Z3999 u72 72),Z7020,Z369⟩,⟨Z1380,Z5069,Z1380,Z1380⟩,⟨Z2223,Z5613,Z2223,Z2223⟩,⟨(R u60 Z2959 60),Z6416,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4294 u20 20) u84 84),Z7241,(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5199 u20 20) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),(R Z5749 u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3216 64),(R Z6572 u104 104),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z929,Z4575,(R (R Z7504 u88 88) u104 104),Z929⟩,⟨(R u103 Z1808 103),(R (R Z5350 u20 20) u84 84),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2532 49),Z5996,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3467,Z6748,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3496,(R Z6756 u104 104),(R u1 Z11 1)⟩,⟨Z934,Z4595,(R Z7510 u88 88),Z934⟩,⟨Z1820,(R (R Z5357 u20 20) u84 84),Z1820,Z1820⟩,⟨(R u113 Z2555 113),Z6006,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3718,Z6887,(R (R Z190 u72 72) u84 84)⟩,⟨Z1194,(R (R (R Z4797 u20 20) u72 72) u84 84),Z7698,Z1194⟩,⟨(R (R u103 Z2028 103) u104 104),Z5467,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2777,Z6178,Z2777,Z2777⟩⟩,⟨⟨(R Z379 u16 16),(R Z4015 u72 72),Z7042,(R Z379 u16 16)⟩,⟨Z1385,(R (R Z5079 u20 20) u84 84),Z1385,Z1385⟩,⟨Z2237,(R Z5624 u127 127),Z2237,Z2237⟩,⟨Z2982,Z6426,Z2982,Z2982⟩⟩,⟨⟨Z618,(R (R Z4307 u20 20) u84 84),(R Z7252 u98 98),Z618⟩,⟨(R u29 Z1508 29),(R (R (R Z5207 u20 20) u84 84) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2359 109),Z5759,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3268 64),Z6586,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3550,Z6809,(R u65 Z32 65)⟩,⟨(R u29 Z1044 29),(R Z4671 u127 127),Z7534,(R u29 Z1044 29)⟩,⟨Z1836,(R (R Z5377 u20 20) u84 84),Z1836,Z1836⟩,⟨(R u113 Z2605 113),Z6046,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z255,Z3773,Z6915,Z255⟩,⟨(R Z1223 u20 20),(R Z4827 u72 72),(R (R Z7741 u98 98) u104 104),(R Z1223 u20 20)⟩,⟨Z2056,Z5501,Z2056,Z2056⟩,⟨(R u103 Z2816 103),Z6218,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z491,Z4132,Z7093,Z491⟩,⟨Z1411,Z5100,Z1411,Z1411⟩,⟨(R u60 (R u12 Z2258 12) 60),Z5670,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3018,(R (R Z6462 u88 88) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u80 Z710 80),Z4355,Z7311,(R u80 Z710 80)⟩,⟨(R u29 Z1556 29),Z5263,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5798,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3318,(R Z6624 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,Z6832,(R u65 Z66 65)⟩,⟨Z1117,(R Z4720 u127 127),(R (R Z7570 u88 88) u104 104),Z1117⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5404 u20 20) u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6074,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z296 u72 72),Z3830,Z6956,(R Z296 u72 72)⟩,⟨Z1322,(R Z4857 u72 72),(R Z7774 u104 104),Z1322⟩,⟨Z2158,(R Z5550 u127 127),Z2158,Z2158⟩,⟨Z2850,Z6274,Z2850,Z2850⟩⟩,⟨⟨(R u12 Z520 12),(R (R Z4192 u20 20) u84 84),(R Z7149 u104 104),(R u12 Z520 12)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z5139,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2304 45),Z5703,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u60 Z3060 60),(R Z6502 u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u80 Z806 80),Z4479,Z7347,(R u80 Z806 80)⟩,⟨(R Z1627 u16 16),(R Z5302 u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2497 49),(R Z5846 u127 127),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3366,Z6676,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3656,Z6853,(R u65 Z116 65)⟩,⟨Z1154,(R Z4774 u72 72),(R (R (R Z7644 u88 88) u98 98) u104 104),Z1154⟩,⟨(R (R Z1972 u98 98) u104 104),Z5437,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2750,Z6118,Z2750,Z2750⟩⟩,⟨⟨(R u103 Z345 103),(R Z3979 u72 72),(R Z6994 u98 98),(R u103 Z345 103)⟩,⟨Z1353,(R Z4890 u72 72),Z7846,Z1353⟩,⟨Z2199,Z5593,Z2199,Z2199⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6378,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z564,(R (R Z4254 u20 20) u84 84),Z7206,Z564⟩,⟨(R u93 Z1490 93),Z5173,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),Z5733,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6546 u98 98),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4547,Z7393,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1737,(R (R Z5330 u20 20) u84 84),Z1737,Z1737⟩,⟨(R u113 Z2519 113),Z5962,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3451,Z6724,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R Z6767 u88 88),(R u65 Z20 65)⟩,⟨(R Z959 u20 20),Z4607,Z7515,(R Z959 u20 20)⟩,⟨Z1824,(R (R (R Z5362 u20 20) u84 84) u127 127),Z1824,Z1824⟩,⟨(R u49 Z2577 49),Z6014,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z194,Z3733,Z6894,Z194⟩,⟨(R Z1198 u88 88),(R Z4801 u72 72),(R Z7705 u104 104),(R Z1198 u88 88)⟩,⟨Z2043,(R Z5472 u127 127),Z2043,Z2043⟩,⟨Z2781,Z6190,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z434 65),(R Z4028 u72 72),(R Z7056 u88 88),(R u65 Z434 65)⟩,⟨Z1391,(R (R Z5086 u20 20) u84 84),Z1391,Z1391⟩,⟨Z2241,Z5645,Z2241,Z2241⟩,⟨(R Z2993 u124 124),Z6434,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4314,(R Z7266 u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1528 93),Z5237,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2363 109),Z5772,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3272 64),Z6594,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3569,(R Z6818 u88 88),(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),(R Z4691 u127 127),(R Z7542 u104 104),(R u93 Z1076 93)⟩,⟨Z1840,(R (R Z5383 u20 20) u84 84),Z1840,Z1840⟩,⟨(R u113 Z2615 113),(R Z6054 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z263,Z3799,(R Z6924 u104 104),Z263⟩,⟨(R u29 Z1255 29),(R Z4836 u72 72),(R (R Z7746 u98 98) u104 104),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),(R Z5508 u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2823 103),Z6226,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z504,Z4154,(R Z7115 u88 88),Z504⟩,⟨(R u12 Z1416 12),Z5116,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2270,Z5676,Z2270,Z2270⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6472 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z724,(R Z4367 u127 127),Z7318,Z724⟩,⟨(R u29 Z1566 29),Z5270,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5803,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3327,Z6644,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z6837,Z88⟩,⟨Z1127,(R Z4753 u72 72),(R Z7608 u104 104),Z1127⟩,⟨Z1927,(R (R Z5410 u20 20) u84 84),Z1927,Z1927⟩,⟨(R u49 Z2682 49),Z6082,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,Z3866,(R Z6975 u88 88),Z300⟩,⟨Z1333,(R Z4864 u72 72),(R Z7797 u104 104),Z1333⟩,⟨Z2165,(R Z5571 u127 127),Z2165,Z2165⟩,⟨(R u64 Z2855 64),Z6288,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z531,Z4227,Z7160,Z531⟩,⟨(R u29 Z1472 29),Z5144,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2314 109),Z5710,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z6514,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4515,(R Z7356 u98 98),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5308,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),Z5855,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3384,Z6684,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,(R Z6858 u104 104),(R u65 Z126 65)⟩,⟨Z1165,(R (R Z4783 u72 72) u127 127),(R (R Z7660 u88 88) u104 104),Z1165⟩,⟨(R (R Z1976 u98 98) u104 104),Z5445,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2762,Z6134,Z2762,Z2762⟩⟩,⟨⟨Z356,(R (R (R Z3986 u20 20) u72 72) u84 84),(R Z7010 u104 104),Z356⟩,⟨Z1357,(R (R Z4900 u72 72) u127 127),Z1357,Z1357⟩,⟨Z2212,Z5601,Z2212,Z2212⟩,⟨(R u113 Z2928 113),Z6394,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4270 u20 20) u84 84),(R (R Z7228 u88 88) u98 98),(R u12 Z573 12)⟩,⟨(R u93 Z1494 93),Z5185,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),Z5738,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3169 64),(R Z6554 u98 98),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z901,(R Z4552 u127 127),Z7492,Z901⟩,⟨(R Z1788 u39 39),(R (R (R Z5339 u20 20) u84 84) u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2524 49),Z5978,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,Z6732,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,(R Z6771 u104 104),(R u65 Z24 65)⟩,⟨Z980,(R Z4617 u127 127),(R Z7524 u98 98),Z980⟩,⟨Z1828,(R (R Z5367 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u49 Z2587 49),Z6022,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3741,(R Z6905 u88 88),(R u65 Z226 65)⟩,⟨Z1204,(R Z4806 u72 72),Z7716,Z1204⟩,⟨Z2047,Z5477,Z2047,Z2047⟩,⟨Z2785,Z6198,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4045 u72 72) u127 127),Z7082,(R u65 Z447 65)⟩,⟨Z1396,Z5090,Z1396,Z1396⟩,⟨(R u12 Z2246 12),Z5653,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2998 u124 124),Z6444,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z671,Z4327,Z7279,Z671⟩,⟨(R u93 Z1532 93),Z5247,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2382,Z5777,Z2382,Z2382⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z6606 u104 104),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R Z6822 u88 88),(R u1 Z41 1)⟩,⟨Z1091,Z4701,Z7548,Z1091⟩,⟨Z1864,(R (R Z5388 u20 20) u84 84),Z1864,Z1864⟩,⟨Z2628,(R Z6062 u98 98),Z2628,Z2628⟩⟩,⟨⟨Z281,Z3816,(R Z6947 u88 88),Z281⟩,⟨(R u93 Z1286 93),(R Z4840 u72 72),(R Z7752 u98 98),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),(R Z5531 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2840,(R Z6246 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R Z509 u76 76),Z4167,Z7121,(R Z509 u76 76)⟩,⟨(R u60 Z1426 60),(R Z5126 u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2292 u76 76) u124 124),Z5691,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3051 u127 127),(R Z6482 u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4419 u127 127),(R (R Z7335 u88 88) u104 104),(R Z748 u16 16)⟩,⟨(R u93 Z1580 93),(R Z5276 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2457 u16 16),(R Z5810 u127 127),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3337,Z6656,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R Z6842 u98 98),(R u1 Z92 1)⟩,⟨Z1139,(R Z4758 u72 72),(R Z7634 u88 88),Z1139⟩,⟨Z1940,(R (R (R Z5417 u20 20) u84 84) u127 127),Z1940,Z1940⟩,⟨(R u113 Z2719 113),Z6090,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z321,Z3877,(R Z6982 u98 98),Z321⟩,⟨Z1342,(R Z4871 u72 72),(R Z7803 u104 104),Z1342⟩,⟨Z2178,Z5577,Z2178,Z2178⟩,⟨Z2859,Z6358,Z2859,Z2859⟩⟩,⟨⟨Z556,Z4236,Z7177,Z556⟩,⟨(R u29 Z1477 29),Z5150,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),Z5715,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3068 60),Z6525,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4526,Z7368,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5316 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2511 113),Z5864,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3393,Z6704,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3691,Z6863,(R u65 Z130 65)⟩,⟨Z1172,(R (R (R Z4787 u20 20) u72 72) u84 84),(R (R Z7665 u88 88) u104 104),Z1172⟩,⟨(R u103 Z2020 103),Z5454,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2769,Z6146,Z2769,Z2769⟩⟩,⟨⟨Z363,(R Z3992 u72 72),(R Z7014 u104 104),Z363⟩,⟨Z1368,Z5060,Z1368,Z1368⟩,⟨Z2220,(R Z5607 u127 127),Z2220,Z2220⟩,⟨Z2942,(R Z6410 u98 98),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4280 u20 20) u84 84),(R Z7238 u98 98),(R u12 Z580 12)⟩,⟨(R u93 Z1498 93),(R (R Z5195 u20 20) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),Z5745,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3207 u128 128),(R Z6562 u98 98),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z908,Z4563,(R Z7501 u88 88),Z908⟩,⟨(R u103 Z1797 103),(R (R Z5345 u20 20) u84 84),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2529 49),(R Z5990 u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3463,Z6741,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3542,Z6777,(R u65 Z28 65)⟩,⟨(R Z985 u84 84),Z4651,(R Z7529 u98 98),(R Z985 u84 84)⟩,⟨Z1832,(R (R (R Z5372 u20 20) u84 84) u127 127),Z1832,Z1832⟩,⟨(R u49 Z2591 49),Z6034,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3761,Z6910,(R u65 Z239 65)⟩,⟨Z1215,(R (R Z4812 u72 72) u127 127),(R Z7735 u98 98),Z1215⟩,⟨(R Z2051 u39 39),(R Z5493 u127 127),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2808 u39 39),Z6210,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u12 Z471 12),Z4123,Z7086,(R u12 Z471 12)⟩,⟨Z1407,Z5095,Z1407,Z1407⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z5662 u127 127),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 Z3006 60),(R (R Z6454 u88 88) u98 98),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R Z695 u16 16),Z4336,Z7290,(R Z695 u16 16)⟩,⟨(R u93 Z1536 93),Z5253,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2394 45),Z5784,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z6614 u104 104),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,(R Z6827 u88 88),(R u1 Z45 1)⟩,⟨Z1108,(R Z4708 u127 127),Z7555,Z1108⟩,⟨(R Z1869 u104 104),(R (R Z5399 u20 20) u84 84),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2666,Z6068,Z2666,Z2666⟩⟩,⟨⟨Z292,Z3822,(R Z6951 u104 104),Z292⟩,⟨(R u93 Z1299 93),(R Z4849 u72 72),(R Z7769 u104 104),(R u93 Z1299 93)⟩,⟨Z2150,Z5542,Z2150,Z2150⟩,⟨Z2846,(R Z6262 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u12 Z513 12),Z4183,(R (R Z7129 u98 98) u104 104),(R u12 Z513 12)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5133,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2299 45),(R Z5697 u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3056 60),(R Z6494 u98 98),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u80 Z757 80),Z4454,(R Z7343 u98 98),(R u80 Z757 80)⟩,⟨(R u93 Z1591 93),(R Z5284 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2490 49),Z5838,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3353,Z6664,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3649,(R Z6848 u104 104),(R u1 Z102 1)⟩,⟨(R Z1144 u88 88),(R (R Z4767 u72 72) u127 127),(R Z7639 u88 88),(R Z1144 u88 88)⟩,⟨Z1948,(R Z5430 u127 127),Z1948,Z1948⟩,⟨Z2736,Z6102,Z2736,Z2736⟩⟩,⟨⟨(R Z325 u39 39),Z3881,Z6986,(R Z325 u39 39)⟩,⟨Z1347,(R Z4884 u72 72),Z7825,Z1347⟩,⟨(R Z2187 u98 98),(R Z5586 u127 127),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6368,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z560 u76 76),Z4247,Z7186,(R Z560 u76 76)⟩,⟨(R u93 Z1486 93),Z5160,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z5721,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3072 60),(R (R Z6540 u98 98) u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4535,(R Z7375 u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1733,(R (R Z5323 u20 20) u84 84),Z1733,Z1733⟩,⟨(R u113 Z2515 113),(R Z5907 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3432,(R Z6719 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3710,Z6869,(R u12 Z159 12)⟩,⟨Z1190,(R (R (R Z4792 u20 20) u72 72) u84 84),(R (R Z7689 u98 98) u104 104),Z1190⟩,⟨(R (R u103 Z2024 103) u104 104),Z5460,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2773,Z6156,Z2773,Z2773⟩⟩,⟨⟨Z372,(R Z4003 u72 72),Z7025,Z372⟩,⟨Z1381,(R Z5072 u127 127),Z1381,Z1381⟩,⟨Z2224,Z5615,Z2224,Z2224⟩,⟨(R u60 Z2962 60),(R Z6418 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4295 u20 20) u84 84),Z7245,(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5201 u20 20) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2339 45),(R Z5752 u127 127),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3237,Z6578,Z3237,Z3237⟩⟩,⟨⟨(R Z930 u84 84),Z4583,(R Z7505 u88 88),(R Z930 u84 84)⟩,⟨(R u103 Z1809 103),(R (R (R Z5351 u20 20) u84 84) u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2549 113),(R Z5998 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3488,(R Z6752 u88 88),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34446 ok34446)
