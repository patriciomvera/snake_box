import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s21760 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123158187999299) (lf 57349) (lf 57349)) (node (lf 8486322024707295297670) (lf 1071941932593037320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430134419) (lf 108864805060676) (lf 14430134419) (lf 14430134419)) (lf 16577896681)) (node (node (lf 83572078723204) (lf 9371909843336049639448) (lf 83572078723204) (lf 83572078723204)) (node (lf 135801968320663) (lf 13959913552) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 1153051260267364422) (lf 14564384981) (lf 14564384981)) (lf 3490077)) (node (node (lf 86321931657349) (lf 7379517371482252951582) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115624304824) (lf 1107994367903711259) (lf 106115624304824) (lf 106115624304824)) (lf 1925349) (lf 3539297)) (node (node (lf 119309428007063) (lf 963869287981432884) (lf 119309428007063) (lf 119309428007063)) (node (lf 110514274869385) (lf 7969633027961332547596) (lf 110514274869385) (lf 110514274869385)) (lf 893035) (lf 963856087936163868))) (node (node (node (lf 7158066364012550996100) (lf 85772107743256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062952877763625100) (lf 1130485979371716622) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134705007206597) (lf 17181573200) (lf 134705007206597) (lf 134705007206597)) (lf 17248755897)) (node (node (lf 11610988683) (lf 95669055619100) (lf 11610988683) (lf 11610988683)) (node (lf 106115288703129) (lf 2097403) (lf 106115288703129) (lf 106115288703129)) (lf 1810643) (lf 3309867)) (node (node (lf 1237015) (lf 14228504660) (lf 1237015) (lf 1237015)) (node (lf 11953940565910645915652) (lf 1108004263508508699) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7047258149) (lf 3211639)) (node (node (lf 1279055281468424212) (lf 1008923975952891990) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 8560262142083443769540) (lf 82473304375316) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449976937) (lf 954849988058832926))) (node (node (node (lf 11074117765) (lf 116558433779736) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 1130493676355878932) (lf 1482805) (lf 1482805)) (node (lf 12617969311018801217558) (lf 7969822192339821985828) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 9445881521099734106334)) (node (node (lf 783713206178758790) (lf 864791194482688028) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564827) (lf 1130531060959739942) (lf 1564827) (lf 1564827)) (lf 17114603743) (lf 3342661)) (node (node (lf 118207768879239) (lf 116561655005256) (lf 118207768879239) (lf 118207768879239)) (node (lf 12027736550504384708614) (lf 7969633025762309292040) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 9003074085041038983332) (lf 3383707)) (node (node (lf 8191210140077751713934) (lf 954873085050912840) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 120960239304844) (lf 118757322850326) (lf 120960239304844) (lf 120960239304844)) (lf 2007157) (lf 109964250415176))) (node (node (node (lf 9597689991) (lf 1144009973065302040) (lf 9597689991) (lf 9597689991)) (node (lf 9002857885867424759956) (lf 1130517865746268182) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 1153035866164822072) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3449251)) (node (node (lf 14161207443) (lf 810742501530304542) (lf 14161207443) (lf 14161207443)) (node (lf 12685058205) (lf 936856485035114564) (lf 12685058205) (lf 12685058205)) (lf 141302345490641) (lf 3490135)) (node (node (lf 13745439023113) (lf 105565331488822) (lf 13745439023113) (lf 13745439023113)) (node (lf 48933166964745) (lf 7231952413996934955016) (lf 48933166964745) (lf 48933166964745)) (lf 16040911047) (lf 1008913529116033048)) (node (node (lf 125906229436549) (lf 16845438984) (lf 125906229436549) (lf 125906229436549)) (node (lf 130856783495310) (lf 114360215797796) (lf 130856783495310) (lf 130856783495310)) (lf 69826975031351) (lf 900818886352986164)))) (node (node (node (node (lf 1106053) (lf 963880284506996808) (lf 1106053) (lf 1106053)) (node (lf 11611234443) (lf 1107970729612066824) (lf 11611234443) (lf 11611234443)) (node (lf 48933972254741) (lf 135253084520516) (lf 48933972254741) (lf 48933972254741)) (lf 17249001689)) (node (node (lf 109961364447366) (lf 6641539521041959993372) (lf 109961364447366) (lf 109961364447366)) (node (lf 9076626847213796245654) (lf 16846094424) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441666201) (lf 1153051261475323992) (lf 119311441666201) (lf 119311441666201)) (lf 3440927)) (node (node (lf 117108257235077) (lf 1144019869072605214) (lf 117108257235077) (lf 117108257235077)) (node (lf 140750441906360) (lf 972891879123910736) (lf 140750441906360) (lf 140750441906360)) (lf 1925351) (lf 3309923)) (node (node (lf 972861642219094152) (lf 954863188238303286) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 119310502125705) (lf 114358605185036) (lf 119310502125705) (lf 119310502125705)) (lf 130307833233580) (lf 1144000075715338268))) (node (node (node (lf 4630585349) (lf 864776900562878488) (lf 4630585349) (lf 4630585349)) (node (lf 855780147877691534) (lf 882790748645785614) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8117540287063797563540) (lf 134154915053656) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1153056760108089528)) (node (node (lf 11611119757) (lf 900814493943660572) (lf 11611119757) (lf 11611119757)) (node (lf 864792845495992472) (lf 891802896575283236) (lf 864792845495992472) (lf 864792845495992472)) (lf 2056415) (lf 3506487)) (node (node (lf 47832447000599) (lf 100067638165556) (lf 47832447000599) (lf 47832447000599)) (node (lf 125907571875973) (lf 1130534363923857512) (lf 125907571875973) (lf 125907571875973)) (lf 7852564517) (lf 3309943)) (node (node (lf 990878240020267148) (lf 963875885453852724) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8560262142083443769480) (lf 107762072190996) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 909417) (lf 1409187))) (node (node (node (lf 13221798021) (lf 819749700382408728) (lf 13221798021) (lf 13221798021)) (node (lf 64325255864341) (lf 1130512368053829652) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748119) (lf 1153051257985663012) (lf 119311441748119) (lf 119311441748119)) (lf 17249067233)) (node (node (lf 122889) (lf 954868684588482588) (lf 122889) (lf 122889)) (node (lf 2056371) (lf 1130538757541249062) (lf 2056371) (lf 2056371)) (lf 14967038111) (lf 3293511)) (node (node (lf 118209782145171) (lf 139653010145376) (lf 118209782145171) (lf 118209782145171)) (node (lf 15503909063) (lf 7231799291609604079624) (lf 15503909063) (lf 15503909063)) (lf 7047274567) (lf 702645109250031640)) (node (node (lf 417827) (lf 1008922877649223764) (lf 417827) (lf 417827)) (node (lf 14966988999) (lf 17181098006) (lf 14966988999) (lf 14966988999)) (lf 7852433461) (lf 123156845822019))) (node (node (node (lf 10134610055) (lf 864791194214252568) (lf 10134610055) (lf 10134610055)) (node (lf 1499191) (lf 1130538756467507222) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 7674737355146901635140) (lf 53332287348821) (lf 53332287348821)) (lf 3211529)) (node (node (lf 46731190509587) (lf 963864888861179934) (lf 46731190509587) (lf 46731190509587)) (node (lf 8523341879) (lf 1130533261996294212) (lf 8523341879) (lf 8523341879)) (lf 141302345441489) (lf 3359067)) (node (node (lf 48929945346057) (lf 109964049088584) (lf 48929945346057) (lf 48929945346057)) (node (lf 44535120437257) (lf 7674728314962298044424) (lf 44535120437257) (lf 44535120437257)) (lf 15503777959) (lf 13087506460)) (node (node (lf 8412526040113556504708) (lf 828747552714588168) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 663625) (lf 114360350015526) (lf 663625) (lf 663625)) (lf 17114783987) (lf 105565330628662)))) (node (node (node (node (lf 1138823) (lf 963886874261880899) (lf 1138823) (lf 1138823)) (node (lf 130303739125925) (lf 698136016963354636) (lf 130303739125925) (lf 130303739125925)) (node (lf 12544182333624451366932) (lf 127556637229126) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 16577667257)) (node (node (lf 9597722763) (lf 7822131141761518780444) (lf 9597722763) (lf 9597722763)) (node (lf 1405154423445291032) (lf 15973179502) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 119311307448473) (lf 3195173)) (node (node (lf 117110136348821) (lf 13423181896) (lf 117110136348821) (lf 117110136348821)) (node (lf 680003) (lf 1071971070926241872) (lf 680003) (lf 680003)) (lf 1990891) (lf 3260777)) (node (node (lf 972878684850651272) (lf 116561118871636) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 114912455598217) (lf 17181016076) (lf 114912455598217) (lf 114912455598217)) (lf 17114718443) (lf 107213927727134))) (node (node (node (lf 2483200005) (lf 774706007527112728) (lf 2483200005) (lf 2483200005)) (node (lf 1466419) (lf 1130522263255973902) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834291348) (lf 17181769832) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2056427)) (node (node (lf 2080497671) (lf 819750800162471964) (lf 2080497671) (lf 2080497671)) (node (lf 11584834534455200006170) (lf 1130538757407031332) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1126021967398977690) (lf 3359035)) (node (node (lf 84023517546408279781031942) (lf 123157382692916) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8412670170696942895236) (lf 140754334613612) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638241477) (lf 3219847)) (node (node (lf 1288046537603203086) (lf 9371846808334429126708) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 14027366541) (lf 127553281785876) (lf 14027366541) (lf 14027366541)) (lf 893009) (lf 13423370312))) (node (node (node (lf 2617319431) (lf 963864888458526744) (lf 2617319431) (lf 2617319431)) (node (lf 99517816152213) (lf 1130533258775068692) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 1153040263003439142) (lf 119311441649815) (lf 119311441649815)) (lf 141304291655872)) (node (node (lf 5435924489) (lf 9371846795140289593372) (lf 5435924489) (lf 5435924489)) (node (lf 9224227824150015983770) (lf 1130517868027969592) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1843297) (lf 3293515)) (node (node (lf 118209782145159) (lf 109962841129032) (lf 118209782145159) (lf 118209782145159)) (node (lf 44535120453701) (lf 107761266884616) (lf 44535120453701) (lf 44535120453701)) (lf 7449927719) (lf 107214061895704)) (node (node (lf 1466531) (lf 9371900862525073948744) (lf 1466531) (lf 1466531)) (node (lf 14966988943) (lf 1153029266813255702) (lf 14966988943) (lf 14966988943)) (lf 16443547861) (lf 12886327459))) (node (node (node (lf 13355901063) (lf 900825488791502872) (lf 13355901063) (lf 13355901063)) (node (lf 65424633258007) (lf 12349300792) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287348761) (lf 1153040265016705092) (lf 53332287348761) (lf 53332287348761)) (lf 3162391)) (node (node (lf 46732801187861) (lf 900815593589506078) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953575583) (lf 1130538759554515012) (lf 12953575583) (lf 12953575583)) (lf 1153045214564909264) (lf 3539291)) (node (node (lf 48932092846089) (lf 139650863038590) (lf 48932092846089) (lf 48932092846089)) (node (lf 57730333810761) (lf 8560181037701221892104) (lf 57730333810761) (lf 57730333810761)) (lf 15638241481) (lf 810733699330375708)) (node (node (lf 10847144912192639614982) (lf 891797947497889800) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15101206729) (lf 107764488110136) (lf 15101206729) (lf 15101206729)) (lf 17114783959) (lf 963870381587324982)))) (node (node (node (node (lf 1204363) (lf 1144030862041055299) (lf 1204363) (lf 1204363)) (node (lf 1062952877763674276) (lf 1130531059214909452) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 134704470319301) (lf 118761215164496) (lf 134704470319301) (lf 134704470319301)) (lf 16443580633)) (node (node (lf 1946263563) (lf 98966515908636) (lf 1946263563) (lf 1946263563)) (node (lf 12416639157) (lf 16510050422) (lf 12416639157) (lf 12416639157)) (lf 14564270233) (lf 3162407)) (node (node (lf 7822230220957885309074) (lf 12081020980) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1613893) (lf 1130531064315183192) (lf 1613893) (lf 1613893)) (lf 8929278100447367282850) (lf 3482023)) (node (node (lf 1302683) (lf 954873083842953288) (lf 1302683) (lf 1302683)) (node (lf 128107668971721) (lf 114358739402766) (lf 128107668971721) (lf 128107668971721)) (lf 140203773452463) (lf 105563719753758))) (node (node (node (lf 10000343173) (lf 11678187544) (lf 10000343173) (lf 10000343173)) (node (lf 16308936883) (lf 140754333843470) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254295) (lf 17181818990) (lf 65426915254295) (lf 65426915254295)) (lf 2089087)) (node (node (lf 96217938911367) (lf 963865988238589980) (lf 96217938911367) (lf 96217938911367)) (node (lf 1548443) (lf 1130512369261789222) (lf 1548443) (lf 1548443)) (lf 1810645) (lf 3178821)) (node (node (lf 87421443301511) (lf 123157516910646) (lf 87421443301511) (lf 87421443301511)) (node (lf 12027736550504451858498) (lf 76974940848136) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 15906676901) (lf 3441021)) (node (node (lf 855771350710796430) (lf 963875885588070454) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15906611397) (lf 101165136543766) (lf 15906611397) (lf 15906611397)) (lf 16443662547) (lf 15033983072))) (node (node (node (lf 4764852231) (lf 105564794454040) (lf 4764852231) (lf 4764852231)) (node (lf 103915996881045) (lf 16845553686) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116066455) (lf 8560172056890246201400) (lf 135804116066455) (lf 135804116066455)) (lf 3285391)) (node (node (lf 10134659219) (lf 109961766567966) (lf 10134659219) (lf 10134659219)) (node (lf 12953559221) (lf 1130538758749208632) (lf 12953559221) (lf 12953559221)) (lf 23623114832) (lf 3424597)) (node (node (lf 7896026202252887867526) (lf 105565197271092) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 48933703852103) (lf 127552476479496) (lf 48933703852103) (lf 48933703852103)) (lf 16040927463) (lf 900827138058944536)) (node (node (lf 10773348927598900822020) (lf 698139315229851656) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130856783577286) (lf 1153051257046138902) (lf 130856783577286) (lf 130856783577286)) (lf 1103514964915290292) (lf 117660831826006))) (node (node (node (lf 4899151881) (lf 1144019868669952024) (lf 4899151881) (lf 4899151881)) (node (lf 101717107859607) (lf 16845930564) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972287513) (lf 8560226107782356140102) (lf 48933972287513) (lf 48933972287513)) (lf 3424537)) (node (node (lf 117108257235091) (lf 864790095105261598) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114325175) (lf 1130531063107223622) (lf 17114325175) (lf 17114325175)) (lf 827427) (lf 3440993)) (node (node (lf 84122774184073) (lf 1144030865128407124) (lf 84122774184073) (lf 84122774184073)) (node (lf 99135164195684672269221896) (lf 1153040260990173192) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7315742763) (lf 900805692213452828)) (node (node (lf 819750800901554310) (lf 1130522262853320712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14430150867) (lf 127555697705016) (lf 14430150867) (lf 14430150867)) (lf 16577650871) (lf 109964250579016))))) (node (node (node (node (node (lf 548871) (lf 139650862661699) (lf 548871) (lf 548871)) (node (lf 1400875) (lf 1130534357481406472) (lf 1400875) (lf 1400875)) (node (lf 8929188018558074372242) (lf 114362363281476) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577896665)) (node (node (lf 900803497552822404) (lf 86871887822876) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7010591510958326464662) (lf 16846028880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441764505) (lf 1153055658313941062) (lf 119311441764505) (lf 119311441764505)) (lf 3522845)) (node (node (lf 99516339658901) (lf 900825489194156062) (lf 99516339658901) (lf 99516339658901)) (node (lf 1153027620231151800) (lf 1130538759688732742) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1990885) (lf 3195235)) (node (node (lf 101715094446217) (lf 1144013273076580404) (lf 101715094446217) (lf 101715094446217)) (node (lf 128107132035271) (lf 81373255860236) (lf 128107132035271) (lf 128107132035271)) (lf 893029) (lf 963877533110681628))) (node (node (node (lf 1089541) (lf 774704908015468568) (lf 1089541) (lf 1089541)) (node (lf 96218744414351) (lf 10403037198) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510330671253) (lf 127557845188696) (lf 121510330671253) (lf 121510330671253)) (lf 15638143161)) (node (node (lf 95118293049477) (lf 810742501396086812) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953526453) (lf 747687708499165220) (lf 12953526453) (lf 12953526453)) (lf 2056413) (lf 3424565)) (node (node (lf 17044108140563) (lf 14362722390) (lf 17044108140563) (lf 17044108140563)) (node (lf 14295834821) (lf 1130538760896692312) (lf 14295834821) (lf 14295834821)) (lf 7852630117) (lf 3228023)) (node (node (lf 1279055281468424204) (lf 1144031964774252630) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 7969930299079227113608) (lf 7674521155976508391444) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7449976913) (lf 963857187447791646))) (node (node (node (lf 13221601413) (lf 117657945423896) (lf 13221601413) (lf 13221601413)) (node (lf 64324987412501) (lf 1130494775867523092) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104419557713788950) (lf 1153029267752779812) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 9445881521099733975230)) (node (node (lf 1006739465) (lf 7822239228152575868956) (lf 1006739465) (lf 1006739465)) (node (lf 2056383) (lf 1130533259983028262) (lf 2056383) (lf 2056383)) (lf 15101321375) (lf 3162439)) (node (node (lf 118209782161559) (lf 117661166649416) (lf 118209782161559) (lf 118209782161559)) (node (lf 14430052551) (lf 81372987424776) (lf 14430052551) (lf 14430052551)) (lf 1892455) (lf 3408255)) (node (node (lf 303139) (lf 1008916280579457096) (lf 303139) (lf 303139)) (node (lf 129756332327052) (lf 127553416003606) (lf 129756332327052) (lf 129756332327052)) (lf 7852679253) (lf 116559775957027))) (node (node (node (lf 10134560903) (lf 864790094702608408) (lf 10134560903) (lf 10134560903)) (node (lf 9002839869819446395028) (lf 1130522263792844822) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061472918) (lf 1153040264211398712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 105564660285470) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992669) (lf 1130517868833275972) (lf 12684992669) (lf 12684992669)) (lf 123709890961617) (lf 3211609)) (node (node (lf 31337759301653) (lf 954863188104085558) (lf 31337759301653) (lf 31337759301653)) (node (lf 57729259986953) (lf 7674674271766769500168) (lf 57729259986953) (lf 57729259986953)) (lf 16040911015) (lf 1143997876692082712)) (node (node (lf 810742502000967812) (lf 738675560167014408) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1712209) (lf 118758262374436) (lf 1712209) (lf 1712209)) (lf 13798732086116386258998) (lf 900827139937992756)))) (node (node (node (node (lf 1138821) (lf 1008916280780783688) (lf 1138821) (lf 1138821)) (node (lf 15772000427) (lf 1130538755527983112) (lf 15772000427) (lf 15772000427)) (node (lf 64327403610133) (lf 17181474884) (lf 64327403610133) (lf 64327403610133)) (lf 17249001657)) (node (node (lf 109961364447364) (lf 6715326497336932417564) (lf 109961364447364) (lf 109961364447364)) (node (lf 9076653869361651826838) (lf 15570526312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384921) (lf 1153055659521900632) (lf 14564384921) (lf 14564384921)) (lf 3490079)) (node (node (lf 117110136316053) (lf 7822320294045380313118) (lf 117110136316053) (lf 117110136316053)) (node (lf 565315) (lf 1130522267685158992) (lf 565315) (lf 565315)) (lf 1990887) (lf 3342691)) (node (node (lf 972878684850667668) (lf 963870387493060662) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 128106595147913) (lf 118756651761676) (lf 128106595147913) (lf 128106595147913)) (lf 1957999) (lf 1144021518205829148))) (node (node (node (lf 1409392645) (lf 7379400274593406222360) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664260774) (lf 891797947900542990) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002018649834406036) (lf 135254426697816) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1153055660596461752)) (node (node (lf 774704907278172292) (lf 954857689472204828) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 516157) (lf 1130512369127571492) (lf 516157) (lf 516157)) (lf 1826971) (lf 3178809)) (node (node (lf 30238650327059) (lf 12886376500) (lf 30238650327059) (lf 30238650327059)) (node (lf 15369674949) (lf 140754334580840) (lf 15369674949) (lf 15369674949)) (lf 6778560549) (lf 3342711)) (node (node (lf 990895282651873428) (lf 1144019870549000244) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1486246156182241290) (lf 108861583835156) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 909393) (lf 1597612))) (node (node (node (lf 1105927) (lf 105564660236312) (lf 1105927) (lf 1105927)) (node (lf 64324987297813) (lf 936833944576983060) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881991) (lf 1153052357497307172) (lf 122610110881991) (lf 122610110881991)) (lf 17249067201)) (node (node (lf 5435940873) (lf 963875883843239964) (lf 5435940873) (lf 5435940873)) (node (lf 1400987) (lf 1130511270958104632) (lf 1400987) (lf 1400987)) (lf 2089183) (lf 3342663)) (node (node (lf 100615985488007) (lf 98967724851252) (lf 100615985488007) (lf 100615985488007)) (node (lf 14430036103) (lf 7674521149379438624776) (lf 14430036103) (lf 14430036103)) (lf 7047274535) (lf 711652308504789016)) (node (node (lf 1351843) (lf 1144030866470584404) (lf 1351843) (lf 1351843)) (node (lf 16040730823) (lf 7674674279463350894614) (lf 16040730823) (lf 16040730823)) (lf 13724904574675183108148) (lf 123158389948512))) (node (node (node (lf 11208351879) (lf 7379517368183718068248) (lf 11208351879) (lf 11208351879)) (node (lf 31339772698647) (lf 11007123492) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106603593) (lf 8560181070686570725444) (lf 48934106603593) (lf 48934106603593)) (lf 3293449)) (node (node (lf 29139004497941) (lf 810743601041932318) (lf 29139004497941) (lf 29139004497941)) (node (lf 8523341855) (lf 1130534361507938372) (lf 8523341855) (lf 8523341855)) (lf 1013431976714764496) (lf 3391835)) (node (node (lf 48932092846103) (lf 116561118855252) (lf 48932092846103) (lf 48932092846103)) (node (lf 57730333745221) (lf 8560172030501967134728) (lf 57730333745221) (lf 57730333745221)) (lf 1908841) (lf 95668451639324)) (node (node (lf 1368103) (lf 1130504670667014152) (lf 1368103) (lf 1368103)) (node (lf 794705) (lf 118758396592166) (lf 794705) (lf 794705)) (lf 16577880279) (lf 900819985864613942)))) (node (node (node (node (lf 1204359) (lf 963886881576763476) (lf 1204359) (lf 1204359)) (node (lf 130304812884133) (lf 10403020812) (lf 130304812884133) (lf 130304812884133)) (node (lf 12544308436063486623764) (lf 134153707094086) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 17248985321)) (node (node (lf 11476787339) (lf 7895918118056491204636) (lf 11476787339) (lf 11476787339)) (node (lf 171527639564312) (lf 16846274670) (lf 171527639564312) (lf 171527639564312)) (lf 14564368537) (lf 3260709)) (node (node (lf 117110136283269) (lf 14362706006) (lf 117110136283269) (lf 117110136283269)) (node (lf 1614019) (lf 1130534362313244752) (lf 1614019) (lf 1614019)) (lf 1925315) (lf 3309929)) (node (node (lf 237595) (lf 117660630499414) (lf 237595) (lf 237595)) (node (lf 128107668906181) (lf 81373390077966) (lf 128107668906181) (lf 128107668906181)) (lf 140203773485231) (lf 107214061944862))) (node (node (node (lf 4630683653) (lf 783713206781853720) (lf 4630683653) (lf 4630683653)) (node (lf 3691421747) (lf 1130531059349127182) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 135255768875116) (lf 1761367) (lf 1761367)) (lf 25502318652)) (node (node (lf 96217938911371) (lf 105564794486812) (lf 96217938911371) (lf 96217938911371)) (node (lf 1564861) (lf 882796796832153638) (lf 1564861) (lf 1564861)) (lf 15101305045) (lf 3391803)) (node (node (lf 87421443301523) (lf 12886392886) (lf 87421443301523) (lf 87421443301523)) (node (lf 1630279) (lf 1130537662861443182) (lf 1630279) (lf 1630279)) (lf 15638241445) (lf 3375485)) (node (node (lf 1288063580369010710) (lf 9371900851529957670964) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 15906611409) (lf 135249863294996) (lf 15906611409) (lf 15906611409)) (lf 860241) (lf 14227767363))) (node (node (node (lf 4764803079) (lf 1144008873553674264) (lf 4764803079) (lf 4764803079)) (node (lf 134702322573477) (lf 1130537656821645332) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415255) (lf 1153051258119880742) (lf 135804250415255) (lf 135804250415255)) (lf 3187075)) (node (node (lf 663565) (lf 9371900838335818137628) (lf 663565) (lf 663565)) (node (lf 4094074909) (lf 1130522266074546232) (lf 4094074909) (lf 4094074909)) (lf 193520556769360) (lf 3277139)) (node (node (lf 6715326495144419672198) (lf 116559910895700) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 48933166964805) (lf 108860778528776) (lf 48933166964805) (lf 48933166964805)) (lf 7986798663) (lf 810731500307120152)) (node (node (lf 1351717) (lf 698134917183275016) (lf 1351717) (lf 1351717)) (node (lf 16040730767) (lf 8560226081394077073430) (lf 16040730767) (lf 16040730767)) (lf 16443547829) (lf 12886327363))) (node (node (node (lf 13356032135) (lf 954868684320047128) (lf 13356032135) (lf 13356032135)) (node (lf 65424633159703) (lf 16845832248) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106505241) (lf 1153051260133146692) (lf 48934106505241) (lf 48934106505241)) (lf 3277079)) (node (node (lf 83418980840614172431630340) (lf 954858789118050334) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 17114341567) (lf 1130517868967493702) (lf 17114341567) (lf 17114341567)) (lf 1153045214430691536) (lf 3318163)) (node (node (lf 10330573011789929414664) (lf 954873083708735560) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 57729796874249) (lf 1153030365385375752) (lf 57729796874249) (lf 57729796874249)) (lf 128108541542600) (lf 819740898585133084)) (node (node (lf 100617059360903) (lf 1130512367248523272) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728595) (lf 108863999754296) (lf 1728595) (lf 1728595)) (lf 17114783927) (lf 1008906378532118582)))) (node (node (node (node (lf 1335435) (lf 1008923970718318659) (lf 1335435) (lf 1335435)) (node (lf 1062944631225090188) (lf 1071941932861472780) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 117112149942421) (lf 127557308317776) (lf 117112149942421) (lf 117112149942421)) (lf 16443580601)) (node (node (lf 1946263557) (lf 109961632350236) (lf 1946263557) (lf 1946263557)) (node (lf 106115288719513) (lf 16846340214) (lf 106115288719513) (lf 106115288719513)) (lf 8265118743802991411352) (lf 3211559)) (node (node (lf 7822230218758660702340) (lf 12215238710) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11953868501719538221060) (lf 1130533263338471512) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1876069) (lf 3195253)) (node (node (lf 1269907) (lf 1144024268192858184) (lf 1269907) (lf 1269907)) (node (lf 119311039013001) (lf 118756785979406) (lf 119311039013001) (lf 119311039013001)) (lf 16040911023) (lf 105563720015902))) (node (node (node (lf 11074084997) (lf 98966247473176) (lf 11074084997) (lf 11074084997)) (node (lf 12282388627) (lf 1130485979774369812) (lf 12282388627) (lf 12282388627)) (node (lf 65426781003799) (lf 135256305746036) (lf 65426781003799) (lf 65426781003799)) (lf 210015244697710)) (node (node (lf 10671480967) (lf 1144009973333737500) (lf 10671480967) (lf 10671480967)) (node (lf 2056381) (lf 936839992360697894) (lf 2056381) (lf 2056381)) (lf 14832803997) (lf 3195205)) (node (node (lf 100615985504407) (lf 13423345736) (lf 100615985504407) (lf 100615985504407)) (node (lf 12027664485213765386246) (lf 7969624018563054534664) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16443547845) (lf 3506557)) (node (node (lf 999886538786652302) (lf 1144019870683217974) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14832672909) (lf 107762206408726) (lf 14832672909) (lf 14832672909)) (lf 16577880275) (lf 17047249022))) (node (node (node (lf 2617434119) (lf 900815593186852888) (lf 2617434119) (lf 2617434119)) (node (lf 134702322458773) (lf 1130493676490096662) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571270) (lf 1153029269094957112) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293443)) (node (node (lf 12013707411) (lf 116558836432926) (lf 12013707411) (lf 12013707411)) (node (lf 12953559213) (lf 891820483057057819) (lf 12953559213) (lf 12953559213)) (lf 193520556769360) (lf 3359063)) (node (node (lf 7896026205551489900678) (lf 900818893063913524) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 57729796874311) (lf 135249057988616) (lf 57729796874311) (lf 57729796874311)) (lf 16577798375) (lf 954846689523949592)) (node (node (lf 99517413499013) (lf 1130484879457419272) (lf 99517413499013) (lf 99517413499013)) (node (lf 122059750949006) (lf 1153052356557783062) (lf 122059750949006) (lf 122059750949006)) (lf 2023543) (lf 139649654702115))) (node (node (node (lf 9740205143286557491204) (lf 7822320290746845429784) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 135802102669479) (lf 13288128539) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287234073) (lf 1153035867104346182) (lf 53332287234073) (lf 53332287234073)) (lf 3375389)) (node (node (lf 99516339626131) (lf 7379508364282998194206) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226783) (lf 1130533262130511942) (lf 12819226783) (lf 12819226783)) (lf 942183) (lf 3473761)) (node (node (lf 101715094462613) (lf 1144031964640034902) (lf 101715094462613) (lf 101715094462613)) (node (lf 99135754527527676485861384) (lf 1153049057083326472) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16040960235) (lf 900827138327379996)) (node (node (lf 1035927981531652258) (lf 1044920334828765192) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16309199059) (lf 134152767569976) (lf 16309199059) (lf 16309199059)) (lf 140204310192311) (lf 116561118134339))))) (node (node (node (node (node (lf 286739) (lf 954873077803057219) (lf 286739) (lf 286739)) (node (lf 1342130965958639626) (lf 1098963530357309448) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1744981) (lf 118760409858116) (lf 1744981) (lf 1744981)) (lf 16577896633)) (node (node (lf 109960357789828) (lf 774706007795548188) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651925158) (lf 14496235547) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272279) (lf 1153040265822011472) (lf 15101272279) (lf 15101272279)) (lf 3359007)) (node (node (lf 117108525703317) (lf 954868684722700318) (lf 117108525703317) (lf 117108525703317)) (node (lf 140750441922748) (lf 140750776483867) (lf 140750441922748) (lf 140750441922748)) (lf 1876163) (lf 3228003)) (node (node (lf 119307280490633) (lf 105565331505206) (lf 119307280490633) (lf 119307280490633)) (node (lf 114912455614601) (lf 101164465455116) (lf 114912455614601) (lf 114912455614601)) (lf 15906726061) (lf 1008892084880957468))) (node (node (node (lf 1409359877) (lf 783712107270209560) (lf 1409359877) (lf 1409359877)) (node (lf 131403384938639) (lf 738675560569667598) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470204565) (lf 129756868477016) (lf 134704470204565) (lf 134704470204565)) (lf 1153056760913395896)) (node (node (lf 10537246853) (lf 819749700650844188) (lf 10537246853) (lf 10537246853)) (node (lf 12416622745) (lf 1130494776941264932) (lf 12416622745) (lf 12416622745)) (lf 1810587) (lf 3359031)) (node (node (lf 30238650343447) (lf 15033811040) (lf 30238650343447) (lf 30238650343447)) (node (lf 15369576645) (lf 140754334449752) (lf 15369576645) (lf 15369576645)) (lf 7315693605) (lf 3252619)) (node (node (lf 121506572181645) (lf 864791196093300788) (lf 121506572181645) (lf 121506572181645)) (node (lf 8560226109437932765320) (lf 91269397528596) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 909421) (lf 1008893184392585246))) (node (node (node (lf 11074183301) (lf 95669055586328) (lf 11074183301) (lf 11074183301)) (node (lf 31339638464533) (lf 1130504671472320532) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 1153030367264423972) (lf 119311441748167) (lf 119311441748167)) (lf 9445881521099197104318)) (node (node (lf 122893) (lf 9371765730346996776988) (lf 122893) (lf 122893)) (node (lf 1466539) (lf 1130534359494672422) (lf 1466539) (lf 1466539)) (lf 1827031) (lf 3211591)) (node (node (lf 100615985488019) (lf 123158724870216) (lf 100615985488019) (lf 100615985488019)) (node (lf 13490512007) (lf 7674512142180183867400) (lf 13490512007) (lf 13490512007)) (lf 7449944167) (lf 3441023)) (node (node (lf 319523) (lf 1144024269400817736) (lf 319523) (lf 319523)) (node (lf 129757137731724) (lf 134150485868566) (lf 129757137731724) (lf 129757137731724)) (lf 7852679221) (lf 116559775957059))) (node (node (node (lf 11208302727) (lf 7379508360984463310872) (lf 11208302727) (lf 11208302727)) (node (lf 9002857884217955877012) (lf 1130531059885998102) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 1153051259327840312) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3547567)) (node (node (lf 1220629) (lf 900814494077878302) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 1130522266879852612) (lf 1564735) (lf 1564735)) (lf 141302345474265) (lf 3277145)) (node (node (lf 48929945346069) (lf 963870387358842934) (lf 48929945346069) (lf 48929945346069)) (node (lf 48933703852101) (lf 8560117987306438590472) (lf 48933703852101) (lf 48933703852101)) (lf 16577781959) (lf 711654507528044572)) (node (node (lf 1026915284114751620) (lf 1130493675550572552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6510223433) (lf 135250937036836) (lf 6510223433) (lf 6510223433)) (lf 13798700558169410289718) (lf 1008905279020490804)))) (node (node (node (node (lf 1204357) (lf 1144024264971190339) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 140747891343368) (lf 11745452171) (lf 11745452171)) (node (lf 64327135043605) (lf 114362497499206) (lf 64327135043605) (lf 64327135043605)) (lf 16577798361)) (node (node (lf 1006739467) (lf 864778000342958108) (lf 1006739467) (lf 1006739467)) (node (lf 1515577) (lf 16846225512) (lf 1515577) (lf 1515577)) (node (lf 15101272277) (lf 1153055660864077932) (lf 15101272277) (lf 15101272277)) (lf 3522847)) (node (node (lf 99516339626117) (lf 12081004596) (lf 99516339626117) (lf 99516339626117)) (node (lf 581699) (lf 1130531063778312272) (lf 581699) (lf 581699)) (lf 1892547) (lf 3178857)) (node (node (lf 7969822186296669536392) (lf 1144014372588208182) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 119311039013061) (lf 127552744914956) (lf 119311039013061) (lf 119311039013061)) (lf 8523735147) (lf 10603749406))) (node (node (node (lf 2483134469) (lf 7822122132363240767512) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664260750) (lf 1130512367651176462) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9002984002601856041108) (lf 17181638744) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2089211)) (node (node (lf 1171471) (lf 963864888726962204) (lf 1171471) (lf 1171471)) (node (lf 499739) (lf 1130522264732368932) (lf 499739) (lf 499739)) (lf 2056403) (lf 3211577)) (node (node (lf 47832447049751) (lf 109963242962996) (lf 47832447049751) (lf 47832447049751)) (node (lf 14295801989) (lf 1130534364192292972) (lf 14295801989) (lf 14295801989)) (lf 15906709733) (lf 3449251)) (node (node (lf 990895282651873420) (lf 7822320306140008218676) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14832771269) (lf 114359142055956) (lf 14832771269) (lf 14832771269)) (lf 7315726417) (lf 1573027))) (node (node (node (lf 1006706695) (lf 900814493675225112) (lf 1006706695) (lf 1006706695)) (node (lf 93089501971846011145191444) (lf 1130517865612050452) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122610110881943) (lf 1153029267886997542) (lf 122610110881943) (lf 122610110881943)) (lf 141304358772929)) (node (node (lf 663567) (lf 1144019868938387484) (lf 663567) (lf 663567)) (node (lf 2056363) (lf 1130512370469748792) (lf 2056363) (lf 2056363)) (lf 1826975) (lf 3457353)) (node (node (lf 118208171532423) (lf 100067236479030) (lf 118208171532423) (lf 118208171532423)) (node (lf 8486466154191170060422) (lf 8559964864919107715080) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7986864231) (lf 94568201084952)) (node (node (lf 1368227) (lf 1008923977160851542) (lf 1368227) (lf 1368227)) (node (lf 14027382927) (lf 7674728322658879438870) (lf 14027382927) (lf 14027382927)) (lf 16443662549) (lf 139649520484419))) (node (node (node (lf 13355835527) (lf 7822239225953552613400) (lf 13355835527) (lf 13355835527)) (node (lf 65424767508519) (lf 16845668388) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106603545) (lf 1153030369411907652) (lf 48934106603545) (lf 48934106603545)) (lf 3326217)) (node (node (lf 46731190542357) (lf 819750800296689694) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953575607) (lf 1130537660042870852) (lf 12953575607) (lf 12953575607)) (lf 1153045214564942040) (lf 3440987)) (node (node (lf 31337759285257) (lf 117660630483030) (lf 31337759285257) (lf 31337759285257)) (node (lf 48933166948361) (lf 1153029265873731592) (lf 48933166948361) (lf 48933166948361)) (lf 1621353597059760200) (lf 95667981148188)) (node (node (lf 1324087979878400006) (lf 882790748243132424) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1712329) (lf 135251071254566) (lf 1712329) (lf 1712329)) (lf 16577880247) (lf 900827140072210486)))) (node (node (node (node (lf 1335431) (lf 1008922871206674499) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 1130512367516958732) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308434414017740820) (lf 135253218738246) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17248985305)) (node (node (lf 765696608578928779) (lf 11544002588) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 106115288719541) (lf 16375513115) (lf 106115288719541) (lf 106115288719541)) (lf 15101272265) (lf 3309861)) (node (node (lf 6641530511650192507012) (lf 15033794656) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1630403) (lf 1130537660848177232) (lf 1630403) (lf 1630403)) (lf 1925283) (lf 3244399)) (node (node (lf 253979) (lf 123158188638304) (lf 253979) (lf 253979)) (node (lf 119310502109321) (lf 82472901722126) (lf 119310502109321) (lf 119310502109321)) (lf 16040943791) (lf 810734798842003486))) (node (node (node (lf 4630814725) (lf 864778000074522648) (lf 4630814725) (lf 4630814725)) (node (lf 12282405043) (lf 1071941932995690510) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254343) (lf 17181802604) (lf 65426915254343) (lf 65426915254343)) (lf 25502253116)) (node (node (lf 10671480971) (lf 900815593455288348) (lf 10671480971) (lf 10671480971)) (node (lf 1548467) (lf 1130511269750145062) (lf 1548467) (lf 1548467)) (lf 1843421) (lf 3350935)) (node (node (lf 100615582834835) (lf 109963377180726) (lf 100615582834835) (lf 100615582834835)) (node (lf 56630687899719) (lf 140754334629998) (lf 56630687899719) (lf 56630687899719)) (lf 16443613413) (lf 3391869)) (node (node (lf 1288063580369010702) (lf 900825490804768822) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 14832771213) (lf 17181081620) (lf 14832771213) (lf 14832771213)) (lf 7986913395) (lf 14228676692))) (node (node (node (lf 1543626759) (lf 810743600639279128) (lf 1543626759) (lf 1543626759)) (node (lf 101716973625493) (lf 1130538756333289492) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 1153052357631524902) (lf 118211661586583) (lf 118211661586583)) (lf 3227907)) (node (node (lf 663561) (lf 11544018974) (lf 663561) (lf 663561)) (node (lf 499765) (lf 1130531062167699512) (lf 499765) (lf 499765)) (lf 193520556769360) (lf 3375445)) (node (node (lf 7895918115861830975622) (lf 117659422523478) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 57729259987013) (lf 114358336749576) (lf 57729259987013) (lf 57729259987013)) (lf 7986798631) (lf 819738699561877528)) (node (node (lf 1315106070263537698) (lf 698136016694919176) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 14966907023) (lf 1153035863883120662) (lf 14966907023) (lf 14966907023)) (lf 16443416757) (lf 13087801518))) (node (node (node (lf 7305658333200028598407) (lf 963875883574804504) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93694038668630720082395158) (lf 13153894427) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287332425) (lf 1153055658179723332) (lf 53332287332425) (lf 53332287332425)) (lf 3326231)) (node (node (lf 86321931657363) (lf 963865988372807710) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819292335) (lf 972886377069330459) (lf 12819292335) (lf 12819292335)) (lf 843877) (lf 3375457)) (node (node (lf 10330573028832560988180) (lf 1008916279237279816) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 57730333745161) (lf 8560226073697495678984) (lf 57730333745161) (lf 57730333745161)) (lf 7449976939) (lf 105563585798172)) (node (node (lf 127005875364007) (lf 1130517864806744072) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839167571) (lf 114361557975096) (lf 5839167571) (lf 5839167571)) (lf 16577781975) (lf 1144014369366499382)))) (node (node (node (node (lf 1597579) (lf 1008923977362178134) (lf 1597579) (lf 1597579)) (node (lf 1062952877763674252) (lf 1130538755796418572) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134704738771141) (lf 134154378182736) (lf 134704738771141) (lf 134704738771141)) (lf 17248887001)) (node (node (lf 95118293049483) (lf 116558702215196) (lf 95118293049483) (lf 95118293049483)) (node (lf 12953526455) (lf 2097179) (lf 12953526455) (lf 12953526455)) (lf 190221015138330) (lf 3309863)) (node (node (lf 7822230220957683957892) (lf 1573038) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11953940559313576148996) (lf 1130534362850115672) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7852597349) (lf 3277173)) (node (node (lf 1269899) (lf 963886880167477332) (lf 1269899) (lf 1269899)) (node (lf 128107132035209) (lf 135249460641806) (lf 128107132035209) (lf 128107132035209)) (lf 17114718383) (lf 900806791725080606))) (node (node (node (lf 13221568645) (lf 12886147096) (lf 13221568645) (lf 13221568645)) (node (lf 16308953267) (lf 10403086356) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 17181868148) (lf 65426780905495) (lf 65426780905495)) (lf 210015244697662)) (node (node (lf 11745222791) (lf 7379508363183486566428) (lf 11745222791) (lf 11745222791)) (node (lf 1564851) (lf 1130517866820010022) (lf 1564851) (lf 1564851)) (lf 1810589) (lf 3260741)) (node (node (lf 118208171548823) (lf 14362869846) (lf 118208171548823) (lf 118208171548823)) (node (lf 12027736542807803314182) (lf 9076428662987640897544) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16443547813) (lf 3539325)) (node (node (lf 999903581552459926) (lf 7896107283534492270646) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15906414733) (lf 108861718052886) (lf 15906414733) (lf 15906414733)) (lf 16309182643) (lf 11678351395))) (node (node (node (lf 4764917767) (lf 954858788715397144) (lf 4764917767) (lf 4764917767)) (node (lf 6936804533563976614036) (lf 1130511268676403222) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8191327264458147414166) (lf 1153030368606601272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3350935)) (node (node (lf 14161191059) (lf 123155906297886) (lf 14161191059) (lf 14161191059)) (node (lf 12953559197) (lf 891820488761327684) (lf 12953559197) (lf 12953559197)) (lf 123710025179345) (lf 3408215)) (node (node (lf 7896026205551422750854) (lf 954862088592457780) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 44535120453641) (lf 17180983304) (lf 44535120453641) (lf 44535120453641)) (lf 15638257863) (lf 963853888912908312)) (node (node (lf 125906229502117) (lf 1130485978969063432) (lf 125906229502117) (lf 125906229502117)) (node (lf 130855843971214) (lf 101166076067876) (lf 130855843971214) (lf 130855843971214)) (lf 69826975260759) (lf 139651064381566))) (node (node (node (lf 110511187370119) (lf 9371846792941266337816) (lf 110511187370119) (lf 110511187370119)) (node (lf 100617327796375) (lf 13288824902) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691760790363645214744) (lf 1153040265150922822) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3391773)) (node (node (lf 117108525670547) (lf 7896017198347805163550) (lf 117108525670547) (lf 117108525670547)) (node (lf 17114325167) (lf 1130534361642156102) (lf 17114325167) (lf 17114325167)) (lf 106994141370981130044981282) (lf 3490145)) (node (node (lf 101715094462601) (lf 819754099905314868) (lf 101715094462601) (lf 101715094462601)) (node (lf 119310502125765) (lf 1153055654153191432) (lf 119310502125765) (lf 119310502125765)) (lf 1126030764565946538) (lf 954848888547205148)) (node (node (lf 1035923583015338118) (lf 1130531058946473992) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295916691) (lf 135252279214136) (lf 14295916691) (lf 14295916691)) (lf 9372058511608756486326) (lf 116561320345684))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954873085252239432) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 1130537656016338952) (lf 11745468587) (lf 11745468587)) (node (lf 64327403610181) (lf 127556503011396) (lf 64327403610181) (lf 64327403610181)) (lf 17249001705)) (node (node (lf 900803497552822404) (lf 783713207050289180) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9076653869361651925142) (lf 14496784472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384969) (lf 1153049061915164752) (lf 14564384969) (lf 14564384969)) (lf 3408159)) (node (node (lf 99516071190661) (lf 963875883977457694) (lf 99516071190661) (lf 99516071190661)) (node (lf 140750441922744) (lf 140754334302278) (lf 140750441922744) (lf 140750441922744)) (lf 1876131) (lf 3260771)) (node (node (lf 119309428007049) (lf 900819992709759030) (lf 119309428007049) (lf 119309428007049)) (node (lf 128107668906183) (lf 108861046964236) (lf 128107668906183) (lf 128107668906183)) (lf 15906676909) (lf 1008913529384468508))) (node (node (node (lf 2483101701) (lf 6715317487938654404632) (lf 2483101701) (lf 2483101701)) (node (lf 131404458745999) (lf 1130493675953225742) (lf 131404458745999) (lf 131404458745999)) (node (lf 9003002018649834406084) (lf 130856380121176) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1108019664322756792)) (node (node (lf 11610988677) (lf 105564660269084) (lf 11610988677) (lf 11610988677)) (node (lf 12953526425) (lf 1130504672546062372) (lf 12953526425) (lf 12953526425)) (lf 1827027) (lf 3424567)) (node (node (lf 47830836387863) (lf 17047076990) (lf 47830836387863) (lf 47830836387863)) (node (lf 13490495621) (lf 1130533264412213352) (lf 13490495621) (lf 13490495621)) (lf 7852564549) (lf 3277175)) (node (node (lf 846763051944411276) (lf 954868686199095348) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8560262138234951729288) (lf 101165002326036) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7449944145) (lf 1144001175226966046))) (node (node (node (lf 13221666949) (lf 810742501127651352) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864357) (lf 1130511268542185492) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415315) (lf 1153040262869221412) (lf 135804250415315) (lf 135804250415315)) (lf 9408965512754617893054)) (node (node (lf 5435940877) (lf 900825489059938332) (lf 5435940877) (lf 5435940877)) (node (lf 1466523) (lf 1130537658029604902) (lf 1466523) (lf 1466523)) (lf 17114587351) (lf 3260743)) (node (node (lf 118208171532435) (lf 139651399532616) (lf 118208171532435) (lf 118208171532435)) (node (lf 118210990497927) (lf 82472499068936) (lf 118210990497927) (lf 118210990497927)) (lf 7986815079) (lf 3506559)) (node (node (lf 352291) (lf 963886881375436884) (lf 352291) (lf 352291)) (node (lf 129757137633420) (lf 135249997512726) (lf 129757137633420) (lf 129757137633420)) (lf 7852564533) (lf 117659287601219))) (node (node (node (lf 13355786375) (lf 9371756720948718764056) (lf 13355786375) (lf 13355786375)) (node (lf 9002857885867424645268) (lf 1130537656955863062) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 1153052358839484472) (lf 1777753) (lf 1777753)) (lf 3178761)) (node (node (lf 29139004465171) (lf 954857689606422558) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228309023) (lf 1130531062973005892) (lf 4228309023) (lf 4228309023)) (lf 141302345474257) (lf 3293529)) (node (node (lf 31337759301641) (lf 1144014372453990454) (lf 31337759301641) (lf 31337759301641)) (node (lf 57729796874309) (lf 7305793433487435923464) (lf 57729796874309) (lf 57729796874309)) (lf 16577781927) (lf 878288799225069596)) (node (node (lf 1026919682161262724) (lf 1130494775062216712) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6510223433) (lf 107763280150566) (lf 6510223433) (lf 6510223433)) (lf 13798732086115580952630) (lf 1008913530995081268)))) (node (node (node (node (lf 1597573) (lf 1144024269602144328) (lf 1597573) (lf 1597573)) (node (lf 15772016811) (lf 140754333794312) (lf 15772016811) (lf 15772016811)) (node (lf 12544308436063486623812) (lf 118760544075846) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16577798329)) (node (node (lf 5033287691) (lf 7379409283991684235292) (lf 5033287691) (lf 5033287691)) (node (lf 31339772813337) (lf 15838961772) (lf 31339772813337) (lf 31339772813337)) (lf 14564368585) (lf 3178789)) (node (node (lf 117108525670533) (lf 12215222326) (lf 117108525670533) (lf 117108525670533)) (node (lf 614467) (lf 1130533262801600592) (lf 614467) (lf 614467)) (lf 1892515) (lf 3211625)) (node (node (lf 972878684850667656) (lf 109964049104968) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 128107132035269) (lf 135249326424076) (lf 128107132035269) (lf 128107132035269)) (lf 1648386740300103782) (lf 13087522846))) (node (node (node (lf 4630618117) (lf 9371648634557661675544) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959233624260750) (lf 936833944174329870) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002017000365523092) (lf 135255500439656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056435)) (node (node (lf 2080497675) (lf 1144008873822109724) (lf 2080497675) (lf 2080497675)) (node (lf 516123) (lf 1130537657895387172) (lf 516123) (lf 516123)) (lf 1728667) (lf 3277113)) (node (node (lf 84023517546404981246148614) (lf 116560312827956) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 15369543813) (lf 1130537662727225452) (lf 15369543813) (lf 15369543813)) (lf 16443580645) (lf 3187075)) (node (node (lf 8117414155484147122316) (lf 7896107282434980642868) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15906513093) (lf 118757188632596) (lf 15906513093) (lf 15906513093)) (lf 893033) (lf 1597632))) (node (node (node (lf 1543577607) (lf 954857689203769368) (lf 1543577607) (lf 1543577607)) (node (lf 101716973740197) (lf 1130522263658627092) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 1153035864956862502) (lf 135804250415303) (lf 135804250415303)) (lf 17248821441)) (node (node (lf 106505) (lf 7822320292945868685340) (lf 106505) (lf 106505)) (node (lf 2056347) (lf 936849887965347896) (lf 2056347) (lf 2056347)) (lf 17114587295) (lf 3244363)) (node (node (lf 118209782210711) (lf 12886327468) (lf 118209782210711) (lf 118209782210711)) (node (lf 1646665) (lf 101164197019656) (lf 1646665) (lf 1646665)) (lf 7449927751) (lf 95667712450584)) (node (node (lf 1400995) (lf 1144031965982212182) (lf 1400995) (lf 1400995)) (node (lf 16040845521) (lf 8560172038198548529174) (lf 16040845521) (lf 16040845521)) (lf 16443662517) (lf 107214598946870))) (node (node (node (lf 11208417415) (lf 9371765728147973521432) (lf 11208417415) (lf 11208417415)) (node (lf 65424767508503) (lf 16845684774) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348809) (lf 8560226106682844512324) (lf 53332287348809) (lf 53332287348809)) (lf 3277077)) (node (node (lf 46732801155093) (lf 105564794503198) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953575599) (lf 1107993268392067099) (lf 12953575599) (lf 12953575599)) (lf 1153045214564942032) (lf 3490139)) (node (node (lf 48932092846101) (lf 123158188621920) (lf 48932092846101) (lf 48932092846101)) (node (lf 57729259970569) (lf 7674737322161552801800) (lf 57729259970569) (lf 57729259970569)) (lf 15638257865) (lf 107214061928476)) (node (node (lf 1324114368157466630) (lf 1130511267736879112) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1843409) (lf 17181229094) (lf 1843409) (lf 1843409)) (lf 17114783975) (lf 954863182198366262)))) (node (node (node (node (lf 1597575) (lf 1008922877850550356) (lf 1597575) (lf 1597575)) (node (lf 846771849111306380) (lf 936833944040112140) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311307530437) (lf 17181491270) (lf 119311307530437) (lf 119311307530437)) (lf 17248985273)) (node (node (lf 1155085) (lf 11678220316) (lf 1155085) (lf 1155085)) (node (lf 101717107974297) (lf 16846323828) (lf 101717107974297) (lf 101717107974297)) (lf 15101272217) (lf 3326245)) (node (node (lf 7822122132367603810436) (lf 17047060606) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1728707) (lf 140751448268880) (lf 1728707) (lf 1728707)) (lf 1990851) (lf 3285391)) (node (node (lf 1286299) (lf 139650863054974) (lf 1286299) (lf 1286299)) (node (lf 128106595131529) (lf 90169483231246) (lf 128106595131529) (lf 128106595131529)) (lf 17114718439) (lf 819741998096760862))) (node (node (node (lf 9463472261) (lf 7822131139562495524888) (lf 9463472261) (lf 9463472261)) (node (lf 12148170899) (lf 1130534357884059662) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 135255903092846) (lf 48934106488855) (lf 48934106488855)) (lf 208914994790460)) (node (node (lf 11745222795) (lf 954858788983832604) (lf 11745222795) (lf 11745222795)) (node (lf 1548459) (lf 891803996086911014) (lf 1548459) (lf 1548459)) (lf 15101304989) (lf 3547567)) (node (node (lf 118207768879251) (lf 117659958689846) (lf 118207768879251) (lf 118207768879251)) (node (lf 56630687883271) (lf 1130538762775740532) (lf 56630687883271) (lf 56630687883271)) (lf 15906676933) (lf 3416479)) (node (node (lf 10551816850382935736334) (lf 954868686333313078) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 15906513037) (lf 7674674278363839266836) (lf 15906513037) (lf 15906513037)) (lf 16577896691) (lf 15033172035))) (node (node (node (lf 2617368583) (lf 819750799894036504) (lf 2617368583) (lf 2617368583)) (node (lf 134702591025317) (lf 10403102742) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164759) (lf 7674728341350577111096) (lf 135804116164759) (lf 135804116164759)) (lf 3260675)) (node (node (lf 1543675923) (lf 11678236702) (lf 1543675923) (lf 1543675923)) (node (lf 499741) (lf 1130537659237564472) (lf 499741) (lf 499741)) (lf 23623114840) (lf 3391829)) (node (node (lf 7896026205551489900690) (lf 139649655079038) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 40136939708425) (lf 118756383326216) (lf 40136939708425) (lf 40136939708425)) (lf 6912794663) (lf 105563317362712)) (node (node (lf 1315106069256880132) (lf 1130481580922486792) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16040648847) (lf 1153040261929697302) (lf 16040648847) (lf 16040648847)) (lf 134705544077493) (lf 109964250431560))) (node (node (node (lf 1122313) (lf 1008911879848591384) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855638) (lf 13154607172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287332377) (lf 7969930297422576746566) (lf 53332287332377) (lf 53332287332377)) (lf 3408153)) (node (node (lf 99516071190675) (lf 1144009973467955230) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819292319) (lf 1130522267014070342) (lf 12819292319) (lf 12819292319)) (lf 942181) (lf 3408225)) (node (node (lf 10330573028832560988168) (lf 1144024268058640456) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 99135754527527676485877828) (lf 1153035862943596552) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7315742795) (lf 107215269888028)) (node (node (lf 127005338427527) (lf 972862740790706184) (lf 127005338427527) (lf 127005338427527)) (node (lf 102158438002440724053245970) (lf 118759604551736) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577781943) (lf 109964048269379)))) (node (node (node (node (lf 1597587) (lf 1144031961552699459) (lf 1597587) (lf 1597587)) (node (lf 8707709974640019669132) (lf 140754333827084) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311307415701) (lf 135253889826896) (lf 119311307415701) (lf 119311307415701)) (lf 17248886969)) (node (node (lf 10537246859) (lf 123155772080156) (lf 10537246859) (lf 10537246859)) (node (lf 12416639129) (lf 2097307) (lf 12416639129) (lf 12416639129)) (lf 1827037) (lf 3326247)) (node (node (lf 7822230220957885309060) (lf 13423198280) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 97926681115941660810297348) (lf 1130537661385048152) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7047258181) (lf 3342709)) (node (node (lf 1286173) (lf 1144030865262624852) (lf 1286173) (lf 1286173)) (node (lf 128107668906121) (lf 17181032462) (lf 128107668906121) (lf 128107668906121)) (lf 1144045712696983726) (lf 900827138461597726))) (node (node (node (lf 10000375941) (lf 109961363914776) (lf 10000375941) (lf 10000375941)) (node (lf 8929043885775664726162) (lf 16845537300) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104419557713788998) (lf 17181884534) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 210015244632126)) (node (node (lf 11745353871) (lf 9371756723147742019612) (lf 11745353871) (lf 11745353871)) (node (lf 1564843) (lf 1130522264866586662) (lf 1564843) (lf 1564843)) (lf 1843423) (lf 3293509)) (node (node (lf 100615582834823) (lf 15033958496) (lf 100615582834823) (lf 100615582834823)) (node (lf 98531217821732469624815622) (lf 78074452492296) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15369543845) (lf 3359103)) (node (node (lf 999903581552459918) (lf 9371909859828724056118) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 129757137731780) (lf 114359276273686) (lf 129757137731780) (lf 129757137731780)) (lf 9224480056519836713138) (lf 12886310979))) (node (node (node (lf 4765048839) (lf 963865987970154520) (lf 4765048839) (lf 4765048839)) (node (lf 9002857885867424759972) (lf 1130512368188047382) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571222) (lf 8560226100085774745656) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3416479)) (node (node (lf 12013723795) (lf 95669055635486) (lf 12013723795) (lf 12013723795)) (node (lf 12685058221) (lf 1130512371275055172) (lf 12685058221) (lf 12685058221)) (lf 141302345490649) (lf 3424599)) (node (node (lf 1253401) (lf 1144013272942362676) (lf 1253401) (lf 1253401)) (node (lf 57730333745223) (lf 1153011673687425032) (lf 57730333745223) (lf 57730333745223)) (lf 15638257831) (lf 1008889885857701912)) (node (node (lf 125905692565637) (lf 10402988040) (lf 125905692565637) (lf 125905692565637)) (node (lf 130856783577230) (lf 107763145932836) (lf 130856783577230) (lf 130856783577230)) (lf 69826975260727) (lf 105565196410932))) (node (node (node (lf 110511187370117) (lf 9371900836136794882072) (lf 110511187370117) (lf 110511187370117)) (node (lf 105015642742935) (lf 16845946950) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441764553) (lf 1153049061244076102) (lf 119311441764553) (lf 119311441764553)) (lf 3440925)) (node (node (lf 117110136283283) (lf 864791194616905758) (lf 117110136283283) (lf 117110136283283)) (node (lf 17114325151) (lf 1130537660177088582) (lf 17114325151) (lf 17114325151)) (lf 1892581) (lf 3514795)) (node (node (lf 119307280507017) (lf 105565197287476) (lf 119307280507017) (lf 119307280507017)) (node (lf 128106595147973) (lf 78074720927756) (lf 128106595147973) (lf 128106595147973)) (lf 1941613) (lf 954870333855924252)) (node (node (lf 1035927981061849222) (lf 1130533257969762312) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16309215443) (lf 17181376568) (lf 16309215443) (lf 16309215443)) (lf 17249001717) (lf 117660629778499))))))
set_option maxRecDepth 524288 in
private def p21760 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x62a371c5551aa216d42f28db70d3d1aee2fc8288886305e4043442d885a128421844f7881200cc23e86e30dce1cc437986bb0e520c7c27b85e49b5f36bc34f4dbf8072021a6b2c5f908c10cc618983308e5f12ec0d446718d761cc402f8d6489f300cc20480d7063e04bc35c872f0ce113d627c84f51b7b09ac0f84d51838a35426cac55d062a0e1c6ca450f8a1a143c01043bb877612c26ddc0531b5936e61bf85729b6f1ad439541ff839a07fa6b2c6c51ac135462aa8d6484f709ec0ff4d0382f6340a1c9c3130725083e10782d08bcf354435d45e38bce13ec2f14db580521cd21c9c047072536ce0e2855703e136c62af8cf887270e4c1984daf8d6a1b2c6b04dad861a154c21a833e9b570bfc26781a09b1f09ac12486991b1d36a620f81168a2314442cf444d889a11242584da78ada369669b870c8e6b0c2c2938407063d118e18a83810e69118623084a708c5368e1fc845e8b6f16dc29d85189b43102418f4d3f8a76107469f4ca1862632826cfc2731b1d36762a9843d067d366e6c080530e26366603d866b8de619aa698c17f1a610a2e2b2806706990a2614482bd051534ae0e18d2a9b1f07146c74d978a2e142c6cac4510699364e006800902a5364600481549b1f152c02d81f08ce71c5c3394d8d873e0222133c5f10be6055a131c267056a098a6c5c19505d618f434581b29b1313141a1845a999f01cc6674cd7827a132422f415b85fa335a0abc15b0026055a6c3c1cb0082078a6c2cd85175e2fdc0b18bc09b0b36145d3816b174136160b781651771360e06c8114994b006404f8ca49b0315242b641e98a7e07a26bfc41b096135f605a80209af70bd41414d7981b20552280c4ff0a02167a329c4a907b5075e2a5805f0ada194c386402d838600b40eb4d7781b2046a6bac091018135ce26284b09967066465984b09ae303f46b542018ace080266fc2ef19bd13ce25f83d889e313cc24f84f09adf09dc6b6c7450d4f1cb43534d6b8976323a0dfc2fb037d06b60cb81ac9ad3130c2754d6787f616fa38dc7310e3508260e782090041359613681f08d870bbc18046538ca61b0c19e4d63802a14626b0c557067b0c3419e4d5f861a017c19f471d8e2e1c726aec23505a1356e0bf8d1a9ab307342b185189aaf038422484029aab12fc1ed4d5380c2024a59ec0d301aa2cf2348c6911aa31cc43344d4f993e1c32333c6c30e5e199a6a6c37306b627ca6a5c2070451352656b824514a5351e03083da9a8b103c6a1c7390db31cb436c4d418b3a03041ed4d3f86260e5439ac03d0661197e39a865f1a7b1bdc26b431d86160c7269dc5471a730c3419c4d378e5e1b0a69ac26d126934ce0e181d69a63018c0414d2f80c2019c1ed45b98c5e16e2696c4bf09d516e62dc84b09a570914290803103b134a628f836b0ad9349e0e2805b04d607bc34cc2910d321cbc3554093840e024c0604d259a4a034c0628b989a4b2dfc0668b889a47036408b4d21827a13240e04d1f899e0bfc3224ca385ee328a68ec4b906460f02184c62d098e17ec3214307832a0b9c09281b2837b0bcc31685e90c96190a0d0c1990379047e0c984d70816068208cc119001a047a12bc1cb007614f412b81e681170c2415983068113022c00480889a37018c0444d1989b2345e31f8d158e7e1bd2689c6f90cf31cb433c4d1185fa191a687c5330ae5343629081d69a1707340fe4cf9839a33e2684c1cd0ad207f267cc27903fd1086143845f046a0fe408e4419883210842584003839a157c0fe40018006000467c4d07846a0a12682c04702351b9667d86ac8cb31964372847c9a0703640ac46478c5a191a357c7170d5d07e60e681f89a030c4c0e58049004133fe1fc84b099fb12e425843c9879211542584a35946e28d425846bf8de61afa67dc7310d21036e06d82d08d2f011412d811a8cbb197434b4095833a025267cc51f0ada330c18f4cf78e2e1b9267ac5610ad208aa672c4b507de0f02380c3cd079608b2332c68d09b21994380468599ca1a12679c58b045933c637a84d899df18b410085630ace191a676c56703fd33ae0e6820081bf037c0a94ce981b2054a673c2e3035533963a086f499c7043c07e802099c303e4084802099bf081c11641ab897606aa66ec4b90851336e1e983d71819336636f84d8837f13340cc80bf037d332e0cb8cca99af18b4265859d0c8933560e68569040133260cb8cc899a703cc35e866f8e2e19ba668c7310d75333e2b481fe999b1bd436dc7410db51b8633e86f68dbf325c37b46618cc21b7a354c6e10dfe1aa2665c4bd19930b740d64cc78d7e1bcc34a4cb585b632d2662c47d0d761cc43714681897a1a02661c6bb0e621c3a660c57b0b1132fe103822a8cc7198c39d4cbd812e15fc65a490185d62402089c113065a10c265dc2db0601324e1508c92997302940d64cb7839e07441684cb5840e087233ec7370cf932ce07081bc99630c5c258444387ea110a657c0e50b8210aa656c2351957081c16f82d09953064c0d04ca785c2040c6474ca5835a06a4170811a9947066409d81bc994314ec1984c9f8e5e1a6264ec0d90041326e0cc81be99330fe42154c978e6e1cd264ac7410d091a2e3a386ff0d151cfe3a0873e99270b641804c9185be0862340c19701520b8c0d646638cc61a020d5c197020a06aa647c1970355) (ReplayFast.packedGroup 6 0x39de02281e29ceb04842ed82869ce712dc0d6466780a20d842ab807b0cce0cfa016c52b005939c60bc8d78998b05bc2048033198a0c7a737c53300760792736cd510716050c0434d5187163542372ce51048e1b92735c0351ca2331c39a4c9d80d23272734c55703dd380e0358e028bcf00a40b885e70e6937de2068df68e1701ac3854e678a9615b2732c37d0661398e2ac85729b7314c46dc4e578a7e395a0ecc69103b139560228e549bbf14ac6ef4e618992326a12dc0450a7a096c0f34e5f8dba10fa6fac37d1be93976012816d0e09396e290802c9cb311441be87069caf0124198444b88961114258466f8cde0762212c047084915462a881ee9cab14cc729c25503cd39461238e508c6f1cf431b4e518a520762727c24512593936295831c9c9708d414346e58dca0a42337c66f01e53926019824503b1391e1cf803b1a61391602d826b1ba5390e1aa805d1b4d390636c86d09c7f14f40f34e35806a0d5471a81d89c7b08d417a82869c77127c22f4e39826e038a71bc03b00ca389a71accfb0e1e36026b9c3f91ae538ce01a852b1c5e0914718c6c10cba0762717c409063d38b66ff868e9c530dac7144e2b82f20202714c52b1a66331c18f4e278abe14cc712c1ff1a16079c65681e49c4714fc0f34e21857e08721c8c03d0722021270fc53f03c9196635e84370cb21b1a70ec06302fa020270dc0670716021270cc4cd034119be33786929c2f00f41cb8084926f0a34144826b126d385603080809c27040c708c2e1097a323a6efc035063e07642028dde8e2f155c02f8716863700cc18d4e03844a158c675470b844a1c2a6e6ce031a711af602e8dcc8bcb16d439a85e50dda1af2704c29b06012e5e7048b969c1f135c35086f69c1b08d412e4e0b81c60082704c0cd17c1381e17883049c0b0be41684e0399ee1b1a6dec05b1b79380626886509bff34dc6b04da78a920cf428f8da69bfb133c64d4dfb8a3e15b26fcc51d0ad937de293831e9beb107c1984df385ba323a6f8c2f1037136be1358dae9bdf00dc0424dcb80ca02126cec4bd0351366e1358934994314dc1e24425884a32826a8c06709f1343601e808495532aa455584b0837713340dd4cef8a5a15ca65cc0570a9607ba3a0c56106990c6e204831a8e33016438c47178e2e358239bc4a707b51cb62618c9a8e4f09a42fe4725896e06a238ccd610aae1c5e365869f03dd1c2e2b18d0a8e13133417f8c9a800f19bc00347078ad20d3227cc55d069905960b284f88e0b0d8c6cd46ff8a96354237ec1cd19dd1bce1af8dca8ceb09b433a46f180a207ba27ac05b09e916de18985b68ddf0c346ce41c383863432089c4b9022506d60ca81b48d6f12f465c41d5838607520ecc1c303b1068e0c981a286370c2c18d432186160c820dbc195036d06ce0ca81b2836306540d841ed838a07b219fc30d067d0d0618683408d1b1adc34646838d6e1a0a359c6ff0d651ad637f86fc8cdb1ad433646578de6195a32dc6f30cb51b2637986c88d9b1c6436646a38e5a1a8a350c7370d410ac639b82b08d9f1d0436746a58e821a921fbc71707ed1bb638b872687571c941d544fd8e1613f2375c70909f91ba638384fc8da71c1427e449d8de21272368c6ed09391b3e374849c8d671bbc24e46a18dd612721fbc6d307ed0eae36783aa8caf1b441d542b18d660ac2102c6a10409001e32b80068cab1954003465b8cb6001a397c1970e5d35a625b8d689b2f01c46cb4d8d830e36326d9c05f1b650a2e18a828a9b770d846dd41e9839607a26b3c62f1acd37b6292802c9aaf0c5c6ab4d6180be3582690c1991a4137ae1778cba99f301bc67c4de98abe343a071c19b01c516fe31785be8c8318b432046438c5a190a322c62d0c8907ee0e681fa834f065c0d341a9832e06a20d7c197035d079e0e581e683cb072c0f2457d8c6215f21a6c315069908fe0e8823e88070c5c20141e38396078a0ddc199037507060cc81c0837306640dc4de785ae18ca676c06f19d936fe2658dbe8e0715943814db180de36c2184c2f90611347e3168d1e99ab01cc66a4de5858a0afc14241fd804214340fe43398a920c346d383389bc704cc0104ddd86d637726a7c56b0c4d346e0be8086844305f468d41f18a9607146a781f08437086c15b82209b430dac6d04de187120c54227828a995b0bd46564ddf8482046a13dc06504f51a7e35a869e9bb7061401c8dda872b00f41ca8d309a23131c6884ddd806634a46618da09bb701940434d519aa2353e6a7856c99db07341408cec937b09bc21e89bc994b12f4652427b839a09ea6ecc6f70daf1cdc36b4da18616147c6d04dd7886a250a6e6c30d1b99375626584b09aff108c6bf431f86160c7a6e9c1c503e136f60e2854b1b79080603781cd050208026e8c5490679333e0e68cce9b9f02dc0104dcd886e0cfa667c279199d372e28e8d8084f7159c13d4dbf8b3a34422f3c5e700f536560c18dbe8e6301c46ca43d587aa12c2381c31500e211641a646e3897210aa33ac0510dc500162a685750bca1c8439587310d6a1c0c33a84fd000a04ba6e4c26d0d32354238ac7250e290e4e298841f07251ac63a086b1056107be0e281ee9b8f02a408b4dc58d6a19d26e1c66d0d6a1b2c19dc30d067513de185816f09ed37060c28dbe9b5f017c6d78db29b6f073466746e78916)) (q (ReplayFast.packedGroup 6 0x2a3c0e1850f075e3c72287ca3503872a3c0e18387876e141a0e1c387038629f21c3c387062a280428789d5145d143e0368a2e8387141c0e18a8f0a0e0edc287850706662a3c026852d095615ec2c483b7042a2b3c1ed8b0901aa2aec5028a6a961306740cc822500d60302517c0d5145d2b3e06a8be0956f005c6b14a91863a331c6994a4b959e05b46cc8694870f0024011838715222a3c0268009004614b42bd80a70b110e1e026855d151e2adc51a804d0012008c020803f00862a3c1c380d51496187c58b4acf8a563922525cae114962f845678e3316110e1e2ae838719dd2ade1c18cee946b01341a7855d19de2a3a026ca8f0a0e0134545837306de29aa515c1cb00820082026ca8b0b66013451a80c9145528d61eb83cb145f03245174a2b8b5212ac25284af162228d20e1c1c3151d01362838a8f198201340e1c029077a29da026ca8f032e067402680d5076e02ac51582150d82070c5f04a2b944629aa026ca8f001201346688a230b6629aa026c04d0d8a374453e404d833a06640298051009a2adc51582250181070e32e81c29983141c548ca8f09560edc1ec4a6b876e0ef45704a238a3e0c72378c5570de1286e66c8634942f1b7c31a471587da0f6a0f2c04103c9163e38a858e93b3011c4ec41e58a7208540f24a13892a13aa508c009006e008a27bc19b033a13da28ac19b033a144c28a8020941b12ac697466f8a52092c3374a098c46098219ec357067928163388e4c9403066c0ce81cd00e600824fdc197094a06740558043077d27de12a842a93db0b5c31a49e980e634224ecc19b032e36a2079c28304d6246a003c00701e5274e37a84d4933b17c422d466782d210dc33345078046284c06280cf144601844ef40239dee27641d78022805b00d401644f78a0a141c010402385960ae401181cb042e1ea2011c2b9059613dc4ce803b042e00e401189ed13d227645358a1314ee28f472d86950d7e3684543839b12223c141e585a9152126760cd819d004214144ce89d303cd27c67828a7693a713dc16089d30101267616582b9042e26724f6ca8b13d3276427b8ef7059612ac160852d073a15cc2ac855f0aba08ac77d83e093c70e2c2b949d985960ae478d82171dee276428385150b11276627b84a50782066c0ce8313007a00824eac2cb058206740cc80c107ae08aa4e9cc930f5d26760cd819d0f521eac010450f86663c5a27bc4f7033612940ce89d30a1e3c644f1450f8a1e13dc25583d905720b2c0e982171dee284427b899d0a5a33024e9c4f7142d267650b89fa8a1f28442878a8a8bcb0da4016c5e50059143e27b84a50a1e0f022f2ccc71c99143e2ae8db889ef28445458a1b1dee0b2c15c852d1e12085c78189d30a1e3c7c4f88a010a9e06740cd8d0113da00bc16582c10ae60e6406289f713aa3bec11581ff04d213dc5048607141913de2b9834f086a1794502861b04b627a427b89d88a1f06740cd8d0105960b042af855d0ab6143c1158045133a1874506499d93b228244f889ed0956129425789f708b610a4204843513393c7e1c185729e3b29dc1ab8a7c9e133bdc29685890a123c22780c29904c1286e77b857b14363c0429685889e0328445454a1b94222a2c2ac8ef705720b2c10b85391e1128464ef85a91e3a286c7808a109e3b033c4ef4f1b833612940ce8f199a020f0250bc0d5019e285a508c0c9019e284278bc4ab07b13c560238d829e27014c19f4f118af635620aac19b033211440aa4f0f8a8e15b2786c0531e1705c403d450f833606742874f0987da15ca783c55f0ae53bfe122818184da24a20aec19b05820b1c0cc815502ba06041424ef79dee3c0c77f89de9e0b29f41aa8a8a9e07033c5094f0181aa0f4c50b4eff894a3bfa535c03b14d52c461e68b109dff00f41e34efd889e0a1a0fec1cd03f93bee0ce819901813be61e983c49def0ae4165821d0336067477b87a900413bde2528313078d053e26485f9029e117a77ac1cf039a08a2779c4bb012212c415d81ac9de3051c0a680209ddf064c3504eed86260efa775c2f70992053c0d04ee9899204f40d04ee78dc21362772c0a5035d3b8e0da8ee18d0a135a76fc73f192a0bac75f81b50b1602b41f04edd898a0f8276dc3f9098a0d0c23f8d8908ba31be2ed81211b152dd66378b7506ae31e276cc3f508da104a76bc5f305f23b5626586429da713141a583e09da30bf4767c5f1098e190a766c4c5026e122c22f472f820a1cba765c5f11b7d3b2608284289d8f05040c74ec58e8a18f2761c56703f53b061f784ea9d6b0a9c75a4eb380d607e239cceb30e713afe175863e9d33039474c4ebd85de324a288c50b0a2116ee2dd84029d7709e40378ce899e702b46794eb985460c0a6b5c2dd1ad53ade325815a9d6b0b741814eb38db2104a6bdc1f31af538261768e089d630b542e486329d5f08d41304ead8a6e0cc2755c6b30e7535b613b8d6d0c793aa625b8e909d4f042c2154ea58ac607ea751c3fd01c53a8615383009d3f0a9c1814e9d8a72079a73fc2db1cfd3a6e1fc845c9d3317041304e97854e022a74ac10b04c13a4e03580209d2312fc2764e8f85e6192c1824e8d8986328a745c2ed053a0c0a744c0eb19513a1e16282189d0b04446474e838d661d1a740c6d9081d39fe17783049cfb178431e4e7b8c9e39e624684b309d9) (q (ReplayFast.packedGroup 6 0xb7c1278f9886070bc41814995932a2494177893e9e7b0ffc2f585cf1e7926564ca893e9ec30bac7b08ebe9f3f2fbc1368bfe9f3b16746df85671e693e6e245846096df0d545b7499585462652345c2eb0d1526566f589949f1708d414149959f1626527ccc21105a13e5e2668f95834201a464d4f8b85463e2a7c9c0e31f23129c0d04f8f806e02027c6cd7d0371024e0498d7504393e1e1a18f869f170b7c18089949f1300dc0414f87898a0f620d7c4bb035d2a4600580c08c8b132c5678a910c893e161758e7d025a3d827c1cc25184e1684611425184a20b42099c4cd034204cc64d4f81846a17cc1424f5785ae3d5a7bfc037042d3df603480928d17081c1148cbf015a162c34581b495bb077456e46778dae19da7bdc06503fd1a2e3458ebe996f0bf465b4f798be62c427bbc12504ed3ace09081a09d4b3a9466a8eb31db93b0e05484bd07891cde39b845c83f33b0c66a81f900de11827b6c2351ea232b43178f6c9eeb02245ae4f738bf6191a7b8cd7d19353dbe70183d89edb08d465682f50c6207d27b5c4c50e0d3da62ea810b04c532de2cc8593196d04ce0998d7c9e470f1c7918e568afb16442be4f6786860e8a37ec2ff099e1bf27b2c06100d206227b1cdb708c13d8634581b29ceb36e473a81b29ebf12841e34f3983a23ce2679cebf19e606d27aec13d1a013d6e54f8aa119593d663318a8e9e77167479d4f57992e19f416f8da9151e18d47a5c2c51e953d56245828913d235927a9c63104160b427a8c2df03ba174c12f410382060b7c7a64d4f8bb6353a6f1c1391bc53d3e03080849e9b02a40d34f4b812e15fc10e4f4983ba174c1314ea382663a8a6bec0bb1af9373e05e8dce9957066c11b8caa9e8b0b5c7a28ca8817315c42e98626816702e40594f4783b6041c1314c61989e2f541358c609dcb04347724f458cc6379a7a1c0fb021a00826fec13b1a011bf637e806b1bf93bee2438efa9e13174c2b881dd1e11371e01f8dc69e83025c5474f3f8ac601bc6854f098b0e3c2261acc391862168461a40b38166008279ec2390b7d3cee17e8f2f040e02fc6808ced045d34462f88d109e7308dc0104cb785be32ac65b82390a313cc60858f309e6f03ec0104f35845608b403581fe9e0f08e416842659e0e0992799c0d116b93cc6191849108593cbe26782ff0c8d3cb62cc85189e3312e478c4ce38976338a795c3ed07853ca607285c11e03123c7804f278be636fa764c4911d913c961f68d1c9e470fb41e24f2185c602a410e4f1f85ee0b4278ec12103153c6e105857c9e330c8c1df4e8585c23a1278bc12d036506be16f8111015206ba786c10b08593c2e24781111e013c26192854083eb14642fb81f505093c1e162821e9e0b094410f45f78bda17dc28c4f0385c2323a780c32308593bee1a184608e0b0d543824ef7873a3c1a779c1971de53b360288f0a9c6b0d847864e29806a38a26efc52b1c69369e1aa8da6994b002c6524a118baa377a500ca011421179601385e4867b014c19e4ebb88023b32744c2d31d1138be0198e2e9d4f015c0f743f786220fda102c1c704090eae18783aa8caf0c3c32b4d8f82c6363a73ec2e91cf934be25f8d2e959f132c5674abb896a2aea517c067145d393601a8e4c9cd3017c734415580e205526dac36d1b6937de0198df682f705ec75d4e7180c639c2742c4bb1d0937d60238df49cb301c472c46ef80ba1bba74cc2f10e591ade0cb86b69d270b740d54d01899a3402500c3151401387e0248e1e8e0f01cc38341e9809207a2724c2eb192a1cfc7244e8785e23ba2724cdb90366176c090845e99c7323c0d6809119c538c608781ae9bbf08d40888f009b730bac31e4da985ae19f464b8ca91d32379a6d0c0ed1b330b5c6544d6389820be43214d2f87de0f7a684cc950e7e06cc137863c9a030bec05f81c0994332841e04cff8dea135a046c5f3050d001e046802b000d336609381b29983136468c86f50b16325466f80ad036924061748900972f135c58bcd150c79110e23484429623133c17f8642961317547534ae1845608b40488e9295bb0b7c743825e959f165c2f7864095770fbc1e24ab38be21902551c0471afe3ab2548c5910a312a3e16b81a294d712c41d683de87730ee425847058052147c38285490a3e3604014870f0e1a334469b831f08da3c4a51ac0270a421c12517c3851bdd28ae6688cfb1bbd28a66a884c50a62118c25c8cfe942314c41bf8073066213e4506c4b91ae5275603180d902f205622bdc19b033a28aa0aec0710e060572287c07102bb11440ae438784d607c2026c04d070e277a283ca77150e0d4c53e438794222a3c0cd819d141a0d3c1c38023076e29ac1de850f039a008418a8a910a0d143e508838700462a3c1de8a6b141a0d3c28789d5145e289451a450f870e008c5088a8f14d628341a783bd076e141e2bd8a250a1d0e1e506834f14222a3c033806500c2141c1c38a6b077a28a45cb4a0d941a141a514ca25145128365088a0d010928962958a24941b2a3c1db8a0c940b14ac01a8a04952312ac58483d894d7065c0ce8215015528a656e8ab30e3228a251acadd0e2e2aca517c4ab094a12bc55487171545289601a8a90940b37dc1258e308af72b840668a288a1f2f840668a24838700d42958d32809b2a3c02681c3069e14b4731850f1e2e) (ReplayFast.packedGroup 6 0x12e4213503d86ae059c63e870317ad331e6638320990332346328c4918e6091c01a8e6b06a6394464086930e061abc5ec816b05253226644840718e531166228353188540ee176829d060140e609282e720051b7e26986df1bcd40de37b8fdd8cfa325c54789ed012e3f727fac2331fe93a5611a82971d291ce675885c90e7140d61698ca89f030a647c04ec989763b22785c5d51e1538d60138e3486070b741814ea381f23a8a508c2e1142140ce165804d0afe0ae410e4fc1804e2f82660c2eb19812b867e08ae0926f048449b4165861605924e0d033138211dc438503388f611d4439503185d2261268bcd1709ad40be2288b989083210423d8477128121064208475107d40b6212825c9acb050c6b24a17942e135a409c813101211a44034f69854a3da2409c46f08ea204a11bc0f7046d40ae0378d78a05326144cb8f851325409e262845ca04b129c1f04b9980e20d32342c68509b12dfe2b48518967f25847c2896c836b19ec33e8c950dee06d406684d896732ce459f80cf16fd2e06429847b12ed2d0659d8b41019e2e02060c0c1167e03545cc50238ba607742a0502189fe0d3259dc0c501922cea58bcb1709b1407e4e284751395407615e82b304bd406e06e8116a027072c8095019886a0ce280bc4a907b14056175892682ef01e40bb4f1f83323c7a132c0a704ca0f0a332c6651f99404e0e78218a023014c6d3500f8afe013211bc401046d40364698477105d402e805887308e2271a805c47708d221d2802c6df0c65099602482649e730b8479c826104be072c7a14ee1897a0efa71cc121200506c633281b0846f08dc71c4e0b9dc206c2060c0c9019a2d52005c00b001203025c4c4cb1e5e0bfc38181a0967303240628b38818f4014063900b1711060e0c1817d1c15402e0618b54818f031c0658b38a013019c803c03b01091a1634281b2a00b2e645bf80d1167d400e77081b29c0b18b411a8e04870f016c1c3426585be010c02382649fa73f4c5c480cf16a93f4e06980d51671122609e848908b93e2e034806b1f1539de26c868503690de623d807907ce0de26c3c013001204722e6c5cd1fa5252616b867d192e2a3c31a809712912ade6c38e77034d24e61738938949700a45254015802a2adc28c4a9180c22a440414faf80323eba800c0a30202069a7bcc2ff1ef23b3c0ac4fff82fa06827fec03b0101006600c801301812ade55b801d018106a625e810103513ace2668eb29ff3175474a4f4d85c63d320dbc125036d38c625d82e3014638c274fc2f11d3d24560a5868112293fc61788e1899e70bd46794f9d808a085a7bbc4c51c9106a605281a89db31764703c5eb07fe116a09ccd7d027200825eec0ef1db124e634486a7127124fe16e8e06927308cc1478f768297052c49f492597ba237649c8ca8913f05fc0d0401b8ba23e7200ac01b002a03022dec5f11fe1052e48a89250b7a0bcc16d8ffd113e23740a589150b7a0b6c7fc4ffd922a249479d85bc84ef0a3c13b4ff98c963a2a4a4c57f043516f67fc8948847f16f4200823e9ff3249448a8ff9127e237444f8fe185de0b6c7f04ffb847a0a125c2cb8501a62fd22dfc6090c2a16fa7fcc1bf124909d66548de701ca09d27fbcf23043d3f6e6f385db1fb5198e7ec86631d613a861788ea09feb04a46b74ff384760a1a7f8c4811b453fbe17882db06093fb62fd8dbe9fd700fc08e4f7385f23dca7f4c55d0a311a96325864284eb170464c41b785ce1a9464a8275036e07ac05682289dab0be42f9864b1da93f5616b8fd482e701e40b94d6f85d217846b78e7c9fcf07cc1144fe58a66079a6b3c5cd1acd3f8e01d81e699e7325439f8e75058a33ca7f0c207197a1d0c3438cf29eab17e40a18f549fbf168c31a4fdd8afe0f0a7edc5c10c493f5633e8c97195209246f34f9d8656150249cc24b1bcd24c62e8862a829725bc49882d512723f540a58f9d12913f6616980f1195132f616b867d192e32f2679c2eb19e53f5e01c81149f3b081c7ce4f1785ce3c5a7cecf9d0b3a32fa7eac2d70cf61ccc65eca8f197a18d2711c55b0bf91a8e0248e22849b19fc351824c9fa7174428c463785ae18dc5474fd1862e0c4c2134f2d808200fc12e45938b263cb2055c01d001e02aa7e7c2eb03653f3617581b4932b12e41e3496f92de0a8c7e6896f932a25ba7e6c9251f970b643614fc987da3e1a7d2cfa5045d3f1e05f83da9f8b133c05f8d010b3a36fc1ef83e107da1c0a7e1c20d013e025239bc4c50e6d07861918cdc821b04340f082629f83073c0e6822a9f7f131c32345cf846a174c2e781f4841f18c41074fbd8b2a166c28c427187f211fc101c4b90646109a0a5c73f0296162c75f414b85ce065464a873f036a09c405686b1040608b20a2c14b028a00827ddc4b9193109c61748db904e206ca783c62f1e0d3e667cc822c9dcb12f41708ee49f7310042584f71899a32c47b84f378d1219e40ba4ca59d0a0b840cb84bd1c261adc6528f371e053ede0cb84bd19613ec62ea84bb1f6139d61758c950e7e39d27dac25d0a7a09827d9c07102b13c7e11a8f1e9f63044464c4faf80d2054a64cc48119313eb61788c9a9f5712e41df4fa9899a328a7d3c2f1192518de34186369f4b36dc1f04139827206ea7d1c0ed19513e86030806504513e662cd81ff045104fe09f8d7a849f)))) (q (q (ReplayFast.packedGroup 6 0x27fe28f807315a62de43868d370dfe2afc38586ee8dff017c37f49d78e16032451946ef80e61bbc6e8805300b228c44eb8a2113ef00ec1cd8d308d3316d427e8b2b166a1a642d78b308d33079450f80c507a628e22dac5a90a79169e0228e528a7b2a3427ec3ed0a6601cc16682c31cc637a4079c22b123d01ce27e85a70d460d3c72b80f300e614f41c98a7f13c20d8454445a781e601cc53f89e106ae29e22a5c4a3078207941df453d8576128c16484ad0baa282421544fd951a01cc0798a7f06c627820c2cd4d13ea0d8c57940f380e60d3c01d84fd0a7a3f943518e3f01e62be457f8c4b011201945ec806314be2ae40af8187030a2b342a58a4881e714f4351803b1fca13f4030806300ca0d3c0448a7905860b34114835506a62c640c380f28a970924693453d869e022427e80610952005c03986310c5e072c29e85a715f214cc2a585188b4f13f4031807314be019455c815f04822f646938acd030e169a29ec4fd02be090403180650a7a0d7c1aa89f7051a27fc34c82bb0592298c2da8a5c93ff0aec1648abf156a16d60c285b48d3309ac34c49f785760b242d38187030a2b2c2dacd3f04c1169e039834f094612b46258c5d1cae095c4fb453d89fa018425480730a7a2a342a5c55907c103ce5328ac105860b240798ad48a7b0b0c16684fd00c2019411480170c6218bc0e5851903ba324c4a744fd869e401a20ec4a30781085657b8b1906b62f52039c34f00e6402427e407380e6159420e8ae70aca085470f441d80e60d3c1b9837505760b2429e86a3188a395c2b085a9163a315420e82610c422cd229ecae30796310a27ec07313de31142b08a030aca27f42d389f5089f318c70f4073839618bc318831500e614642b08c6106de0d3c80485a91405078e16682c30456246a0e2c5a9163901ce630836706d60dbc18c834f05860b2429e807313ea316c58a803b00ce021c6988dc1030e29845268c7d15a2363c55e40738a7a14e428f830b05860b240f1804b00e201cc03389dd13ce27e44ff8a070a960f2c5018575038a282c3088283089d07160e285b504e613f434f8dd283c714e418c84a303c601041e341e389fe0f3429c834d13c20c5416682bb039628bc0438095043a008411b81e298c32a342b2c1cb0a663182227c62f0c5a15942274c7d9b6e3bf43834b3387962cca5bfc6310c5e0c545bf4c75886a34e2639cdc300f517f6317862d0ace0a042fe4c7186aa37da636c5b30b5e27d41d789fe98cf27d41b889f898cb0f2c5754c63859a0aec1d883af0439085662285611652318c50c82150b4a2c9a631cc450ac22ca416682bb012e08741d785ab16193186318862f062a3fa2227c44f0bf929a62f08ad9159209ac5344c5b98b62b941b38b0a98bb2b4c1af8acc98b70dac1b88ae298ab14fc6fa4b138b522c4a629c5f508b5313e53f835f15113136626835b06ce2b7a626caf306aa2b8a625cc4b06aa0d7c5724c4b95ee0dac56f4b2f875e2cba624cd611605311e243845a988b18c431781cb062614fc28c4ac3862a18c431781cb158614642a185611bf6310e2d48aea97b716a45964ac38a7214f45ed854b0b5e2b0a5edc5af1bf22cba5ecc5490a962ae25ebcafb075e2bca5eacb1b075e2c2a5e8c51f0a3a2bb25bec065200d2de628f83551b012db616e81a68683017421e834096bf35cc383493b8c5a32da38fc2db1979197649d865c823f19f464b86b5023e379a352c2f30d491c6e26182f103411afe0928307051e3cda356c063007210c2348c6911ca1172e13582910d56172c64f84f48b971ab4355871b193e2df227dc4fb0b951a6634c8db28d2b0d3c0e1865d8ab615ca300c061010514b62ab8d5e838714c429685330c1e1804303865d0d5a33ec0e18c65189231cc5bc8c8c8387181c300860f0a3614cc298893b16da19743568cfb0d7e070c34a8c4283870d940e146bf988a1a541a9803518ba3944641469598b631d40eac24703a9197632e8b6d127614c4299851b0c1e18043038c4518160d4c01a8c5d19061a54728465d96da2d7c49d85310a6615c430786010ab6181c6a885f91ef62f441b286bf0e3e19745ea4bd18e06316c63a8c4317a22f6462646bf96da24ec299860706ca1afc3478bd597aa070e0e18be1079616946254bd596da15c4298852d0a66183c300860719011afe49d8b6d06ca2f5c2ad8b5f1aa217e47bd85710d7e183c3038bd497b305ac135824705212f5638185a5188e2f645ed83cb17a9311e62783cb18a92f66381893304d631841e58c6697af327c2ad8b5f1aa217e47bd85710e0614c429685330a36183c300860d0c0e31946248c8918a632345ec824716fb172c27d8e4496db181c30686010c1e15c42998b5f16da1a4c3578c8b18c6311c123808902be0a4a5b6c6070c1a14cc2988b6d18e12de601a8e5096db070c6234b5f8a6218343038b5f18e2181c3068b5f16f2181c306860f0ae224ec5af8c630a6618040148357188e40f464586e504d22f5a5afc93b0a6214cc2b8851b0c1e18043038b5f06c20db462d817118da31d46218703004e2f44372826904d636dc6264b5f96be2df45b68407038600d4663493b8d7e15c449d4c5188d2135a5ebcc7d0e0636dc5eb826b18a14106072842c9a2b136468a8db89913322464646bf8c0e183c04546958d2a101c35f8320a07f) (ReplayFast.packedGroup 6 0x37042498bab081a1ed23b0c34f0a1a14142b94365885e0c5418986df0ec218741b28c0106b230121b2c36506a2303a3b0c31506261d84600835b180d1d861a8836718211b7e18a831318160d4460b46d986de2dba0a5c19f029518de37b84da8563071c0e482b0891f1f3c3c9864b1e2e3b3c3ec442f8c6e123c21788170cc619c226ec4dd15022a0c3f38c20885f1b64217448f885e123c36f475985b208d414a8da88dbf0c4c18b8cdd0dbe1c9a39ac315062e267231bc63709b210bc18986f70cfa325c54789ed012e15fc795472789723f42357c7270d5e0c4c27084e714f229dc65847278626300a36cc3f10e6918de21782d70c6e1c9c3ac8467090e125424c848f103a1d8440b83f50db11f9e27284df19611b667d180ed0cff19fc36c84108eb318dc23388091a791c9e31b83e306261d643f38727206e119c26b47e787c61cd2393c81709721c9a3acc42f0c6e119c33187b10dee1d6426b86708eb3125431b4735896a1c9a31bc3e307d61c9c25a86710cc618dc40b467192de1f9a217c75910160fac3ac880b09b210bc18986f70cfa325c3388d991bce03942e0842d100e1ec439a480987c60c4c7ee47b18cfa325c6cc840d1bcd1d6625a83ef0e4d1b7e2e080e51e8910be233842e89c718b42608cb089bb13a454f84dc885f1ec41f187591012137440584d70dbe10bc37b84b90cfa201c2068d9889bb13a426e84e3154232c2404c3e3094a10bc40584e9153d10be189831709ae1b7c37b85c10cfa3664072840d085e201a3acc7590f630c4c39384b5101640dc26b47598eb2202c27486ae8eb30f8c16b831309b61b7c37a86f70b82325433e8c971b322a3c4f680e5012e15fc4ca88070cc63e8c3f1875909160a9440487b10f3e3c5c3f6823504c20b7c3e047b185ae0f8c26d86f70cfa0c4c64b89ed0afe2a3c04b8995100e3e8c3ac848b1012198c3f182a5078e127c37a873f17e2302c65186090fda302473e826d101e2f9c7978e030e111cd61898c048e4f0c4c77683c10afe1c4604b87019eb227b2357c313181518de18983170972109c7d583c10b8215fc04b86368ce3325c33e83131bce36642e080e5081610b4403463b97c23f04728461181de03ac44e4603925e2264076883a8b6b01946ca404f809e009c0b3807a8acb10346fb824919a5156e26184ec8ab30b74671454b8a962ef421c8c148a9710dc21a8bc689d7124c21643a7874e13ac60d835f181913ae1b88359182112ce25984ea874f0e9c60c444f8ce239321d3c5b31845012601a831e80030124541844f000101262d983a7000201241cb8a8c80930e9c63080010d46012472b855907c612a42ad810b0a95156e15d82c90baa09822acc3e30002395c1d38c610a7e012425484ad04ae169c37181870a97351c04341e3941609b40f143a78002311406a8c6d0b5627f42ac8a02800300041f1854a871312a46a3425580ce0e246f080871a62061c1434073830e021a000c255150600041d38af900e6187c583407380020fb429980730c6218bc0e5855b0f6214622adcacd05860b242ad855f1606282455c43a78aca2a3412ac255074e2a0a27ec0631c550e9e0008a7f07962a4a12aca830b42000412a8adf15f60e9c57c84fd0b522bf229ec70f19a2288a27ec1e5142a00bc1d38af90a3e01cc5118cd10e1e0314516870b1cce2ae21d3c1e5142a14e41d380cf13e50e9e03982cd05860e7477b8e6301e509562b28255164e079450c80cf13fa0e14804425587960952148c735198634a212ac073039609545ed853916fe2b0a12ac70d193e072c2d48b2d0a722dfc5628cb9079a28da0f8c2cd05861c044f440018a9601cc0f8853d0a92000412d8a791a5237743868d370d7a28ec12a8a5519da358452142558a9231d2000c53d0a9207c423384fd066601cc31784a30c5a12b40e5842717a20004576856d0e1a1c4469b86af0d7a2974301840b148e16d41d389ef0d3236ec789824104aa2bc4219846d159626f414884ff0e4d180e5768467095a128c213807305760b244a083a7007616d45238e1d0c062b2a000c53d03e21c142a480730002101c2048a0714a616d46948a670e1a34dc35e40018a7a01cc2a480011b4d180e1308249125d16d603181791ff905ae0b5865883e301cc2da86110c0614f431d8ae515a62c8c28e85491bf21c3c3868cd1193e34dc63889f7149e27e40f88abf19da390c53141f180be36f40f8852d14c61bbe134843313a918ee301853d0a3a1524039856d0e1a34dc31d80531ba118ee31d86ef0736283a377c63b073614f42da860915e24044505463b8a7a16d41f180730c5a2a842748947128a134c37a86f70e7e325c31e863b0556168431a46038b6a1bbc3018a9693ef152419e46038b6a180a4decd370c6218bc3d885190ace358455a46038c062a6a377cb23163e17fc59246118b6a2a6c30885b50dde2c8a37fc6711bed1bbe3058b248d3325042e4892c8b6b154c03985b50d3226f44fb8ae515d618543108bd10dfe1c2c37749f78d3227dc3108a8893ef26f434c85b505760b0c3168a9313fe13a44ebc3010ca126f61f686990b6a176c27e833300e612a416182c9095a2c64594862115aa275c4fb8a6508ca0a1c4de49d795aa176c16182c913ae2b04504c2851a69275e4eb89fc8ddf15b43868d370ddd1bfe55a86ff1595)) (q (ReplayFast.packedGroup 6 0x110e00782f5040e08d46568cab033a40cc79680211f163f9a1e8c2f31f7d0ade16282b704b90c865dc8b4f02c22e9a18bc6110c050a568058294862b003c2bd8022862700346c8429593922734236887683fb0a5c71e414b853e33ca055c2351ce9003e00787ae803f176c221401587d6136a007c3210f0e0c5c3d580ab001e0bbc66f801f097a02a429283d10625003e007814b0156144c2868505062a145c00a83e107ba13141f187dd06421e1c3c987510fb20bac3b78cd882971eac34082f1003f1eac16d80ab0a1a052c103903b1e69003e00f80ab0f56003c3c5814a803f1a043d5401d85da1d9a00bc2951a0d003e3d580ab0a1a003c177820705363cd2007c01f002e003c00e81fc8f170bbc65f4783824a10ba3b3c2951c951a2e1758cd88d0b187461f44e585ba3822271c2cd0d0913761ad837316cd123e1fa80ef0e710fc617b81a08627005c0118cb105760b34000821685370a6c6f5422585b63a82055c225091e02ac1f1822506260fc21e7c64909dd0c4e2bf84b5009a138a055c0ab09ba1e1c18b8224844f19f47a042258a1a144c2cf83cf09ca141418a8313097e0fc41ed8227044a162429287670d161e2a189c78707d61434289859f079e139405584670b160c4c26d86f50e7e3afc3b385250f210c4e28983cf0a0a0c4c3c58ee10a4a1622342c00104310f3e1f7850d0a26167c1e780ab07c61e1c23384db0dea1eec0df83151dbe1e3a338c001059a0aec10c4525862612f405483c089cb0c542668fc6815702ac34284e50d021f02055c5130a1a14942cf84e50ce2129418a831307da0e8405587870f061f3e1f58c208f07194430f8dea8157144c2828313015616241e146af85ba0c02292c4a5091f1e1c18bc01f002e0c5c24784cf05fe149432587e28a4b123c2678524893311c426b448f8d5e192c0ad82f31d9e126418b848f0ea21f643b7cc9508e2274a357c4cb0a4b18b429281970d5e32c224cc3e30fad123e1798ed702b6123a18bc499062d138617987ec8297052c3b7449989c218b426583eb09323edc3e7814b0f051f3e23384d509961bd464a87d51e2e1f3a3ebc4cb062a005c00e8d4107b11f563168fb70ecf052c3b347cf8faa18242f9815b0f9d1f562658dbf0d4a1f5224cc4990e12201c1e987f907d6132c17f889f0fce02fc3eb48079a3e182479747e7862a0c4c3f38b7506aa1ff61b18b688ff318743068b108fdb192c75a47e7862a0c4c63486d918f11f8e7bc81a089c3122c27047cb85fe3b3a3dcc5d509263c323c3c7cb02961a043c3477785b21dda3dac2ff1dd1023611a82f901191e7e5f98b4f06c62fe23bfc35716b1122626484888eef08d414a82608e4f08d414a82ed05050d9637084da862f1394282851706260c5c1b282410e4e1fe43bf814b0eee3b243fe85d90b9230f23bfc4a50e4e1abc0a58777032e0c5c32887618c5a3752393c4a50f720d9416a876102960fac26c86f7192e3ac4319877f0b821c9a3c5c14b0f151d861b28761062e0c4c764879f06ca0b5431987b18e761ad4372479f8b921ed23bdcc2917ee091c5f147698dea1b923b0c2a706ca090425284e50a0a0c5428b880b0ec23a4c40385d90b922fec614881309c23594743880f0fda1e7c4808d090e663ac23b0c4e50ce10d9627283650ce213941b28e130fc50d961b286858a26141418983ed0d0a3b8239ac6f7192e3ac2372c3eb09b11b7e17c8f808d5f12f429244a5896a1292342c6810b1119c60a5877a8aa70bc4730452582961dda283c2ef1a951396272852506be141c1a7850d0a0a0c4c2b98c068a4b0c4c28383151801141e272835306d60c543b08c1089db12dc27644f18a4a34ca273c65118591396282834f0a1a15cc1898c0509ca0d5461144e5862a303a1a0c55306811386263873489573014607835716ad10be1738684881b36bc5fe436582961da2190c4b502960c841b283ef081a10bc24a84a587de34b2217c3210ef612dc217831514fe1f9c696442f8642138c289850d062a0c5c25f84b1202e0f6c2cf82250e2e29ba206c32106ca0c5c55084f1092a1dec25b83a687e312d477643a7897e12c21b2c1970ef60fc425584a514250c8618a83130641052e18a8313085e052c190c321074e0d942838a7d06a213721d3c31514fe0d543b08a8c86cb0d9418b840d074e137c27284b0874f0c543b083a6881b0c5c27084e709610d961908315182e1b7c1a984dd18590c863578315062629e46058c0114ee0d643f38c04829710bc1a7850d0a0a0c5400b800f06260d943b089f1029629e46008c0706c60d7c5a88c0506421ee426d86f70cfa325c6cc8de7005610340af818702fe2fc45dd8d8f17ce38947bd8bdf04d21b92206c017001e021a190c14b06260c54600842f06ca1d84603835f180a0d8c5a8834f002e003c547867d0d061bdc39e8dc10106136c6f38ba9030e19c41248bf0829710bc1b28761069e005c206835706a60d546118b5910122fe40a58097151e370433e868317621bdc39e84db1bce0924338414b885e10341aa83650ec20d3c1a98c2306ae2d644048bf9002e003c5c6802f1b8234c40418bb11786057c06b83210dee136c0a543218f623f546698c970f62379c29383209013005c0078072881b10bc1a783150ec2304460b836f16a60dac6078315002e003c30a8c13010e) (q (ReplayFast.packedGroup 6 0xaec1648215084a0974496800f07121484079818103e218bc31881cd0092085429d8519084a159c0ff818320322b341228a488307060c56c421581e60e24290818103fe01240f882150af6092c2a48d81008e1c343898d370cd61af453982471c6a299c503806f0861085600082c9057603cc12f81f1125907fe02481f1071203cc00082bb05922ab4569852103fe2bdc6c0870f19f634ac5278425072107fe0008aad01e601240f88181039a0aec1648b7f0a760e42024c1f10712012457281ff0b522c741e585b3161507fe0008aad0a420dac57b404983e20e240798aa1042a1d44290804915962b7c2a48d810e1e1c343898cfb1a6e19ac69586bd1c6a291c52e86ad13dd012653985211cd601241b8870515fe0a2c0ff43718a4227cc1b5cd810e1e0a2e6688e4c8093012453f41ff8e1e3c3c2ff8b02809338cc73585210c5e15246ef8d8104821c3c3868cd11a6e012435e84050516294c2ec853503fd0a2e52c827b81b205e401c8a2a842b003c0c087070ad207c40e683890ad603cc31884a9058618b42568db713d2251c0a785f911b2189c72485cf0b9a1ccc4968eb1128107fe2d78a5083e30e2420e80f30712060410a85c100020b2415d825f03e22ab430881ff121907c61af837103e22bcc1d7858883e307345bf853703e216bc59683cb0c2d07c60e68b7f0a6e16840f88616842b073410a835f06e20dac13d85a105160e1c5bf8bd718950e1e29d853515d10a2e58a8b2f15d909ee1b5837106be073413d8b7f051614ec5998b148517319462d427b801e18c43178c4b15fe2bf429d8d58842b073458f821518b6312c5bf83cb0a6a2c742d08b1a842b003c0e6856b0c6218bc29d8b7f1ab208542d08b1c83030e240798001059a0aec1648181051609ec2718547070e194c4f289f9140e0dac4f78425075e0ec412e85b113b5194e00082cd05760b241ba836f155a2c7c5728425075e0ec412e8a4f0b63087c122890c8a8f2b4c1ba89ea89c7279c1ba8abe870f000416482bb0b82097c161838713ca27e4123835f0a8e27cc381828313ba09ac494438780020b2415d85c104be0dd41b18aad15ee009c3088e510b621a3c3818c9f1b7a298a145c38901e600040c08aa114e60a2c5568abf09c6145c329428b800227845378a6d02e228d428b852114fe2a6c381838683030e24079869903fe244401e82c30592060414184a9095a1d9c145872508b90a2e1458c4e8ecf15ac31384ad0952117c01e81ff00020aec164842504ba1c9462e862d121e245c489890d0bc2060a392c06701091a660798aa10712060434c85ff083a18b44a382c305920a0c49a84a9095a117c53489428d3303cc16182c90712060414180010576128c256825f084e1c9449a869915ae2b1c1358a668e4b0e2420ecc4b18b60f2c20e418180020aec25182c9095a1ab412e872508521d9c125892d125e312c38181808ecf1ab425684a30e4a10a400082c90576097431785d90a6a1d9c01b83c68ecf018c042472580c63432329c5ff16450e1e537838714b1185e58d8371161d095612a87508c232b4c1238b1e84ab0954539457b95fe091c566418185920b0c14280010576097c2bd85b1080e2b5c5638181166d16c616482c3050a2b4c55f8181164515ee16482c3050a2b2c55a818115e1151e50589eb05860b244f382850301138e00082c905760e4612f8ad30af62c7a1c4ca8d154203cc16182bb060212a4251862d07123b0432843898c3a2a8212ac247152d092e000824b154e2abc1248a4084973524123824b1489071646889b10cc627420c3c88f11f6198c485418380022ac41228a5481e7138c12a818315421884079837507220f2c0e240f395421884305818704aa060c07983cb0a8d03ce16682c301e509560c1861107120f2c12a441d8b5216bc58e8b2d06d60ebc575438983062a841c4862118960f8c1d7841d0b1316bc57d441d86be16bc5ea8c4a8713061c55086170c16188420e83890e1a34dc2c48c491591162625684a908b6162425684a908b600041c4870f0e1a33ec64f85b115562ae472d8cb91b3e28545168a5f006e018468d45b19bae37fc55f458993e6375c4fc4547800229b454d8a7f151214846dd8da51e1d061e55086211542060c0c3860b03e227841c884a9095a116c4a18a8914fe1c1421a8af1019e0ec450e439186ea0d8c3108af6830f182c2da83910112061c54d8a89147e29e42a38ddc872301941c844e38c222a3220ec0010a42147455743899cce15b42a38ac884f7319c1b983751615095654985a91519060e308818304aa09ec1c485af161d0e262d9827b84aa2c342d88b2684ab07fc31885370b1107fe00082cd0576085c1de84e28307184454685b316262b8c0008be1030627d41b78001144a2f820c1c41d05861c940c18ef507ae3134512418387120b3425482c3059212b401b87250306194c11485690e0e09ec66781ff04aa117a0c1c00f006e0b2425680910306020a1c4c06707111d460008a6c8e4b00dc31884a9058618b42cf856107b601840418fff1ae9184630f8aa08af7091c496452580de0a1a28bc2c30592176c504450d801e12dc25f80b50a1a0b0c15d81a10d6e3274647450d801e0fbc25b8197097e12c428680a51afa144e06e8cb30566323a286c4b7032e0f141e08aa30e4914161e28aa30781) (ReplayFast.packedGroup 6 0x307c1e6866e8e3300c460a86ef8b5216cc0f78c368cdf03245ce440d806230540648b9d079a035460f41ef8796307a0ebc0c5171d017e1e58c36806307bc0188b5b06ba0d5c60f8c0907621482018c1ef03ae155c02f8031181200d41a88353183e30ac6c68bfd081a1a6c67d852d9ca2113e30c8c3a881b15447538c3707a62e72018c1d70a6207bc1a7803d066210142068c1f06b230ac6988d8d1a7e0e4c5e38bfd18762ecc01880d702c619ba206c05f075e0ec46198b8f1bda03143478b9d193e1544110c3d3186d07be2ab805f089e2d6c3778c1f044230241d783b118662e3c6f6868f193e07ba110c1d7089e2d6c3778c1f073a0ccc206852d04422ff2227c0d5183e113c290c0cf171d113e1d8844f1811075e61781d7185e155c1a7836306b60d545ad8c1f1812148401e80851cb601843478b9d193e3a9a290cc2f171e075c1aa83b11811075e29081d68ddf1bbc2d98c2e8ddf1c645ce80611bfe1ae47268e17181114b62968bb3140a38cc61d8619185514b62ab805f04f61a6c3628dd30dde14b2206cc15081a363461584610a96250a206c40d178d1e1e2f6823d050d1dbe1fd8cfc8ed7070c49846958c4a1a5431545e786da179a0acc00d00120562097c0d704de058c09747679d6222422fec5fd1d111d460a28d0088630a6421844e388d2138a108c0010421060600081808db30d9c36c4739851e3fd2396c0011c4d13f601c84fc802f0bb400b4725873e376a046c29901191c7e0008e368a33192428c47158a663f8a389c5851e351c160cc8f708d330b4c46e443185ea10c20f5c1eb126d093e000824e85930a64164465f89262c22329c2a51ff119161fc847f0acd1906179864b1d9d07467b48e1f0f71073e3d481d10c820b6c0e781cb042e02a40e781cb05b6085c04b90130afe1c043b546418fa207463d687a9039a073c0e5878b03a20b6c28386710092085c1a783bd07ae07340e586410e2e2a945128ab48c832aac5128ade8c630bf416841d185de074230bc29f1ea9184623490028bfb19f437b84988bef11bc26b45cf86620efa2e6c47709ad16f60928bc883a3073c0e882db2026403c16844ef896a13ba255c4bf1cf503ce07984aa8b7319f464b8fd5124915e62bc820484ef17840b6425588b611742ed81211ad908b626385bc82db08cc13b416182c22d2c5e5816d174505860b08b4502ce2eda0b0c16302c22d8a114c22d04aa08a22dbc71f0ded16c626283430e29164e09384712005130639b83dd0242162c7b043cf89820f3a277c4bf07de13ba2bdc2dd096e39cc2bd8c8e8b131334142cc9b1f2a0a122bdc71b01223a622b4c65f1d61159e1a19026882711a41fa84d51bb2104a2acc207013a02dc04a42758cfa325c13a442788563c542134547898e190229bc67d192e366465786328427165c2c881fe8423084410982d0837b132c0de407d80fe01f401045358bf2050c7cd4091812200fc007450999360acc0d641f58a120a6411a850b09fe07d228dc2631c3e265228cc5f31ac510662dc84190bb1145e60f8b9d01962d6a003cd99000e2a3a27dc67b0e6613ea286c3ef1ad2065c25f84b5092a121424b80490a1a12c439683db0376038417b8fb289f72a3c4f680970afe2aea274c2eb192a1cfc7e6863f015a162c69744e387ea1102007c00f193912a600785588947003c79c4437801e3d0a0a2c00f028904e60078138886b003c6f14431801e173a20ec00f1f790e4600785928713003c6524387801e19121b8c00f1f1904ce007813286d7003c6e74339801e35f2059c00f01650b36007893a8593003c7b64285801e338a140c00f15c109560078f1083eb003c0fa4245801e17da10ac00f1de108260078ce08403003c10441ff801e1462010c00f0041078e2638ab2830b147427d8df883070a646834181808a389a079c0f316a60d4c5a840f386da0d84600404980922a8430481ff030603cc1c481810092000415d82c305920a141008a6f030a01846e0825d147e29b45398eff153506160c283d703c60dcc58941e385920b0c14281e313d50806550804909d203cc16182bb0c5a275a0ffc0f30302012455082cd05860b243048615050a08a45378a7300020b2415d825f123600041368ab1166e091c48c418381e606040248aa114de29cc28b8609153506060248aa101e6060415d82c30c5a0c040c1865100020b2415d80f300922a8430a825f08ce0e242748497090a12340c2883f12862504247892c83e30fd439c4183858603cc15d830100922a8403284a30c5a19442748497010e00f401b83c083030b241618569205e31f2024c0f3009206040e6818316fe14ec00082c90576097c0f8892d039a2dfc29d82548307003c0ff804903e206040e683890ad603cc00086310c5e12a425184ad03062aa42a48215048a090419c85670a3216dc28d824b1b02011c3868d370d7a3c4c19f8a5b13ca012c02c8201050203640bc8a27016633a219cc4ad000212a42518aa9042a2a9c31786270a7610942ec8a41080a05bc6e6847c848b06040ff8183095a000425484a3155208540798389009207c42b582bb059209142ed845b135e40b43134245801e06040ff8183095a000425484a3155208541c481f1039a18c43178ab10ace146428d8338842b00042198435086e2ac42fe8a5a830703cc02481f10002))))) (q (q (q (ReplayFast.packedGroup 6 0x13c60a803100062fb40128c0904ae014a02bc02716b6000c5f6804f182a00c40128c0900a22ecc0b480538dfe30ea028cbfd00062fb40138b5b009e30542ab8e6f0e2a0b7c018802518122a6c12d8c3b080e05ac5e389d51ce2379478f404f8a6615744f14031804a30241a7868518560d4c60a855d0062343c5f2403180060882013c03100062fb40288025181200a402780270d3a19ac3648ecd00f630ac0b38bc70e6201da027c02518120d5c1b4866f1829009e0018bed00a200946048029004e1ae4360866d1d9a01ec6158167178e1cc402b402780062fb40128c090052009c5e384f50639009e0128c09009e30540138be50e6230ac6da8c3b04b60c6c5d9404f800639a45f64027804e013c3348cd100a501de6b08c1480a700947268c08809f000c5f680251812009c0148ecd009e30ac5e38731182a000c5f68e2d0a59009e0018bed00a20094604802906ae0db460a8c2b0e622f1c30c826b187639443478c9f03d9000e0438be500ee000c5ad80251812009c5d980c9173a0f3460a835700a6292c50280cd17f9021e0018b5b1532033c0648b8f173a0104035872c80ef000c2068c1e8007000c5c78077018a2e7203bc55f0e1630dc2d58c1f073a33bc3334003804a302454c871f17ca14ac03280030abe3dec17a8269004e2ecc01b808700ee1c2c11182811c36372c0408c15069e0e7c09a8c2b178e017406a4087873a37ba03bcb9d006e01942af8f7b004e307c0658077182a35441c58087053e1b9a03bcbc700aa00946048a990e3e2f94295855f1ef609a4032802717660ccc1a880d518560e7c0398077010d03562a5816480ef2a6438f8be5004e2ecc0c58077089d032e01b802518122a6438f8be50abe3dec0328027176636c45fe8e6d182a0d4406a817f0195035601b80251812021c1cf80cb9c6630aa03bc02518120d445024027804e10cc03b8b5b0e4a354461584fd0a9501de06a8a9900ee032c5f2818100d6145a065c0cb178e035460f8185006300c45fe4185804a30241b4802903ae072a065c0d5183e07340128c09153201bc0c08be501962e7404885e5171d03560138025181203545ad818507320e0c6158c150a96014c6d88bfd0bce072a0ebc691009d061638c80d516b6009c2198707039a06142a540d5804e10cc392839d1aa230ac356854a819b186c61d40318c3e30fa013c031173a009c0664031804e2d6c0128c09153201ac3858181186e2f9406a8c1f079a30541ab80530061072e61d81698c2630fa018c54f00620cfa013c4fd15321c7c5f28bc7004e0d3c1c58c1500ba0094604833b00630a2c36240278072372a012ca99004a011c0138b5b02d230541de8c2f0a620e4c1cb8c2b084a30ec0188bed0abe1c7c77b85b500ca342c7bd8be5183e2ff404386ad03fa14d412383590a9626ba018c169004a0ef461783931856009c5ad83970d5a152c2308bc700622f9472a81eb17f905ee6c08c1482d3009c5ad8a99153628a41c0817b185d009e012802717ca05a45e381cb030b03245ce80910a4105a60128185185e0e4c615802717ca39545fe817100ee04840c7816908c2152c4214169804a06146178393004e2f9472a80770242063c6158bfd02e214c40238a9915360dfc27c8a01084a0cc40098bed187610142e5824103d21a0408a4027804a011c0c28c2f1536009c60a8a010441009e0128185185e0e4c615836100a60ccc01381d7178e152c0b48c7283af00c45f68025030a30bc1c98c2b00ee36c45fe81d7187610941c78c1f0a2e07340488b3c83af14a40138e35048e07620eacbe503ca1a6a0c2c78f0a4105ee0128047084a30ec28e817b03aa2d6c0eb8be5004e394467d870f030a3ab461985a1186e108c6c085ad03dd108e1b1837303df07bc60a418583ae2f940bd8025084a30ec0ea8b5b004e394467d870f0d261c741238405083e06141ba8c2a83af0094212817b051a15ac72b841f0c4d07560eb8025008e01940ea8be50a7e395c0f3810b010d07562d38c2b03ae05ec01284251876147454c8a9b0b5e108c0ea8cfb0e1e1bcc5af8c1483ab009421281d5187516be01280471d5a1a6a2d3c1d71bb600920ebcbed004a075c20f8e5704f300c45f241d782f60a342b58025084a189a0bdc02517fa05ec0eb8be482f72ff40188bed0b4e2d6c3c8817b0c4230fa0bdc025008e30ac2d78bc7199e05ec67c806f04f213fc68183310992106c629479182be28d414f8db7182916be1ba8169107d169e01285b5044300c45f641d78a7e169a012c1d7173a009461785b3183e16a411043b787ae0eda1dec69b075e15420ebc1d7186600942d78c2e83af0ef40eb478f877a1a6e2d78c328ccf169461940cd81922d6a012c025183e0e3c29883af1866398c2d28c36804b00940668b9c804b2ecc34d806900c201b40358bc716b630545f680250cce1c663428c2a89f30dfc27c8a0d1cad1c5e38b8c148d371a6c60f83b1071e2e3c0678b5b007a3d3a34dc69b01aa34345ad469b872e103606a8b5a80af37fc60a403195322a6c0188c15081a2d6c02b8c0914521c6461745518b66307a278c3cb076f16a461b405780ae0edc60f405780ae2e740188c150b560f5c61b43b780ae2e7401883cd1829015e01a8057019a307a02bc0c5171e015c0188c15079630dc2a8869b19f613c41db8c328cdf) (ReplayFast.packedGroup 6 0x49c017876502521dcc17b8eb2805f0d641098127025200bc090879b0fd20bdc70c402f85ba049c090802f191e12ec12287a0805f0484093806d05ba043c01f87a1035a0bc4017406d8242049c094806d1be21e32036c12100da05147f887a080db0484009806d00d60d9408d87270fdd0d96185830d1802107c607436186fa0cfa1acc29102d30c34188816908810ce62678276852303b43db427785ba0bc40bc421384ee101421980ed06160c44109896f04b61f9436a80ef082109de13b84050866084a142c0672042118a109c0ed06160c345428a7b042629d213bc25b19fd0916178802f1be5084e1be849a82d3333426b40ed89de193c0b48359048a0c4418687f70ffe11ac07687570426200c13b879b1d1a1fa413ec2e90bc210fc3308ec484ef084c401819506b21ffc076875702d209143fb846b051609e40e6827d0fbe04842ed87e903fa1f4a109c0ed0eae05a41ac87ff048a1fdc235830d042606543cd833f092e2bd2109c16901da1d5c1ac87ff048a1fdc235830d04261e6c384833f07d2192424b8d1f07a631da109c16906b21ffc12287f708d609e409685190fd103b61ac87ff04261dd40b482450fee11ac076425b86220c3c367421382d20d643ff82450fee11ac185831104b6084c36e86d70821084e1ac87ff02d209143fb846b06220c3410984410f36048409484c306c9096e25b816901ca03bc78187de82d30d842558168839b0c44186828482d305a440c864d09dd05a61b081cd0c9e096c26181691cf21df212dc25b039a193c1228311061a0a443ce87a10eca3a1416e8e930f2a3a2c3a5879708e604a417482770d521102148c64f0522125c75481cd09561df2148c2eb04b6073432784bf06721d6c148874886730d64122812703661a24330821308ce13b419c4291891a13b212dc64f039a0d643c08811096e123474841cd839a0d8412d8497054e12ac3d082eb0c9e064c188830f0d421acc3a1873b1fb618f20e6c36104b6193c25a81cc84b70d840c98359048a12ac40888050eb60a4412d87a10e36048413c425b85d6096c66c436186c21fea1b2c3f10fd10d8624684a486b31214252427986220c3413c433f8e120f5c5c440339ae60fe40ce819b006605041a58e9a806700cc010832d08510cf624684b286731e042398778863f13a427d426b84d60c7621c8db8863717e40fa42c9896a066425f8d01017e34bc0e7859b1732115402484b085230a4423c847310210a463ad846b0eb90a2e18583111d6217246a2428583de397a13fc0f5026509f6188830f1d0639f213dcf190afe1c4468e427983de1b74220425784ae18d2076c30b062203b433f8da084d70654188830f093a1a340d9425b8d12198410942578afe3c62123c5f11b11080e101877c848b12542524223832a0c4418784c10d4202b43438fcc84430d0c3c042159d021b42109c311061a049c220420989923a6a0e0c053038107fe3b3888883eb12ec0cb848107f236240248d7283df0c3c18886a083db0fbc6aa41eb85ae286a0f2ceb10e761ad42e641d997ee09bc5e041d78a3a3972007c4cd097a015c0eb82c3057606840078c8e83af065c28984b083ab368423b8364839f0fbc1ed41cd892e156a075c1cd01d620ac078887a81d703ac07788ce839b22f443280ed1359072e25083c4830b073c2c44181839e1d42048c1cf012101f60e7807c82ff073c109417b839e07d20bcc1cf050905ae0e7850c82d3073c2bd4165839e110a007c1cf001d05160e784a88273073c21b4135839e0512099c1cf027103660e7843481ab073c21840cd839e1072065c1cf072102ce0e78388810f073c1c3407b839e0dc203bc1cf026501ce0e7870480bf073c1b54057839e0ce2029c1cf016501460e782c8809f073c1224035839e0852019c1cf041100c60e781fe8043073c010402f893e0682016c58b1f0d00a66ab84b0804f0fe424084c50692314a012c27f04fa0b42001c003185e0094604802706ce307c1aa84f11829009e0128c09005a2d6c0018c2f00521c3469b80c9173a009c1e983cd186e30542a2833c804f00b45ad802501922e740138003185e0edc1d24029800600a4617402d804e000c617802d0a9230541c28550805b00946048003185e147c01685a90b6630dc60f83cb02f600946048003185e147c3878cd1063e10143868d37004e0e6c1c28c2b182a0a4471786bd18762ecc5e3817904f6036434b8be4805b00946048003185e00bc5c7803503a9009e0018c2f004e00a60168550804f0094604802716b600a4001853d185d00b60128c09000630bc28f8d810ada30540018c2f0a8a017a013c031004e2fb40328dc1176600b460a8003185e00946048b790e1e33446fb8c3b0c2a30fa016c02717da00b45be8be4805b00c40138bed00ca37045d989e91b6e1c1c228802d171e00dc0398bfd1c7a393a016c025005a3022018cc2b0062009c6e58bec8063000c6178025181200e401d8bb317ca102471440278e2e000c3778c2e8007000c5f68279009e30ac311802716b6013c6158e47178e01445d980d7004a3024019803117fa058c2b2844e80a3009c5ad804f1856391c5e3839f0062000c5f68e5517fa0a246cd404f804e2d6c027846700a62ecc72a805109fa1182029c16900620094604805317fa30ec2938cc50866015a029c02716b6)) (q (ReplayFast.packedGroup 6 0x1d7c65381050fc9053e17884c9042a154a077c0ed005a043c40a8785005e119c25e80a5013e323c78182b505661f9408280ef0ebe03647c981a9013e01f406c8168821f043c076802d0f0a02a407687c8821f03b401687850976332440040fd87da3c62016c02d029e1e04087876507d603f426c86f50e7e05b43c48e7d06c105b60168fc50ed9053e016810f0eca03f47ae876c821f0fac188830f032a0732048c3f90b6207840488d1c81fb00b401784670e9211ec23b84710ef21df43c083f901fa091c3c440fd805a1d2401784770efa11c43c083f908f61de423380fd0eca13240a7877305d208846c48e9b0bb6048431e87450d4e05b43b885d5040503f6016802f08e21e0423b877d08f63b6c3bc407d813e0294010402d805e00b403e80fd021e06ac23b84711032190440841ab8ec61d6c32084690eb9043e07e875708ee1fea07ec467021e0b740d5847b08e203f40dc87a7103e06540f78687060e0c6c3fa41b98c82192c3d18a9d1d1607bc3f88687060d06ae16e87630c82192c3ae8a9d127e3a2c0f7874b0eaa1a1c78b40fd867203f2088c33f08b503f640680fd103d043e401810f0eae11c43ff410f8be207d203ec02f005a01f2082c30b062217247588d43082901f6082810f04fa043c2338803103212f40d48ccb08ea37cc04f880d01ea01f41538ec70041043e08784e1103e11a440c410599ce3a4c3df402d805e00b4109846f08d211c43408111020a06ac3a64111842606e423881110e963a4c3cd41b986220c3c0ca8e83037104166658d9d0ff604143ab41ab813e029425e846701b206ac402810f1be60a9c07a807d031d06ae74981ab020a1fdc1598f9103c1084e34087c684130b7417886b7099a003c64d41b985d609aa088c7a308d21e82087c7ff08d21fea016c10f032e00b40d582bb141900b6087802f08ce00b423a81111d0e04f477482e503720d0c3fb41b986220c3418784610bb618f43a18a7b0d41044623a84671c260444188830f0fc21e7475881951d55044608886f50e66136475883e30f2a0d0c111411186220c341878208805b043c188830f005a1fec74387a1032a1b3c37a83e709b100b608788050ff60c441878e870059043e0178467037211ec0878110805b1e840ca82eb0d9e1bd4016411188ee1eca016c311061e13641f181110d421d0c016863e82230c3408842098d9e04461a18a7a821f0c44187810f032a0bac35087430221043e188830f021e0aac15782e90d9e1ccc31985c1041209c43ce42099dd603f43f5410f821e09e474283f90f2a1e74262834303ea17e43cb828f04660952088c1110c79043e3cd87f701fb132474283f90976065c07e8c99191e10a42e882bb083103f626483f901fa043c1098ef3006a00841a38208842713241fc84bb032e326c16184b0839b1b3c67841b98d021d32007c0b5001d00be0e6802f06220c3c70782ad142e0abc2d28d1680db17043bb402f839a06e401780ed103618e4036875f042603b4749848309cd01b6076806d04ee1f94147828b0fe60c6c40a427781da25ba036c0ed00da2002088c5db03e901b607682770f4a0654088875f1d2601b4150848b17ed044607682770f4a044440a835901de0d964b787e4822335ac07680e504ee1e941ac881502221f9435f87f3032e120414e8ad314190d660ca8311061e39041b2427781da13241ac80e510023a1c17882770ebe068440a812106ca19dc0ba436586160c44208435981da0d6440a828b1c221f921acc4c901da09dc4004215812206820e6c1b9005e03b410a81cd1036190440041cd84fa1ffc32581cd127e1e8a13ec6410d021efa109ce130425085610a81b884f3132413b42158d021f320dcc77501da1e140dc802f0f020c2c188830d061e383c26b82af032a1bec68b8b970eca1b342c585db1d0e1d241bc87790eda1e040ca876509920c2c1868221017e409422d8adb071a0f720dcc789037209f43b241b98eea00bc3c085531b5600bc3c080ed0f0a0c341f58cdb07a2114c22c8c0e805f0c340dc877506b21d9401787891b561c2409082790c962c141eb8d1e805f06e41ac8765005e08541b0cfa90ee50d660dc827d81da07343c2421586220c3413e4213902a0a2c3f2406d81da205403687e4837300bc10981cd042a3a4c3cd8105035606a40dc4215842a1a043e24215842a384c0d4830b061a0d6403685c914ea2a1453d8a950a7639921acc7df0f2a09161788076842b0734109c0ed04261e940ca8215102a01b470987e4842b03b47498800842703b470981a90fca0a2c40a8105035606e639782b5013e3a8c06c80210566124c0b4cf650371051617d8053037101b61858311061e172410a402f805e1d24188830d00da176c21f86610df203b426b875e80db05140b4806d0ec505a61868311028a10fc36e830b061e1a840ca8b0115de2c841b0874a828b0514076875f02d2084c0908dab0ec505a607681690ebd0516076875f06160c4418685e10eaa05143ad828b0ea60b8414c82450242138c36e86d70822103c07285c11d5d091611a80ed0ebe0a1c17b8213839a1d2a0a2c1450ead0736188830f032a383a0a2c0ed0ebe28443a982d506220c3c17681450e96065417586b304b61d1c39d86f50c7e18d42d184d2828b0b740c2406d86220c3421f81cd0cc20abc762402f86b2) (q (ReplayFast.packedGroup 6 0x464219806f00960d2c03280c917560d045d040c981d61e7c0978b9501922d1a079c3090c42185430e84670bf6000c219863904d2178c3908cfb098a3dcc2cb8eeb024211442248151029203cc1bf80e31a62008403780a1015a0f4c70583c31cae061c1f3879f183a18ec5aa40f3847a16fa071c59702fe0dfc19781df0a81020e2fd84c51ee6165c041845f08c20e141ff840106960f2c1eb817f06fe01bc19783be810713147b985fb1dd63fb40a8814900ea020c1eb8d751c0e116c0bf84a11941020e03780a70112031a03ac3cb07a60e44037c36501420082031c063068613142f884871d963bec6c48e0701c216c47d78f2f00ae0f4c2c8817f06520dc41d040638be21a0408c84c507d60924031846709b61bdc33e8c9700de038c23284a1010601d405683d30c8e0acc15f82e51cee07fc16b8635151e15fc04b8ff680eb131408c80e30be2119420083ff1d963b742cb837f01e602840538021011207ec03a40f389423c8c10d408387b63dbc04140e39d9617c431684c519aa0d241a5844501060f341e581e30c8e1c4c30e8615057a0b040718347089629ac1bf8031076a15040ef8364810730845d68be9177e187430a8621183630746c78bf480df018c340811907d60924765862d098a3ebc6c98451089234c41ed806f09622a7c51e8a7d13be18740758363151501be6c98d311f5e0ed459c40638d0204641f582490be2000c7658639098a10cc031845f08c20ffc66a834906fe01bc1c78bc118322fac61283cb04e6155461385e30aea163c391406f99aa04640758ba1174a09cc4c3406387d63b2c2f8862d023213147d78d9300de2e6c60c8baf01d6020c22d80e102a6018c5ab80f301860ec45c54083950e01c41e48083076a2cea037cd931d963ebc1f585f1000618b408c84c5071e03ac5d68b9304da116c5d580e100b236b40a986cb00de018c34f8ba50de22d0a136ca3d00e20f2404183b51686030c5c142498be2000c76587090f961bf405a8f2f067e36ac01a83910c2a18841e98be9175a30745fa824904da25f21c8c0a70b2e17c42628e0708b605fc1bf832f1ebd0e3e23a847b10b90e36105821c871718b41038630870f0e1c7a64389843a086c0228200870f065c25e80a90a090e162508e3a87070b14782437f8b0e1614018436586ca0082016ce9d0059098630a862104c10946000825086fb2dd436c87fd18d10de602b840107aa409a1b8c56f0ae200c217dc3490bea11820e0c2fb03810db627f85d886d70cac81f4365840202521b0c6250c5214bc2b94359895a311c024434787fe16fc22f430f828607f2051c141061d027604e80a284f3177c13c43458f623ac219ec4c5204e31bc22d42a985522ffa19cc73509b10c961fc84b90cbd0c461a58460861f04dc010430d84de10ba009c0130012046a185c0130699028e051802085770a6471e41e1922624f416d80bd03c2248a0dac2eb036a2a3c06980c50cc902ce16981a2810f1744043817f01650ad631286950cba18aa157c57f1ebd0ab6084818a85430b8c800413380fa332a06cc09d094204cc06c80e285230b6c0f0c2a70d8506ee3168dbf099616ec25841a98cae09e2007c4cd035212f400781bb03c21422016c6a3078d00360068330800f00b4003428b805a1952002c02d000909f601686d284f300b4375425b805a1ba209cc02d0cb502f605e806d03de21d205ec1390179073e20b8cfc839b2aec7568ce482d701241ea40bd817a232c036816b120e073418f89ce839b241c32485191372055c2de416b80da02f446589930986066425a83ef059202fc6808d2f039e0d144b6816b012e029c0508701004215fc07083bf07760c9431780cc82d70fbc6728381018d02f605e813983de01b205ec06d02d6264c1f784bf120e07344e784e90e660cf41f784bf138e3ac44d48ee512da02a47a68ec30ab2339409c8ead017a0d140e7416b82d601b20c2c2e3030904d60248d7e816717fc797406d816601b40df8992816704d44d080b3026b06fc036409f99961adc6b8809f026a0512059c06d10be02cc4aa868107d6136437b867d11723a244c040b387d60bc412d8f970165096e15182d91172255426c86f7037b19f464b8da9151e3d2c4f6406d927a24540368eb704b601b40de888107d6330442841bd80da096c0de8deb053a09ac4df827787d61e0a135c3eb198106f60de897a84b701b447483eb05b61a0426c889304ab32f437b406d91ea01b4340895480db217c45c83eb05ae136437a86f7192a19f464b830719523a246f3898b01ca01b44c0422385e6192c75c4221846a36a210ac0a9196906f61f584d90dea325418381bd12c9005e00e902b002d080e2658202842724e4183400d801a100a101c6430bd2021a0f7c64f09dd078604f80d8839b19240ad41bd853a33ca0dcc2a31f9506ae34387431b723f3c2ed8121003906961f6827a82db1754138402d852200b4188830f1dde05a637b86e4821f17543bb4105899606f4043876b0c8503be2fa85eb006103b61fc8f768067120c017c4b9006500b6076802d021e205401787a501de1ccc758836481df065412d402f81da00b4400802d01da1e14017810f102a0bc45b68cc9093e326c7ca80e501da00b43c281050fca02d409c402f81da00b408788150f0a00bc07780e5034a20040a7881b08da) (ReplayFast.packedGroup 6 0x16c6e440638032044400c80630d02012c79e82df09a208dc152813d01fe01d417d812f204e0324389807b0b160af41728d19119a407c6d48636803338047658018806b1d0c08f8746804b17343708da080330fac268804b004a006424586510f6a08dc07581210282020c05681b111dd0096025811d00490066268804b0ca20064243803480330fac268804b0ca202d44e0806b0d02136c37b867d019e18743108615098e000c79e82df00320534037808d08ca054c200800b07a6045c32382bd04c101be263806f07a63dcc7d7406f898e3cf409883e101c601ba00ccf3d15022fd40be808d177e051c137801900162a44434811702c105f626382df08a20f6c7d78f7d1c09033e0448b57123e033c03c8a8f105105c66e3838280df05440a4806e82df131479e85f10a8e190c15f8acf02fe0dfc0ee8c9082a7131c24584811e7a051c098814d1dba1194071817f20363d220a6c4c706920f2c38986470062077480e4131898e122c2408f3d08a204c41f08f4902fd051e26383db07be0d240bf813586fe2b72041c2a505be01bc0ed80a7020e0adc10b40358be2131c79e80350b620fb477d8247068601a46ba80828263364c691412f854a01ac07785d3038618aa03ac34b00ea04da07fccd707fe04f42308385054a194431286290ba615741bf80310e260f2c1a180c90b9d03462eb836a80e30fe422d80711b45031655080c4804b120402585d507f20b7c268832504e21b8c08980d1009203fc0358651098e08b422d807104020084674819d004a1b7a08ec4c9033212042ea83f904e21b8c09a903e81a3012c2ea827101a104461f68c20816b00d4025405d9f923c2406640359e7a17c43848f2f016a0f4c2cb817f06fe174c6d582650069016648288f91fb22232025c04b07f21014340843309020174068834f068636242b385f9022230b460b80590d8e33dc23e815f1b2604746c18bb480b30cec6b08d3900b22fbc2a78b9f1c0630e208ec6c719ee11f40b782a882230fe42408d890bf2159c1a1834f004e10142198489028e053461681bf182e33ac5f78d610d8e33dc23e82a902de05c45da8fd716b9034602480c5953e283202ec04b09020fe4268805d048e194202ec4d1098a012c06284810d02012402e802f009212041fc84c509a219441338a0d09720b1c16084271ace191c2e8817e818b08b4328405d89020fe432885f10221012e025848b00b901fe03f80c506aa1dfa062cc1106de2d4a03fcc01180e0d8c5a84075814e0d241bf813101a1017603f805d0096057c262868105f60314703846108ba0dfc2008c2d1792305c03a811d176a062c302860f187a30c4205835f0a92196203ac0a700ea3d7a064c4a106fe029c0688f5f1df204ba062c07f05f6017402584c50d020d0c1a58049019205f475d80f30bd60dfc06283b50f9d03165c880c5173e0f340a983c282fb04740378f4f0311054e72b821a826f015c03740c985f6029c06485eb02622e440628b9e81a30344690413186fe029c1e683d7078604be389832f006103461598e208193029c262838508be03241ff832f06fe00c41e283cb0e2501fe02e804b00fe028c0508b9101a20fb40698c2081a3012c02e807f014602845c88137028201bc0678f4f16b901fe025805d01a204bc1f6832700fe0e8a097c681009604f402e80a71722034460b8aa1153e30b426281310be2115c258812f18160d4c0e2833d120504c6025805d014e2e4406884c51c0e033c5ae817d02620db415a40d1828204dc22c83430692034403783cd0f9d03460538b9102622d7406180d1173e0f34610413182fa0d82097c3ad007a3ccc610405d8096134402e80ea81e7066c7dc40eb80d6118417d84c500d6117c1ff837f095e0e1475d834306960124075806f00be0f341bc8d75078903ae03582fb098a029c03a80c9870a117c1e383ff06fd01d601e804703110176268804b027a131403a83430b620fb4703805d01460284328824701071284075407589a21a04025813d028204dc04180751efa017402f8d75023a3d3c06440eb87b232840bf40c9898a0644305845b1fa6128432883d3005a191c159821680bb01740054075898a0f841ed80750ca1020e02484d1009604f40a0845501060214262803b00ba029c0058d250046086c1d984b0810704f40a081370106028c03780a1079a3f4a041c05d014e002c59c406b8be2194202ececb0ca1012e02e84d1009619441f687ce80bb03cc134804b0d02046426884c5086601ac23385f9000619445da80eb07ce308426d80830dea2f2406b80c9182e01741a086c70ce61bb40988edf0bc503ce024804b0d02046426884c5086601ac32883eb18422ed454f80eb01062f240648c1701e630fc3068447186212c41aa83ad181503ce02e83410d8e19cc09782a881932a7c024844b079a0ed45cf8b9101863dd2041ca9f009211442268c17075a302c1ab8f7480d7012c268865100c72704616404b8d02018c0258343069e17ec00184c51ee616447f682690c72046421984871c0e178c1b887290d9201ac5d88d3b175501ae4908603062e03c441040659aea3be2025c06306121a0404186210c2a18742fd8003086618e413485e30e521b243958dc5098a3dcc2cb82f91dd63fb4079878705120a1c11d837f01c6012c1eb83d300d611946ba81ca8097)))) (q (q (ReplayFast.packedGroup 6 0x26040a482db02fa260c1f584d90dea1cfc73e8142829300544a581479f4e0a9470988b3129e0fac0a44015923224740bf82d9002a21841f58209104a136442286f50dee020c39f80c7028d005610482d9030a020c23880150dee225c063892701fe246a0c2c19909a2061c2388477030a01b20c3c4d11142005437b8957018e061c4a680ff00d9061e012818582ca254a0bfc07b123905f63258e9e82f70fac0f584d90afe1bdc1138f5e82f32a3c4f68097055d05260a484d882ef002c4a7414f897a37cc0a781ac82e3325c33e82d7151e366431a809701ca15fc28d416f9cfa21a20b6c25b04fa0fdc1d58e0e82cb28340b0c04902a70fb4048c0910c890546238846910fd0536238846f04f621f20a4cf570ded051e73e885682873ea44be4141854a124c2ea86531d2a18ac31282391c4501d67e48074827b17547dd41398106253a098c98902da261a097c4b900dd047e162823904510476105857c820f132c17c8d071c963cfc32340f781ee041c010411b838e0724358411783b60082088c8570bc2217a086c2d70a6d035e414887301e2218a003c0d7000d03fe23882e90bc22e5a077c67b0cfa1a0c39f86f70e7a3afc7ef84d881db07cc6bc40eb8b922f7206fc2e301bd038e78b896081bf0bfc267817881b70b6c74740d3841a0302067cd771fe6046a03fc07f0235032617b8184818f0a6411040c593160c1c47a407985d6164a032c2991ead014602882cf00c9018e2fc82f5032e0b8414c8079046a3cf415d8063041e00c40a480d51f6a0434010825f041a022a060c2f51ab9019614c8064817703cc01040b78686025205ac83308f623c203ac07508f611dc4cc40a38dea02562628ede812311fc0484093820209fa045c25904a10226317876e810b11b4247408380160782040c381050901ee16c822280f30bd40bd407385ae16e2037c2d704e9019616f816480bb326c15f809480671314024803280b71b341bd40419a2605da01fc0b1015e04e2017c1f30a0d00662628032801700640178e7f003200bc045800b00320a8c240846707d6136c37b8c9700f5002e01780190116002c00c82a7005e0b6c18282c105860fb4506803e8017006415382a3005e0b6c7458641098a01041a18fc90b62381c2808fef060a002c7d782bf03ce0bec1bf8218808313140178019054e0fac02083f9004e016c5408cfc80b718bc1bf867080832104642403f908230b2017c019005e18846f58019005e1884245846705b600fc180903b05ca3a9446b8e390081012e0b38b4280831aec41c88d72072246a01fc01905e200bc3108cba805f0064017803f00820bbc0dc820705b637ac14e860b054e3624257804a808300fc05f8040807f00bc1a7801905b610cc01f805b001613141a18e0700ba01846a98093010235d410b815f054e3a7412083ed06fe150c5c282930d5634dc69c8c0d01a62e1a02ec02f007e016c1a180190c820b6c7e483ed0752181c2b7806f00b9016e00c802f1d0e132401f82db068602ec703805b1f1e3ff40408217007a082c1b883ed0741016e1788343098a381c7e483ed1ece0ea419386070ade362477d835906fe1284200806900e60192020c553003100fe2d8802f80321a0416d804900f20bbc04182a7010a00bc02082070bf2050c75d818d00be00fc7ce404180321a04024807901060b6c1778085005e0fac74384d90dee0a9c17781b9040e0b6c26280410f163cd46db84ff0bea009c2af805a808302dc26280ad040e0f5c2cd85951c0e00c40358041031a3a6c03f8fea8083048405181b1008225244414085840e3e84042803b1efd00be66f82a705de06e410380890796131429a802f1f32361c0a0818c8113141c15382ef018e02242fc853502863aec7b5818d007e1082044c50705de081c7cc8db702821cda041c01900f20bbc0dc820705b60224041830120760a34305861f037e030402483eb016a33c2060c3cd098a012c257845a816b30645408b5518360b441ba8231126a20fc0db88d88107337c28385631bd60a743058cf91ec501e600c8641016a02b403c8e8707d6235c80a8e7680f30064340864100920fac0448083033228344208b57123e01e441c40b58032190434080b51d0e235c44b81b5124d02d600c8681011203041f184c50c823eb4041c8d71072136437a8897124e0754076892080ff066c06d407b92423ac448c407590ba11d442d406f9aea01a4188406b843a14e410b405d8a22167c1bf838c809701742628d8900960124168406383e6054435d405d895a08fc168405b9db2189a025c23f08b6117c1a580de80330064062801900b63b440258f3d05be1a0421981bf15420174233848b090e0fac26d8c210dea1bdc33e808900c62d7403586230c1a18645ff8003187a19d45f78de90abe407412f826306fe32ac0b8406b898a3cf403580cd0e2630d401883af069201fc76f890280d707742c390230762086a02ec04b00b600640df8aa1153e32b476884c51e7a30b402e901f13820a941f584d90dea0ad42e980cd0e2603bc01880030c520d242af8f9f1dbe23fa01ac2d70069016e340805b08ce122c1f584db0dee19f445989911b422162031c9cb119a368443c405b809600640b7824107d6018c6168c2109b20fb437a89c1203e325439f815f054a2ffc30b81f920622fbc47781b30c7a) (q (ReplayFast.packedGroup 6 0x65417390031dc60ac4358812b007e15e2031c06d000e135c37a8c951d96078478b8eb71e4e2582003c46700da005c1528007115611a423a88ad1152018c4578343012a1da2003c0071d9607842348eb712d5001e120801702be0b5c1f584d90dea1bdc64a867d192e36646f3840b0f8625e47e780071f9901d6268865112e225845ff83eb061a3452038c5f9061d018e79e85f100c63442036c1bf11a901ae76581e080c702e40654055807e0812027c5c12009012e11a813f01ee00d60ce80d2802f005c120802b00a2090401580170372020c0138071106a02444344027802e09040158027010611c4005862d05be01c401a8235195a2a7c543808d0dbe03b41304035802e1a0403880170016055c0418471048200ac0dc80270c5a0bf465582df040e012c05382810b3200d40938a5717922f0478382cd0c2a188409a4035893200d437b404b85fa0b7c1039033043a01ac10b838b1e0e0dfc127811f00ea076c129808b19ea38540fb872d009500d665e888c804f005c120802b037213443288f5b09a2090401581b90ca201c401a80270866049c0ab8bc8806b090401581b900e2013c013c083002d007e0ca84d70dea325437b82eb1a2e2e5c7e68fcf056215d42a685dd087609f4707808f0755005e01a80c5002e009c7428e11003e015407d8ee505c2065c120802b12c20bd411a8299041e035405a820d004207cc6bd86df030604842ed8d8b122d015626882952071007e120802b004e3b940628e8500c63b2c0614017804e031400f80bb03c23b9403882410056005c06880551e163adc063806d08de400a00bc24100560bbc15182e1032e01c411a8ed5041e03543bb80b5002e08342ed84a31af604846c5885280ab034475b8055018e1842068c12d109102ee00f8027018a3b94120802b0c823ec403180bb018f0bac173886e817702ec1f584d910a61bd439f8ebf0b16213c7e48475109902ee25e84d71dc61bd40568fc310a6131404a85b1069602ea00fc027018e078423880c500e2090401580790b26126481c82ab0dea1bdc36d8c970c66170400f8a1101a1007e09380d11daa1ddc4bc801f002d034675b8966818f009c0628ee5048200ac3208fb100c6030e25e827712ce258c17584770b9a131477186f51dbe02b41a1834b1f8602ee02480ba804f009c01ac0c31095009e0618027018a229c012896d12d611c424c85d520721bdc01a8960818b01c406188e2806b0a640b840278186009c120802b1d9625c2013c0270186229c01a802501ca04f44b5402780e2030c446807101861344012802711cd030e12081b9005500d616b8034816b08d4060800104bd012e19080b502c6012a05acbc517862ef45a381d7174102ae4248e7d10a501ee0b7887880eb0b1411c80cb045501c612081bf005501b643e8f8510d5015602a883680b720d478b886880ab21b47c2887e809f23fc07f8908806b03bc654402782ca009c3288a9e804f17c431684c51e7a17541fc8481004e2834089807101a21454018402b802a0074475804f005625fc16d80351c1225f474b8f850c96260a01ac0830057252c00ec04f002a01d403d80ab006a00ac16c8083003a015402d80c70355016e16b8f8505d626241f580ef0f72175479884d903d6346473b8a8f0632261c37d85a1018611bc02d405585ae0bac0ca846907ea31447718d17172e285c70786f70a9a17742bb808f0562160c0d4401d81063e1416c801d00da015445b82350ca501b674984e5131100767c282eb08d2400c5cb81210bb6007403640ab806a00ac16c808307d6136437a86f70e7e39f447684e5018e221a01ac02b11ee384c04183eb09b21bd40628c951e2e2632015c8df0056255c4a983eb02161364087832502860782015c0ab006a255c75f8db90a9a0bac16b819f0f7a0fac077858d09b239dc50d8a8f1b3203142c1802b01d2253401f82788157384c450407b80f601d2048c3eb029101d60278015129e01d416f88ef012226442ea8e95064a40a2048c2df0106002c62890290dee031c08188b280eb0054027894f11de020c03a82a507d610bc4c285f3020d01d6090812d011a2612036ce131161015645d8f851161001e02a80071951013e036804f10aa00544758075130211c403c903913063b544be4075809e002c4a5406d92fe013e00a817d009e20cc151807b10c221141f5800b1a2a136408880910de9013e03d804f015602d423b847b08e202ac16c84d1010601b44ab8075026206ac06388a080eb11ec09283071ec21a1c2c580750baa12e40378271116902d615184d7016a031637b86f505460b641768235018e39d445d40b589ae1bdc81c82d902fe06f445840ab89a202ac238847700da020c7d88952815740e4055808300f2249a055c4d70dea32544ab82eb172e3f3c2ed8121003a2532048c2ed0155013e03d88f705b2013c443802511e612e4062849909ae136447a80b507c60242062c02511e61bd437b8c95018e01bc06280ff11d9013e15182d9032e0fac46f8083035e3d3405480ff11e6039407d88ed08260bb411a85c11ea2097c7a982110116013c1c485251bc905fe81c894c82fb20e400a817d11de253c16f808308e222cc0bf83eb09aa031c37b417fa07226120bec681129d0526096842e828f065c0b241438dea1cfc73e894c802b00540a3897f1d0e) (ReplayFast.packedGroup 6 0xc60158013802606fc0194013806200cc00985fd00d5004e0098019006200cc44683eb09b21bd464a83071e4e2302019c019006200cc2fe81388067006400988b2806300cc0df8030806700cc00c8858806700c400c80071e7600cc0438074806700640038083016a004c04388c880630064018808300b900c600c80b5099600c417e815b1b7e167479385ff0c12181c01c8835120a001c05c8033040e017c7d24039816a0b5401c83eb09b2286c37a857f192a03f47c18f1708de26d201cc091136d00c600c8013016a0b544c884b9007220d44468799000e124c0c983eb09b2286c37a86f70afe160c2c0867d192e043408e80b30c660fcc0bd83fb01321714367832b0352150c018403990b2124c01c80971e4a22cc4c785f708de1bd437b8c951faa3c5c5fb805b853e261201cc8b3011e2a3a009c01300160064036401380b6004c00c8fc501be253a009c01900b60044268829503c2090400980b512d5004e25e81970ec23d34054801301ba04dc2dd8d0500723cbc1e083ed07a603c2008c011000d016e00c805b0d02253c6df8f270bb6212c471821312c1016e02d809399ce001a042c681000d016e00c805b1d9605da02dc4bd032e0784049801909a20a5426b86f5192a1d8404281bb1b7e056c79380dd01c2182c3048d8500b5024e25e81970032001c7a680f50376021605a899080e72164459898f206a02cc248832301ca025c0394077800e20c202ec0071095006675b801880af001c0028846803303a402b8019002a082400dc5fd112d006601580570032017400581e10bfa192c16a808509321bdc64b86350afe01dc44180a9097a236c718864b05e6132c10186a5038600b400d407788e240e476b891a80bb015c325864103c2237c23890391dae253202bc0db000e2112008c05d01ea024c02b8011013901761508077057a0b8c0d380d9191d015e266810101ea024c02b805c80fb01f40d6404188e201042fb40eb85a609040e986a3208203aa078c49b168103ae126903481a703ac4db40cb81a622ca045c5fd00f2223203ac02b0cc6264202ac02b0cc6267a025c297009500ce25c808a804f0b740a7401d82be009a00cc2410039001e02a800703c2058400c400780ea00cc00380550196069475b89508197032c03a803300aa06944bb86e5000a256c16986f5018603da077c3e301db136437b867d192e03c2065c0750066015400781a511c901d60028055001e00cc2498007054e0d3c024801903c211bc2fb86f700ea325c33e80ef09720f9416b8a1b0c6604342c185c107e60fec1fe8179003e02e418c832b12ae017c07180cd0666409203acc970cfa12e44708075021a1a640768c4080eb3f544704033800e0154749800f00ea0a9c24980ef115e032c0f08edb0065032e00380551d26124c15380ef115e001445182d5001e01d407c88a907da032c07e40f9800e01547498493054e03bc457800511460b54007807508de03de50b8583003d03c60bc810c8197095c2bf80ca81df0bcc325810481db07a40bc40e98c82078202ac00f01d2239c002895d000e0fac26c82d51436254c37a86f70b020bbc15380550d5e22aa02ac95d192e0b54319867d12a61f0c5478ca901360264073824300aa3adc4bc4055992a06541758fcd00aa1ac2074c345000a2432047c3eb1dcd00fe078808e800f00fc0f0800700db3b2c4a7403f801e238c003806d0be636fc4a740078dca00144ac8007032e1bd437b8c97007e0594758896a807f25c400788e3129e052c01f40e388de1bec36686f50db610fc6a7837681ab272c33189aa81a700ac7ec899081a33ac446140a38e861a1c37b80a309ad001e453800f000a238c4ac82d307d613644a786f50dee325433e81a319523f6404b80e512d63c940248019000e3c9c00788e3000e25c47e78493053e3c72065c7330186285a063c8fb08de23f2062c57f01f9030e64a873f01470c747e740878332133c04482ff010e0bfc05c807680e73d7c66e404f897210ac21683fd065a070201dc99503d201ca01bc46f0d2a013c269400f801e06fc00a80c3014612e4249894f054e0914084832d032200dc01d83c107c6136403986f6818706fc44b40bb828a03e40c540b982120cb427540a3801e028c0df89528147028c3da80b901763a1c4b540bb817602e40df8015132225e40f082f1099a06840908fa912c608cc73e8d6f1faa1d0a05dc8ab017302e40df8663002902e60df80a31d0e22ca051c1bf002a028c2b440b58e6a3142058c8cd1cfa2302051c46903c1023e23481f0811b1bd439f80aa8117066c1fe8760800b0904002801c80e301c44db4075910a3a4c4714005802e0744002407185ce3e140968611139501b60488960800b0014709801680c70d0c051403f967e25c2003c0e312d90016036800709ae1bd464a8017054a001401f88af05d62e5c7e785db024207f4452812d03c2122c0ec403f89ae1bd464a8ecb03c23c5c79388a4800b01b400384d70dee1bd400b82a500c600140f0803f046a1d6417a8e7512e100fe26b86f5192a3c5c37b8c9712ce0fac0f58de705ae148c00f400580c601b40038017054a10cc038807505b2135c37b8c970cfa1bd464a801702be379c4f682d7151e36a4291809b013208c401f896712c60bac5cb8d171f9a3f3c2e180b1000900fe26b86f70dea))) (q (ReplayFast.packedGroup 6 0x5401b8493053e003c00084d70dea33cc446813b055a02ea01bc027006e007601c8083003900e600985fd10f100de00a80270057135c37b829f09263f545fb40278026000446640218002003c0df808a8037004c2fe8852802b003c00a801b09ae1bd437b873f0cfa008416980271d1202cc7ec8e7d012e21b40038a170afe32d44db40218002006c26b86f7192e1bd439f801501a239f401540158002003c26b86f70cfa00841698e89016640d47ec8097002a285c2bf884f196a035a00ac015000e000400d84d70dee008401382d3192e003c1348a171bce148c00f802f9bfa00e2010c001004200ae041856911550086000801b0056046426b86f7192e1bd464a800f0ad220b4464868b05aa285c31988910afe170414e824b1156066417a820705b632d416880a7014208ec029802f004100ae0038001001e15a414d88c88037004c015801b006e035200dc02b0036009a01bc02b001e001c016c2db04aa135a015c0010026234c0f280b5002220ba013c0830022135c37b867d1d123f64427401b802617f400d401d802625c200dc03f10fd0056007829b000d000600c8001002a007400d8027002a0074000868111c1009e0008015003a01e404181e112b20fac26c802d0de9006e009868112bd00060008015032e0794015847103c2020c0138037002a00ac238808303c2006c0cb816508f607941f584d900c625ca015c2d5002a0794000801b032e003c26b8a170dee15fc64b82150c66171c2e2802b03c2009c01a803782ca239a01ac4d70dea1cfc64a819505d63f347e78ebf1b72046c05781230a9a15d40b6402b8056003c00a800105aa006c50b857f042a1ce4487402b85aa135c37b8c97001e000450b857f042a065c01581e1006e059401a40378002006c007829d09ae33cc37a402b801e0054000801b09ae1bdc64b82d5142e15fc10a86f5192a1a2c01a802b11a900d614e82d50c66170400a81e505ba003c17784bd003a057c4738df306061adc55b877b0c12033a016c4c5097a02dc04a8049069603cc0994001802a07940cb800108e2020c0f0816512d5000616a8015003a065c0078a170afe0004016803502ca25b201ac01b002a003c00e82d5142e15fc26b8001005a1bd436d873900f2238c0cb80fd009202fc2668d011f8633f4044812107e6110419983e1019a0cac7af80a503022582016c4bd05c6081c0548e31005a087a000c01b09ae1bdc36b82d5142e15fc00a81e5003a057c007896b01060b8c10380a91e9a087c39c80d3008a000417a807e803700540f2815f032e006c01a82d5002a126437b8c970c6a15fc0078013042a245a01ac0bd01060594019c01312f1006e009868112e1005634080570d02006c00a808500260fac26c88490dee02341748c9703c22c5c75885db03ea213a00dc68100ae0fac04286811096003c00d802b00660c6c0f04033802a0b5450d84d9006a01da015c2dd013d006e042868109b21bdc64b8eb1109d00660df800e802b021400988530026021400b886705aa003c1038f210afe0fac50d40118106001a007c0190332003c008802b02ca00540418954802b0064007801100360052015c019002a00ac04186e50dee19f474488a08057006400a85fd00650046007802b003200540cc8209002205940f08739129e006410480c91309004600c800f0412057c02f400f8056006426680150332004401b800f0106015402d874f104a0fac0c982d309b21bd437b873f0cfa325c73e80b3206a215c04b809b0132039c792804910b607ac319829d19fa11bc2c185810b8217141f981791c1e0c640e783ab0352038c19b828a80b7006401b8225001f003c4224055802200ac00c801507d6136437a873f1cfa01547d489890cc622c202ac019002a209401f885c806f2164015801100aa00640cc816503c2134400980550032194400a82d511660fac26c81eb09261bd437b857f0e7e19f40398e7d00b600da02ac3eb09b21bdc33e80ca80230064104801900222162015c0190332004c03288bb00d600ac4d1816500a901ae009801900ca22ec26680150332001c041803f07d6267c26c86f70cfa02cc04b8f25009233f40bd832d048a265a032c0130412265a025c8350bfa23e201cc039111a019447f403991f202d4482402b8056004c45d85fd10c1006646b80190072020c0f0806b07d6136437b867d0096051c450406b800e0fac26c86f70cfa012c45082eb00be0b7425e83eb09b21bd468c858b1cee02b426280b71da60124079807c80bf00ac42c81e51321012e003802b1d12211201cc3eb003200ac16a8a1b09b200d62c186f50186007a019c02b016a22da00cc0130032020c4ab4019802600cc4cf83eb0056255c16a8a1b09b215fc37c8679003221842fe8471024e22ec07e8f4d133603940b94019802600ac1f5801909b21bd464a8f17131a0a7416a86f7192e18cc2e285c10cfa286c2c0858309721f6c0ca8093092622ec5478d99021a026407283f302f63c0436783191336038c19a81a880670fac19c802a8063054c4684019932e004e0098017006218b400282fd19560064103815b1b7e167415285ef0bfe18247a3805f045e33b47bd818e80330b7c14b8035009608d4706813f022d004e0098019006623e47e280308067004c00c803107d613644ac86f50106325478b8f271349) (q (ReplayFast.packedGroup 6 0x3e2401a80030781001e00f8167004e2d52001c037006600fc0f0802d000e004c30e8609000a000c004843d181a30440078b53007a18040254009977a2f0c00b8bbe800f00b401f80330e0e002416382c102aa0a0c0034009807e0104016800b00123ab40248052801700fc020802d006a0d343a0850b09fe011c006816a800f00b40208e570066276415c82c704ba00540118a70800b00fc0028021000e0e5400586210031002e0248041000a0084003800b006a00ec02580690035002e00380110082001401980490042004c022804b005e0134034800b0e160c4c1dc82f70056355a00dc043066213dc2818028800b010400380051cb2365c0ae80471aae00d40b54011807e0044003804100660564756802e8023001c02080430662140c6ab8049007e00441dd8039003500460cc801a800f356c020800708a21c0c6cb87070a1e355c0248010803700cc0ab4001809e0094000800f1799006600d805100aa00645bd401b990e31ec00d8b7680ab005c0284053805e004402183310a0613fc185840280a331fc0078b72809f2d2c5a4801d16990016279800480230044002404d839a0012025c1ed0009011e6978004808b137c0024041891a001201fc485000900ee25f80048073130c002403787de001201ac4b5000900ce24b800480631294002402f95760012016c495000900ae2f68ffa804f2d4400e8b58803f00ac013801f003a2d92015cc5716c6000462f402796c2003c62c402597a6007c5e74023907a24cc147892a804315845cc400186de000200fc369000100761b3800080370d8c000401986ba000200bc35b0001003e1b98000800f0e940078001802a00041f784b5000e0f3c4e24007802a0004003889b063e240c164898e802b07bc002401389de0012003c0130d02001a009c1ef00020fbc25f8049070e25a2008c4b5074d003e007837d0db21372007c37d001e0da41a88b70801f2dac1ae8c6a8017008c18a82cb057201342bf821913f5000600089c2800f00044ba4005922a000600781bf0002001c00b800f1d7a006c00a8011003223fa000c4d10026001c0028017001e3af4328800100360054008800b05be3e140518c9711820b5c4f681410b0601c4234801e8037003c0038005040e005c75e82df002613443288a9f1542030200ac007002e003c0028ebd05be004c00a8cbd0d0e01444848007002e00440078ebd00263c5c4dd4015800e005c0078ebd004d001e00380151219001e0188007003a020c017802c800f007400d8015001e001c00582db00423a84012802d1fc2119c01b80c6804b005400e800705b6003c0108ea1000209ac4444021803a003c00382db002a000400988bf197a05a200ec0151255006e00a800f0062006c01089a707d600ac4ae401b8062005400d802d000e25740128846803700c400a89a7004a218c018801b09ae1bdc33e82d7142e325c6f380150a461bd439f800f002239f400f89a51bfa0072018c01500022262010c01508ee11a40088083108d00760008058803700540008013136622fc4af808308d200b44d54015802a006c010801d03c2020c01884b900de05a2018c663109e023c744401d88de11c4233802f003a00dc426402f88de11c4233800f005e00dc1f5802b10e100be219800f09a20fac14a802b8b6e1362010c02100360054015808303c2000401784770062054c23d88a880630004455402f8002208a015c47100020fac41184d910521bd401a873f1cfa209a010c01b002a0084331802b0106004c01981a5170100ae233801308e211bc0a8814d10fa12e41f1832301d900860008013201a20bc238847b0062078200dc00700360a9c015401b802a008401c82d3002211bc233800f003612e401b83eb09b21bd437b873f0186325c0868e7d120618cc253817b083626d409d85c1009d006e00880070002003c00d83eb04d2136437a86f7018600ba01cc007001e0a440108015002211bc2338013007200dc4e24039802a00442348013139500de25c832301de09ea010c015002211bc003800f00420a4400088c705aa0fac0628a1a804300840088469000e000400788c905b63a8413588908043003c0038291004d00762388469109d006e0088469136e006617485e107d62c5a00ac015004200dc00c84d70dea1bdc39f867d1d12006c016801d025e078200ec0130155006e26b86f70cfa3a2437a873f0026017403d808280330054010803700020b5426b86f7192e18cc2e0801903c20fe425c8481193240fc02381150336059200cc0150042006c26b86f50e7e00dc0008e7d104e01e400c888a803700540108037003a006c01b8001002620bc462828f05aa00e404188ae8073004c000849902521bdc37c8041192e19e446886331e5205d200ec015004200dc00e8026806f00dc26b86f70cfa40d464b8fd50d32379c2e08243092603ac5f140378022001c000800f0026135c37a873f052202c2010c015004200dc169829d09ae1bdc33e80b3012e00b450b857f0075006e016801b03c20fe424084b9021a34f2016c02d001d00de01080350002225201ac29d005737ac0074021806e00ac01084d70dee19f47448c9705aa003c02e8a171bce020c2e3801f037e012a010c0370056000416a8015080a20a450b84d70dee325c31985c70b8a00840f080351dd62232015c0150056) (ReplayFast.packedGroup 2 0x6200dc00086210c4600b401f804100063084618801d001e302c0408b5c800700dc00086210c4600b46108c31002e305a000c037000218740094001800600b400480050002001c019801510790026004806700c2012a004c033005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21760 : (runProg 6 (evenMask 217) (s21760,get4 s21760 0) p21760).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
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
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h46 h47 h56 h62 h64 h80 h84 h102 h103 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u56 (R u24 (R u8 Z1211 8) 24) 56)
  have u22 := (R u56 (R u24 (R u8 Z1217 8) 24) 56)
  have u20 := (R u56 (R u24 (R u8 Z1220 8) 24) 56)
  have u32 := (R u56 (R u24 (R u8 Z1221 8) 24) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s21760 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4535 u32 32),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z988,Z6014,Z988,Z988⟩,⟨(R u109 Z2122 109),(R (R Z7444 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3080 124)⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z5046,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1406,(R (R Z6318 u16 16) u80 80),Z1406,Z1406⟩,⟨(R u124 Z2271 124),(R Z7790 u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3456⟩,⟨⟨Z496,Z5248,Z496,Z496⟩,⟨(R (R Z1653 u80 80) u88 88),Z6593,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2507 113),Z3764⟩,⟨⟨Z601,(R Z5515 u23 23),Z601,Z601⟩,⟨Z1848,Z6894,Z1848,Z1848⟩,(R u62 (R u56 Z2736 56) 62),Z4167⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4905 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1147 u88 88),Z6108,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2179,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2179,Z2179⟩,(R u124 Z3097 124)⟩,⟨⟨(R u102 Z283 102),(R (R Z5088 u22 22) u23 23),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1451,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1451,Z1451⟩,(R u109 Z2314 109),Z3524⟩,⟨⟨Z512,(R (R (R Z5333 u20 20) u23 23) u84 84),Z512,Z512⟩,⟨(R Z1737 u38 38),Z6645,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u49 Z2526 49),Z3852⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z5572 u23 23),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1865,(R (R Z7173 u16 16) u80 80),Z1865,Z1865⟩,(R u56 Z2841 56),Z4227⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4945 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1307,Z6180,Z1307,Z1307⟩,⟨(R Z2211 u47 47),Z7515,(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3258⟩,⟨⟨(R Z347 u72 72),(R Z5127 u32 32),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1491 93),Z6428,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2411 109),Z3641⟩,⟨⟨Z547,(R (R Z5375 u20 20) u84 84),Z547,Z547⟩,⟨(R Z1791 u39 39),Z6741,(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2574,Z3881⟩,⟨⟨Z776,(R Z5710 u32 32),Z776,Z776⟩,⟨(R u102 (R Z1972 u101 101) 102),(R (R Z7300 u16 16) u80 80),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,Z2946,(R Z4332 u22 22)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4978 u23 23),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1356,Z6264,Z1356,Z1356⟩,⟨Z2239,(R Z7711 u64 64),Z2239,Z2239⟩,Z3333⟩,⟨⟨(R u65 Z447 65),(R Z5209 u22 22),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1532 93),Z6538,(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2469,Z3722⟩,⟨⟨Z567,(R (R Z5443 u22 22) u32 32),Z567,Z567⟩,⟨Z1827,Z6829,Z1827,Z1827⟩,(R u113 Z2613 113),Z4104⟩,⟨⟨Z929,(R (R Z5972 u16 16) u80 80),Z929,Z929⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R Z7403 u16 16) u80 80),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,Z3018,Z4431⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4568,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),Z6022,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2151,(R (R Z7451 u16 16) u80 80),Z2151,Z2151⟩,(R u124 Z3084 124)⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z5060,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1410,(R (R Z6324 u16 16) u80 80),Z1410,Z1410⟩,⟨Z2277,(R Z7826 u64 64),Z2277,Z2277⟩,Z3463⟩,⟨⟨Z500,(R Z5267 u32 32),Z500,Z500⟩,⟨(R (R Z1658 u80 80) u88 88),Z6602,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 Z2511 113),Z3773⟩,⟨⟨(R Z613 u80 80),(R Z5525 u23 23),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1853,(R (R Z6938 u16 16) u80 80),Z1853,Z1853⟩,(R (R Z2782 u120 120) u126 126),Z4187⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4910 u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1195 u88 88),Z6130,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2184,(R (R Z7471 u16 16) u80 80),Z2184,Z2184⟩,(R u124 Z3103 124)⟩,⟨⟨(R u102 Z293 102),(R Z5092 u22 22),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1460 u84 84),Z6366,(R Z1460 u84 84),(R Z1460 u84 84)⟩,(R u109 Z2320 109),Z3578⟩,⟨⟨Z522,(R (R Z5340 u20 20) u84 84),Z522,Z522⟩,⟨Z1754,Z6660,Z1754,Z1754⟩,(R u49 Z2531 49),Z3856⟩,⟨⟨(R Z719 u80 80),(R Z5602 u32 32),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1869,(R (R Z7192 u16 16) u80 80),Z1869,Z1869⟩,(R u56 (R u24 Z2847 24) 56),(R (R (R Z4254 u20 20) u22 22) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4954 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1323,Z6200,Z1323,Z1323⟩,⟨Z2219,(R Z7560 u64 64),Z2219,Z2219⟩,(R u124 Z3296 124)⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z5141 u32 32),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u93 Z1495 93),Z6444,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2421 109),Z3649⟩,⟨⟨Z554,(R (R Z5411 u20 20) u84 84),Z554,Z554⟩,⟨(R u103 Z1808 103),Z6769,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u49 Z2578 49),Z4051⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5733 u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z2008 103),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u62 Z2965 62),(R Z4351 u22 22)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4991 u32 32),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1360,Z6288,Z1360,Z1360⟩,⟨Z2243,Z7733,Z2243,Z2243⟩,Z3352⟩,⟨⟨Z466,(R Z5216 u22 22),Z466,Z466⟩,⟨(R u29 Z1566 29),Z6552,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2478,Z3733⟩,⟨⟨Z574,(R (R Z5454 u22 22) u32 32),Z574,Z574⟩,⟨Z1831,Z6840,Z1831,Z1831⟩,(R u113 Z2617 113),(R (R Z4128 u20 20) u84 84)⟩,⟨⟨Z934,Z5986,Z934,Z934⟩,⟨(R u56 (R u8 Z2049 8) 56),(R (R Z7415 u16 16) u80 80),(R u56 (R u8 Z2049 8) 56),(R u56 (R u8 Z2049 8) 56)⟩,(R u124 Z3026 124),(R Z4471 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4651,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1128,Z6030,Z1128,Z1128⟩,⟨(R Z2158 u46 46),(R (R Z7455 u16 16) u80 80),(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u124 Z3088 124)⟩,⟨⟨(R u65 Z221 65),Z5066,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z6334 u16 16) u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,Z2283,Z3489⟩,⟨⟨Z504,(R (R (R Z5317 u20 20) u22 22) u84 84),Z504,Z504⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6614,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2515 113),Z3797⟩,⟨⟨(R Z617 u80 80),(R (R Z5535 u23 23) u32 32),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1857,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1857,Z1857⟩,(R u103 Z2827 103),(R Z4196 u22 22)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4922 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1254,Z6144,Z1254,Z1254⟩,⟨Z2188,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2188,Z2188⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u8 Z305 8),(R Z5103 u23 23),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6396,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u109 (R Z2328 u101 101) 109),Z3589⟩,⟨⟨Z538,(R (R Z5347 u20 20) u84 84),Z538,Z538⟩,⟨Z1762,(R Z6688 u64 64),Z1762,Z1762⟩,(R u113 Z2551 113),Z3868⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5616,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u102 Z1963 102),(R (R Z7196 u16 16) u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u56 (R u24 Z2856 24) 56),(R (R Z4276 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4960 u22 22),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1341,Z6216,Z1341,Z1341⟩,⟨Z2224,(R Z7617 u64 64),Z2224,Z2224⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R u8 Z366 8),Z5156,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1499 93),Z6504,(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2435,Z3668⟩,⟨⟨Z558,(R (R Z5421 u22 22) u23 23),Z558,Z558⟩,⟨Z1819,(R (R Z6783 u16 16) u80 80),Z1819,Z1819⟩,(R u49 Z2588 49),(R Z4068 u23 23)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5773,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z2012 103),(R Z7361 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u124 Z2986 124),(R (R Z4378 u23 23) u32 32)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5002 u32 32),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1376,(R (R Z6306 u16 16) u80 80),Z1376,Z1376⟩,⟨Z2249,(R Z7753 u64 64),Z2249,Z2249⟩,Z3422⟩,⟨⟨Z478,(R Z5225 u23 23),Z478,Z478⟩,⟨(R u93 Z1582 93),Z6564,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2486 u80 80),Z3741⟩,⟨⟨Z585,(R (R Z5463 u22 22) u32 32),Z585,Z585⟩,⟨Z1835,Z6850,Z1835,Z1835⟩,(R u124 Z2668 124),Z4139⟩,⟨⟨(R Z960 u20 20),Z5994,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u102 Z2067 102),(R (R Z7434 u16 16) u80 80),(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u124 Z3031 124),Z4491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4671,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1143 u88 88),Z6080,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2170,(R (R Z7461 u16 16) u80 80),Z2170,Z2170⟩,(R u124 Z3092 124)⟩,⟨⟨(R u8 Z249 8),(R (R Z5075 u20 20) u84 84),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u124 Z1443 124),(R (R Z6342 u16 16) u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u124 Z2288 124),Z3498⟩,⟨⟨Z508,(R (R (R Z5327 u20 20) u23 23) u84 84),Z508,Z508⟩,⟨Z1712,Z6632,Z1712,Z1712⟩,(R u113 Z2521 113),Z3830⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5544 u23 23),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1861,(R (R Z7074 u16 16) u80 80),Z1861,Z1861⟩,Z2831,(R Z4209 u32 32)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4938 u20 20) u23 23) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1287 93),(R Z6168 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2199,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2199,Z2199⟩,Z3211⟩,⟨⟨Z343,(R Z5109 u23 23),Z343,Z343⟩,⟨(R u93 Z1487 93),Z6416,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 (R u102 Z2360 102) 109),Z3632⟩,⟨⟨Z543,(R (R Z5358 u20 20) u84 84),Z543,Z543⟩,⟨(R Z1786 u39 39),(R (R Z6716 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u113 Z2555 113),Z3876⟩,⟨⟨(R Z771 u80 80),(R Z5657 u32 32),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u102 Z1967 102),(R (R Z7296 u16 16) u80 80),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u113 Z2927 113),(R (R Z4296 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4968 u23 23) u32 32),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1350,(R (R Z6236 u16 16) u80 80),Z1350,Z1350⟩,⟨Z2235,Z7691,Z2235,Z2235⟩,Z3324⟩,⟨⟨(R u65 Z434 65),(R (R Z5198 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1527 93),Z6528,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z3710⟩,⟨⟨Z562,(R (R Z5432 u22 22) u32 32),Z562,Z562⟩,⟨Z1823,(R (R Z6787 u16 16) u80 80),Z1823,Z1823⟩,(R u113 Z2602 113),Z4084⟩,⟨⟨(R Z907 u20 20),Z5962,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u103 (R Z2024 u101 101) 103),(R Z7391 u64 64),(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,(R Z2997 u126 126),(R Z4400 u23 23)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5011 u32 32),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1394,(R (R Z6312 u16 16) u80 80),Z1394,Z1394⟩,⟨Z2257,Z7770,Z2257,Z2257⟩,Z3434⟩,⟨⟨Z489,(R Z5236 u32 32),Z489,Z489⟩,⟨(R u93 Z1592 93),Z6580,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2494 49),Z3760⟩,⟨⟨Z593,(R Z5493 u22 22),Z593,Z593⟩,⟨Z1840,(R Z6868 u64 64),Z1840,Z1840⟩,(R u49 Z2688 49),Z4151⟩,⟨⟨(R Z983 u84 84),Z6004,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u109 Z2110 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3035 124),(R Z4516 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4551 u32 32),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1042,Z6016,Z1042,Z1042⟩,⟨Z2133,(R (R Z7445 u16 16) u80 80),Z2133,Z2133⟩,(R u124 Z3081 124)⟩,⟨⟨(R Z189 u72 72),(R (R Z5057 u20 20) u84 84),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1407,(R (R Z6320 u16 16) u80 80),Z1407,Z1407⟩,⟨Z2272,(R Z7795 u64 64),Z2272,Z2272⟩,Z3458⟩,⟨⟨Z497,(R Z5258 u32 32),Z497,Z497⟩,⟨(R Z1655 u80 80),Z6596,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2508 113),Z3767⟩,⟨⟨Z605,(R Z5520 u23 23),Z605,Z605⟩,⟨Z1850,(R (R Z6902 u16 16) u80 80),Z1850,Z1850⟩,(R u62 (R u56 Z2745 56) 62),Z4168⟩⟩,⟨⟨⟨Z35,(R Z4906 u22 22),Z35,Z35⟩,⟨Z1186,(R (R Z6110 u16 16) u80 80),Z1186,Z1186⟩,⟨Z2180,(R (R Z7468 u16 16) u80 80),Z2180,Z2180⟩,(R u124 Z3098 124)⟩,⟨⟨Z290,(R Z5089 u22 22),Z290,Z290⟩,⟨(R u124 Z1452 124),Z6350,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u109 Z2316 109),Z3566⟩,⟨⟨Z513,(R (R (R Z5334 u20 20) u23 23) u84 84),Z513,Z513⟩,⟨(R u102 Z1749 102),Z6648,(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u49 Z2527 49),Z3853⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z5576 u23 23),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1866,Z7180,Z1866,Z1866⟩,(R u56 Z2843 56),Z4231⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4946 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1317,Z6184,Z1317,Z1317⟩,⟨(R Z2212 u47 47),(R Z7530 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3260⟩,⟨⟨(R u8 Z354 8),Z5131,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1492 93),Z6432,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2412 109),Z3642⟩,⟨⟨Z548,(R (R Z5376 u20 20) u84 84),Z548,Z548⟩,⟨(R u103 Z1796 103),(R (R Z6749 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2575,Z3882⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5712 u32 32),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 (R Z1973 u101 101) 102),(R (R Z7301 u16 16) u80 80),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,(R u62 Z2952 62),(R Z4341 u22 22)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4980 u32 32),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1357,Z6268,Z1357,Z1357⟩,⟨Z2240,(R Z7717 u64 64),Z2240,Z2240⟩,Z3337⟩,⟨⟨Z455,(R (R Z5211 u22 22) u32 32),Z455,Z455⟩,⟨(R u93 Z1534 93),Z6540,(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2472,Z3726⟩,⟨⟨Z568,(R Z5447 u22 22),Z568,Z568⟩,⟨Z1828,Z6831,Z1828,Z1828⟩,(R u113 Z2614 113),Z4119⟩,⟨⟨(R Z930 u84 84),Z5974,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z2030,(R (R Z7404 u16 16) u80 80),Z2030,Z2030⟩,(R Z3022 u60 60),Z4432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4572,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),Z6024,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2152,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2152,Z2152⟩,(R u124 Z3085 124)⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z5061,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1411,(R (R Z6326 u16 16) u80 80),Z1411,Z1411⟩,⟨(R u124 Z2278 124),(R Z7831 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3465⟩,⟨⟨Z501,Z5270,Z501,Z501⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6604,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2512 113),Z3774⟩,⟨⟨(R Z614 u80 80),(R Z5526 u23 23),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1854,(R (R Z6939 u16 16) u80 80),Z1854,Z1854⟩,Z2787,Z4188⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4911,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1196 u88 88),Z6134,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2185,(R (R Z7472 u16 16) u80 80),Z2185,Z2185⟩,(R u124 Z3104 124)⟩,⟨⟨(R Z294 u72 72),(R Z5095 u22 22),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1468 29),Z6368,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2321 109),Z3581⟩,⟨⟨Z524,(R (R (R Z5341 u20 20) u32 32) u84 84),Z524,Z524⟩,⟨(R u102 Z1755 102),(R Z6672 u64 64),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u49 Z2532 49),Z3857⟩,⟨⟨(R Z720 u80 80),(R Z5607 u32 32),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z7193 u16 16) u80 80),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,(R u56 (R u24 Z2850 24) 56),(R (R (R Z4256 u20 20) u22 22) u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z4955 u22 22) u32 32),Z88,Z88⟩,⟨Z1327,Z6202,Z1327,Z1327⟩,⟨Z2220,(R Z7563 u64 64),Z2220,Z2220⟩,(R u124 Z3297 124)⟩,⟨⟨(R u8 Z360 8),(R Z5142 u32 32),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 Z1496 93),Z6496,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u109 (R u103 Z2422 103) 109),Z3651⟩,⟨⟨Z555,(R (R Z5418 u22 22) u23 23),Z555,Z555⟩,⟨(R u103 Z1809 103),Z6771,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u49 Z2579 49),Z4055⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5737 u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z2009 103),Z7345,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R Z2970 u60 60),(R Z4352 u22 22)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4992,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1368,(R (R Z6294 u16 16) u80 80),Z1368,Z1368⟩,⟨Z2244,Z7735,Z2244,Z2244⟩,Z3357⟩,⟨⟨Z471,(R Z5222 u23 23),Z471,Z471⟩,⟨(R u29 Z1569 29),Z6556,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R Z2483 u80 80),Z3735⟩,⟨⟨Z575,(R (R Z5457 u22 22) u32 32),Z575,Z575⟩,⟨Z1832,Z6842,Z1832,Z1832⟩,Z2628,(R Z4134 u23 23)⟩,⟨⟨Z936,Z5988,Z936,Z936⟩,⟨(R u56 (R u8 Z2050 8) 56),(R (R Z7416 u16 16) u80 80),(R u56 (R u8 Z2050 8) 56),(R u56 (R u8 Z2050 8) 56)⟩,(R u124 Z3028 124),Z4475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4652,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1139,(R (R Z6042 u16 16) u80 80),Z1139,Z1139⟩,⟨(R Z2159 u46 46),(R (R Z7458 u16 16) u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u65 Z232 65),Z5067,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1439 u20 20) u32 32) u60 60),(R (R Z6336 u16 16) u80 80),(R (R (R Z1439 u20 20) u32 32) u60 60),(R (R (R Z1439 u20 20) u32 32) u60 60)⟩,(R u124 Z2284 124),Z3493⟩,⟨⟨Z505,(R (R (R Z5321 u20 20) u22 22) u84 84),Z505,Z505⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6616,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2516 113),Z3799⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5536 u23 23) u32 32),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1858,(R (R Z7038 u16 16) u80 80),Z1858,Z1858⟩,Z2828,(R Z4200 u23 23)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4923 u23 23),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1255 29),Z6148,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,(R (R Z7481 u16 16) u80 80),Z2189,Z2189⟩,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z340,(R (R Z5104 u23 23) u32 32),Z340,Z340⟩,⟨(R u93 Z1484 93),Z6410,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2356 109),Z3591⟩,⟨⟨Z539,(R (R (R Z5352 u20 20) u32 32) u84 84),Z539,Z539⟩,⟨Z1765,Z6692,Z1765,Z1765⟩,(R u113 Z2552 113),Z3873⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z5637,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u102 Z1964 102),(R (R Z7200 u16 16) u80 80),(R u102 Z1964 102),(R u102 Z1964 102)⟩,(R u56 (R u24 Z2859 24) 56),(R (R Z4287 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4965 u22 22),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1342,Z6224,Z1342,Z1342⟩,⟨Z2225,(R Z7626 u64 64),Z2225,Z2225⟩,Z3318⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z5177,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u29 Z1506 29),Z6508,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R (R Z2456 u46 46) u47 47) u64 64),Z3703⟩,⟨⟨Z559,(R (R Z5424 u22 22) u23 23),Z559,Z559⟩,⟨Z1820,(R (R Z6784 u16 16) u80 80),Z1820,Z1820⟩,(R u49 Z2589 49),Z4071⟩,⟨⟨Z883,Z5954,Z883,Z883⟩,⟨(R u103 Z2013 103),Z7371,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u124 Z2987 124),(R (R Z4379 u23 23) u32 32)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5005 u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1380,(R (R Z6308 u16 16) u80 80),Z1380,Z1380⟩,⟨Z2251,(R Z7762 u64 64),Z2251,Z2251⟩,Z3427⟩,⟨⟨Z483,(R Z5228 u23 23),Z483,Z483⟩,⟨(R u93 Z1583 93),Z6572,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R Z2487 u80 80),Z3756⟩,⟨⟨(R Z587 u16 16),(R Z5466 u22 22),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1837,(R Z6855 u64 64),Z1837,Z1837⟩,(R (R Z2677 u84 84) u120 120),Z4143⟩,⟨⟨Z979,Z5996,Z979,Z979⟩,⟨Z2083,(R (R Z7435 u16 16) u80 80),Z2083,Z2083⟩,(R u124 Z3032 124),Z4495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4675,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1144 u88 88),Z6086,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2171,(R (R Z7462 u16 16) u80 80),Z2171,Z2171⟩,(R u124 Z3093 124)⟩,⟨⟨(R u8 Z258 8),(R (R Z5078 u20 20) u84 84),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1445,(R (R Z6344 u16 16) u80 80),Z1445,Z1445⟩,Z2290,Z3500⟩,⟨⟨Z509,(R (R (R Z5328 u20 20) u23 23) u84 84),Z509,Z509⟩,⟨(R Z1734 u38 38),Z6636,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2522,Z3843⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5550 u23 23),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1862,(R (R Z7075 u16 16) u80 80),Z1862,Z1862⟩,(R u103 Z2832 103),(R Z4211 u32 32)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4939 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1292 93),Z6172,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2205,(R (R Z7486 u16 16) u80 80),Z2205,Z2205⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u103 Z344 103),(R Z5114 u23 23),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1488 93),Z6418,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2362 109),Z3633⟩,⟨⟨Z544,(R (R (R Z5363 u20 20) u32 32) u84 84),Z544,Z544⟩,⟨(R Z1787 u39 39),Z6724,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u113 Z2556 113),Z3878⟩,⟨⟨(R Z772 u80 80),(R Z5662 u32 32),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u102 Z1968 102),(R (R Z7297 u16 16) u80 80),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u113 Z2933 113),(R (R Z4312 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4969 u23 23),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1353,Z6240,Z1353,Z1353⟩,⟨Z2236,(R Z7696 u64 64),Z2236,Z2236⟩,Z3325⟩,⟨⟨(R u65 Z440 65),(R (R Z5201 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1528 93),Z6533,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R (R (R Z2461 u16 16) u46 46) u64 64),Z3716⟩,⟨⟨Z563,(R Z5433 u22 22),Z563,Z563⟩,⟨Z1824,(R (R Z6791 u16 16) u80 80),Z1824,Z1824⟩,(R u113 Z2603 113),Z4095⟩,⟨⟨Z926,Z5964,Z926,Z926⟩,⟨(R u103 (R Z2025 u101 101) 103),(R Z7394 u64 64),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,Z2999,(R Z4417 u23 23)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5014,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1395,(R (R Z6313 u16 16) u80 80),Z1395,Z1395⟩,⟨Z2260,(R Z7775 u64 64),Z2260,Z2260⟩,Z3451⟩,⟨⟨Z491,Z5237,Z491,Z491⟩,⟨(R u93 Z1593 93),Z6584,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2496 49),Z3761⟩,⟨⟨Z594,(R Z5498 u22 22),Z594,Z594⟩,⟨Z1844,(R Z6873 u64 64),Z1844,Z1844⟩,(R u113 Z2708 113),Z4152⟩,⟨⟨(R Z984 u84 84),Z6006,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u109 Z2115 109),(R (R Z7441 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3044,(R Z4527 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4563,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1065 u22 22) u23 23),Z6018,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2136,(R (R Z7446 u16 16) u80 80),Z2136,Z2136⟩,(R u124 Z3082 124)⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z5058 u22 22),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1408,(R (R Z6321 u16 16) u80 80),Z1408,Z1408⟩,⟨(R u124 Z2274 124),(R Z7802 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3460⟩,⟨⟨Z498,(R Z5261 u32 32),Z498,Z498⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6597 u64 64),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u113 Z2509 113),Z3769⟩,⟨⟨Z606,(R (R Z5521 u23 23) u32 32),Z606,Z606⟩,⟨Z1851,(R (R Z6935 u16 16) u80 80),Z1851,Z1851⟩,(R u102 Z2770 102),Z4171⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4907 u23 23),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1193,Z6114,Z1193,Z1193⟩,⟨Z2182,(R (R Z7469 u16 16) u80 80),Z2182,Z2182⟩,(R u124 Z3101 124)⟩,⟨⟨(R u102 Z291 102),(R Z5090 u22 22),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u124 Z1455 124),Z6352,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u109 Z2317 109),Z3572⟩,⟨⟨Z518,(R (R (R Z5335 u20 20) u23 23) u84 84),Z518,Z518⟩,⟨(R u102 Z1750 102),(R Z6652 u64 64),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u49 Z2529 49),Z3854⟩,⟨⟨Z715,(R Z5587 u32 32),Z715,Z715⟩,⟨Z1867,(R (R Z7189 u16 16) u80 80),Z1867,Z1867⟩,(R u56 (R u24 Z2844 24) 56),Z4235⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4952 u22 22) u23 23),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1321,Z6192,Z1321,Z1321⟩,⟨Z2217,(R Z7538 u64 64),Z2217,Z2217⟩,Z3261⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z5137,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u93 Z1493 93),Z6436,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 (R u103 Z2419 103) 109),Z3644⟩,⟨⟨Z550,(R (R Z5377 u20 20) u84 84),Z550,Z550⟩,⟨(R u103 Z1798 103),Z6756,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u49 Z2576 49),Z3883⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5716 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 (R Z1974 u101 101) 102),(R (R Z7304 u16 16) u80 80),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,(R u62 Z2953 62),(R Z4343 u22 22)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4981,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1358,Z6272,Z1358,Z1358⟩,⟨Z2241,(R Z7726 u64 64),Z2241,Z2241⟩,Z3339⟩,⟨⟨Z459,(R Z5212 u22 22),Z459,Z459⟩,⟨Z1553,Z6544,Z1553,Z1553⟩,Z2473,Z3729⟩,⟨⟨Z569,(R Z5448 u22 22),Z569,Z569⟩,⟨Z1829,Z6833,Z1829,Z1829⟩,(R u113 Z2615 113),Z4123⟩,⟨⟨(R Z932 u84 84),Z5976,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u56 Z2047 56),(R (R Z7409 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R Z3023 u60 60),Z4451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4587,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),(R Z6026 u64 64),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2156,(R (R Z7453 u16 16) u80 80),Z2156,Z2156⟩,(R u124 Z3086 124)⟩,⟨⟨(R u1 Z195 1),(R Z5062 u32 32),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1413,(R (R Z6328 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u124 Z2280 124),(R Z7847 u64 64),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3467⟩,⟨⟨Z502,(R (R (R Z5314 u20 20) u22 22) u84 84),Z502,Z502⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6608,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2513 113),Z3793⟩,⟨⟨Z615,(R Z5531 u23 23),Z615,Z615⟩,⟨Z1855,(R (R Z6940 u16 16) u80 80),Z1855,Z1855⟩,(R u56 Z2789 56),(R (R Z4191 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4914,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1198 u88 88),Z6136,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2186,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2186,Z2186⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z300,(R Z5096 u22 22),Z300,Z300⟩,⟨(R u29 Z1471 29),Z6376,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u109 Z2323 109),Z3582⟩,⟨⟨Z531,(R (R Z5342 u20 20) u84 84),Z531,Z531⟩,⟨(R u102 Z1756 102),Z6676,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u113 Z2549 113),Z3861⟩,⟨⟨(R Z721 u80 80),Z5610,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u102 Z1961 102),(R (R Z7194 u16 16) u80 80),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u56 Z2852 56),(R (R (R Z4270 u20 20) u32 32) u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4956 u22 22),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1328,Z6204,Z1328,Z1328⟩,⟨Z2222,(R Z7596 u64 64),Z2222,Z2222⟩,Z3300⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R Z5147 u32 32),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u93 Z1497 93),Z6500,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u109 (R u103 Z2423 103) 109),Z3656⟩,⟨⟨Z556,(R (R Z5419 u22 22) u23 23),Z556,Z556⟩,⟨Z1815,Z6773,Z1815,Z1815⟩,(R u49 Z2586 49),(R Z4063 u22 22)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5738 u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z2010 103),Z7354,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u124 Z2975 124),(R Z4367 u22 22)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4995,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1369,(R (R Z6296 u16 16) u80 80),Z1369,Z1369⟩,⟨Z2246,(R Z7740 u64 64),Z2246,Z2246⟩,Z3359⟩,⟨⟨Z472,(R Z5223 u23 23),Z472,Z472⟩,⟨(R u93 Z1580 93),Z6560,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2484 u80 80),Z3737⟩,⟨⟨Z579,(R (R Z5458 u22 22) u32 32),Z579,Z579⟩,⟨Z1833,(R Z6847 u64 64),Z1833,Z1833⟩,(R (R Z2652 u20 20) u60 60),(R Z4135 u23 23)⟩,⟨⟨(R (R Z957 u20 20) u23 23),Z5990,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u103 (R u102 Z2057 102) 103),(R (R Z7421 u16 16) u80 80),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,(R u124 Z3029 124),Z4476⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4655,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1140,Z6068,Z1140,Z1140⟩,⟨(R Z2161 u46 46),(R (R Z7459 u16 16) u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u124 Z3090 124)⟩,⟨⟨(R Z244 u101 101),(R (R (R Z5073 u20 20) u22 22) u84 84),(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1440,(R (R Z6337 u16 16) u80 80),Z1440,Z1440⟩,(R u124 Z2285 124),Z3495⟩,⟨⟨Z506,(R (R (R Z5322 u20 20) u22 22) u84 84),Z506,Z506⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6620,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2517 113),Z3821⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5537 u23 23) u32 32),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1859,(R (R Z7053 u16 16) u80 80),Z1859,Z1859⟩,(R u103 Z2829 103),Z4203⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4926 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1281 93),Z6154,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2197,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2197,Z2197⟩,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u103 Z341 103),(R Z5105 u23 23),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1485 93),Z6412,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 (R u102 Z2357 102) 109),Z3613⟩,⟨⟨Z541,(R (R Z5353 u20 20) u84 84),Z541,Z541⟩,⟨Z1773,(R Z6700 u64 64),Z1773,Z1773⟩,(R u113 Z2553 113),Z3874⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z5653 u32 32),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u102 Z1965 102),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u49 Z2895 49),(R (R Z4288 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4966 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1347,Z6228,Z1347,Z1347⟩,⟨Z2230,(R Z7629 u64 64),Z2230,Z2230⟩,Z3321⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R (R Z5193 u20 20) u22 22) u84 84),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6512,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R (R (R Z2457 u16 16) u46 46) u47 47),Z3707⟩,⟨⟨Z560,(R (R Z5425 u22 22) u23 23),Z560,Z560⟩,⟨Z1821,(R (R Z6785 u16 16) u80 80),Z1821,Z1821⟩,(R u49 Z2590 49),Z4075⟩,⟨⟨(R (R Z905 u20 20) u22 22),Z5958,(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨(R u103 Z2021 103),(R Z7376 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u124 Z2988 124),(R (R Z4380 u23 23) u32 32)⟩⟩,⟨⟨⟨Z139,(R Z5006 u32 32),Z139,Z139⟩,⟨Z1381,(R (R Z6309 u16 16) u80 80),Z1381,Z1381⟩,⟨Z2253,(R Z7767 u64 64),Z2253,Z2253⟩,Z3430⟩,⟨⟨Z486,(R Z5229 u23 23),Z486,Z486⟩,⟨(R u93 Z1590 93),Z6573,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2490 49),Z3758⟩,⟨⟨(R Z588 u16 16),(R Z5468 u22 22),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1838,Z6857,Z1838,Z1838⟩,(R u49 Z2682 49),(R Z4147 u32 32)⟩,⟨⟨Z980,Z6000,Z980,Z980⟩,⟨(R u45 Z2084 45),(R (R Z7436 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3033 124),Z4511⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4676,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1145 u88 88),Z6096,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2176,(R (R Z7465 u16 16) u80 80),Z2176,Z2176⟩,(R u124 Z3095 124)⟩,⟨⟨Z281,(R (R Z5081 u20 20) u84 84),Z281,Z281⟩,⟨(R u124 Z1446 124),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),Z3505⟩,⟨⟨Z510,(R (R (R (R Z5329 u20 20) u23 23) u32 32) u84 84),Z510,Z510⟩,⟨(R Z1735 u38 38),Z6640,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u49 Z2524 49),Z3847⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5566 u23 23),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1863,(R (R Z7080 u16 16) u80 80),Z1863,Z1863⟩,(R u103 Z2833 103),Z4215⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4941 u20 20) u32 32) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1293 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2209,Z2209⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R u103 Z345 103),Z5117,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1489 93),Z6420,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 (R u102 Z2364 102) 109),Z3637⟩,⟨⟨Z545,(R (R (R Z5367 u20 20) u32 32) u84 84),Z545,Z545⟩,⟨(R Z1788 u39 39),Z6729,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2557 113),Z3879⟩,⟨⟨(R Z773 u80 80),Z5666,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u102 Z1969 102),(R (R Z7298 u16 16) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u113 Z2939 113),(R (R Z4313 u22 22) u23 23)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4972 u23 23),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1354,Z6256,Z1354,Z1354⟩,⟨Z2237,(R Z7704 u64 64),Z2237,Z2237⟩,Z3328⟩,⟨⟨(R u65 Z441 65),(R (R Z5203 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1529 93),Z6534,(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2466,Z3718⟩,⟨⟨Z564,(R Z5436 u22 22),Z564,Z564⟩,⟨Z1825,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1825,Z1825⟩,(R u113 Z2604 113),Z4099⟩,⟨⟨Z927,Z5968,Z927,Z927⟩,⟨(R u103 (R Z2026 u101 101) 103),(R (R Z7400 u16 16) u80 80),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,Z3011,(R Z4420 u23 23)⟩⟩,⟨⟨⟨Z176,Z5020,Z176,Z176⟩,⟨Z1400,(R (R Z6314 u16 16) u80 80),Z1400,Z1400⟩,⟨(R Z2266 u60 60),(R Z7781 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3452⟩,⟨⟨Z492,Z5241,Z492,Z492⟩,⟨(R u93 Z1594 93),Z6588,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2505 49),Z3762⟩,⟨⟨Z599,(R Z5509 u23 23),Z599,Z599⟩,⟨Z1846,(R Z6882 u64 64),Z1846,Z1846⟩,(R Z2731 u101 101),Z4163⟩,⟨⟨(R Z985 u84 84),Z6008,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u109 Z2116 109),(R (R Z7442 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3051,(R Z4528 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4564,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),Z6020,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2150,(R (R Z7447 u16 16) u80 80),Z2150,Z2150⟩,(R u124 Z3083 124)⟩,⟨⟨(R Z191 u84 84),(R Z5059 u23 23),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1409,(R (R Z6322 u16 16) u80 80),Z1409,Z1409⟩,⟨(R u124 Z2276 124),(R Z7807 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3462⟩,⟨⟨Z499,(R Z5262 u32 32),Z499,Z499⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6600 u64 64),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u113 Z2510 113),Z3771⟩,⟨⟨Z611,(R Z5522 u23 23),Z611,Z611⟩,⟨Z1852,(R (R Z6937 u16 16) u80 80),Z1852,Z1852⟩,(R u102 Z2779 102),Z4172⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4909,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1194,Z6116,Z1194,Z1194⟩,⟨Z2183,(R (R Z7470 u16 16) u80 80),Z2183,Z2183⟩,(R u124 Z3102 124)⟩,⟨⟨(R u102 Z292 102),(R (R Z5091 u22 22) u32 32),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u124 Z1458 124),Z6360,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u109 Z2318 109),Z3575⟩,⟨⟨Z519,(R (R (R Z5339 u20 20) u23 23) u84 84),Z519,Z519⟩,⟨(R u102 Z1751 102),Z6656,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u49 Z2530 49),Z3855⟩,⟨⟨(R Z718 u80 80),(R Z5601 u32 32),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1868,(R (R Z7191 u16 16) u80 80),Z1868,Z1868⟩,(R u56 Z2846 56),Z4251⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4953 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1322,Z6196,Z1322,Z1322⟩,⟨Z2218,(R Z7551 u64 64),Z2218,Z2218⟩,Z3263⟩,⟨⟨(R u8 Z357 8),(R Z5138 u32 32),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1494 93),Z6440,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2420 109),Z3647⟩,⟨⟨Z551,(R (R Z5381 u20 20) u84 84),Z551,Z551⟩,⟨Z1800,(R (R Z6764 u16 16) u80 80),Z1800,Z1800⟩,(R u49 Z2577 49),Z3885⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5732 u32 32),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R Z7305 u16 16) u80 80),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,(R u62 Z2964 62),(R Z4347 u22 22)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4990,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1359,Z6284,Z1359,Z1359⟩,⟨Z2242,(R Z7729 u64 64),Z2242,Z2242⟩,Z3351⟩,⟨⟨Z465,(R Z5215 u22 22),Z465,Z465⟩,⟨(R u29 Z1565 29),Z6548,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2475,Z3730⟩,⟨⟨Z573,(R Z5453 u22 22),Z573,Z573⟩,⟨Z1830,Z6839,Z1830,Z1830⟩,(R u113 Z2616 113),Z4124⟩,⟨⟨(R Z933 u84 84),Z5980,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u8 Z2048 8),(R (R Z7413 u16 16) u80 80),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R Z3024 u60 60),Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4588,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1083 93),(R Z6028 u64 64),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2157 u46 46),(R (R Z7454 u16 16) u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u1 Z207 1),Z5063,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1416,(R (R Z6330 u16 16) u80 80),Z1416,Z1416⟩,(R u124 Z2282 124),Z3488⟩,⟨⟨Z503,(R (R (R Z5315 u20 20) u22 22) u84 84),Z503,Z503⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6612,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2514 113),Z3794⟩,⟨⟨(R Z616 u80 80),(R (R Z5532 u23 23) u32 32),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1856,(R (R Z6944 u16 16) u80 80),Z1856,Z1856⟩,(R (R Z2813 u23 23) u39 39),(R (R Z4192 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4920,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1200,Z6138,Z1200,Z1200⟩,⟨Z2187,(R (R Z7477 u16 16) u80 80),Z2187,Z2187⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u8 Z302 8),(R Z5101 u22 22),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u29 Z1475 29),Z6392,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u109 Z2324 109),Z3585⟩,⟨⟨Z536,(R (R Z5345 u20 20) u84 84),Z536,Z536⟩,⟨(R u102 Z1757 102),Z6680,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u113 Z2550 113),Z3866⟩,⟨⟨Z722,Z5611,Z722,Z722⟩,⟨(R u102 Z1962 102),(R (R Z7195 u16 16) u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u56 (R u24 Z2853 24) 56),(R (R (R Z4272 u20 20) u32 32) u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4959 u22 22),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1335,Z6208,Z1335,Z1335⟩,⟨Z2223,(R Z7611 u64 64),Z2223,Z2223⟩,(R u124 Z3309 124)⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z5150,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u93 Z1498 93),Z6502,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u109 Z2424 109),Z3665⟩,⟨⟨Z557,(R (R (R Z5420 u22 22) u23 23) u32 32),Z557,Z557⟩,⟨Z1818,(R (R Z6782 u16 16) u80 80),Z1818,Z1818⟩,(R u49 Z2587 49),(R Z4065 u23 23)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5742 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z2011 103),Z7356,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u124 Z2976 124),(R Z4376 u23 23)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5001,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1370,(R (R Z6300 u16 16) u80 80),Z1370,Z1370⟩,⟨Z2247,Z7742,Z2247,Z2247⟩,Z3417⟩,⟨⟨Z475,(R (R Z5224 u23 23) u32 32),Z475,Z475⟩,⟨(R u93 Z1581 93),Z6561,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2485 u80 80),Z3739⟩,⟨⟨Z581,(R (R Z5459 u22 22) u32 32),Z581,Z581⟩,⟨Z1834,Z6848,Z1834,Z1834⟩,(R u124 Z2662 124),(R Z4136 u23 23)⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z5992,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u103 (R u102 Z2058 102) 103),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,(R u124 Z3030 124),Z4487⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4656,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1142 u88 88),Z6070,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2164,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2164,Z2164⟩,(R u124 Z3091 124)⟩,⟨⟨Z247,(R (R (R Z5074 u20 20) u23 23) u84 84),Z247,Z247⟩,⟨Z1442,(R (R Z6340 u16 16) u80 80),Z1442,Z1442⟩,(R u124 Z2287 124),Z3496⟩,⟨⟨Z507,(R (R (R Z5326 u20 20) u22 22) u84 84),Z507,Z507⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6626 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2518 113),Z3823⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5541 u23 23) u32 32),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1860,(R (R Z7068 u16 16) u80 80),Z1860,Z1860⟩,(R u103 Z2830 103),Z4207⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4930,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1286 93),Z6156,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2198,(R (R Z7484 u16 16) u80 80),Z2198,Z2198⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩,⟨⟨(R u103 Z342 103),(R Z5108 u23 23),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1486 93),Z6414,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2359 109),Z3620⟩,⟨⟨Z542,(R (R Z5357 u20 20) u84 84),Z542,Z542⟩,⟨Z1785,Z6704,Z1785,Z1785⟩,(R u113 Z2554 113),Z3875⟩,⟨⟨(R Z750 u47 47),(R Z5656 u32 32),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u102 Z1966 102),Z7240,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u113 Z2921 113),(R (R Z4295 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4967 u23 23),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1348,(R (R Z6234 u16 16) u80 80),Z1348,Z1348⟩,⟨Z2231,Z7689,Z2231,Z2231⟩,Z3323⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5194 u20 20) u23 23) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6524,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z3708⟩,⟨⟨Z561,(R (R Z5430 u22 22) u23 23),Z561,Z561⟩,⟨Z1822,(R (R Z6786 u16 16) u80 80),Z1822,Z1822⟩,(R u49 Z2591 49),(R Z4079 u32 32)⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z5960,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u103 Z2022 103),(R Z7382 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2992,(R Z4384 u23 23)⟩⟩,⟨⟨⟨Z141,(R Z5007 u32 32),Z141,Z141⟩,⟨Z1383,(R (R Z6310 u16 16) u80 80),Z1383,Z1383⟩,⟨Z2255,Z7769,Z2255,Z2255⟩,Z3433⟩,⟨⟨Z488,(R Z5234 u23 23),Z488,Z488⟩,⟨(R u93 Z1591 93),Z6576,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2492 49),Z3759⟩,⟨⟨(R Z590 u16 16),(R Z5472 u22 22),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1839,(R Z6862 u64 64),Z1839,Z1839⟩,(R u49 Z2687 49),(R Z4148 u32 32)⟩,⟨⟨Z981,Z6002,Z981,Z981⟩,⟨Z2107,(R (R Z7437 u16 16) u80 80),Z2107,Z2107⟩,(R u124 Z3034 124),(R Z4515 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4691,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1146,(R Z6100 u64 64),Z1146,Z1146⟩,⟨Z2177,(R (R Z7466 u16 16) u80 80),Z2177,Z2177⟩,(R u124 Z3096 124)⟩,⟨⟨(R u102 Z282 102),(R (R Z5083 u20 20) u84 84),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u124 Z1449 124),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u109 Z2313 109),Z3506⟩,⟨⟨Z511,(R (R (R Z5330 u20 20) u23 23) u84 84),Z511,Z511⟩,⟨Z1736,Z6644,Z1736,Z1736⟩,(R u49 Z2525 49),Z3849⟩,⟨⟨Z671,(R Z5571 u23 23),Z671,Z671⟩,⟨Z1864,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1864,Z1864⟩,(R Z2835 u120 120),Z4216⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4942 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1304,(R (R Z6176 u16 16) u80 80),Z1304,Z1304⟩,⟨(R Z2210 u47 47),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R u103 Z346 103),Z5126,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1490 93),Z6424,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 (R u103 Z2410 103) 109),Z3639⟩,⟨⟨Z546,(R (R (R Z5368 u20 20) u32 32) u84 84),Z546,Z546⟩,⟨Z1789,(R (R Z6733 u16 16) u80 80),Z1789,Z1789⟩,(R u113 Z2558 113),Z3880⟩,⟨⟨(R Z774 u80 80),Z5697,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u102 (R Z1971 u101 101) 102),(R (R Z7299 u16 16) u80 80),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,Z2942,(R (R Z4327 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4973 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1355,Z6260,Z1355,Z1355⟩,⟨Z2238,Z7706,Z2238,Z2238⟩,Z3331⟩,⟨⟨(R u65 Z446 65),(R (R Z5208 u22 22) u23 23),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1531 93),Z6536,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2467,Z3719⟩,⟨⟨Z565,(R Z5442 u22 22),Z565,Z565⟩,⟨Z1826,(R Z6805 u64 64),Z1826,Z1826⟩,(R u113 Z2605 113),Z4103⟩,⟨⟨Z928,(R (R Z5970 u16 16) u80 80),Z928,Z928⟩,⟨(R u103 (R Z2027 u101 101) 103),(R (R Z7401 u16 16) u80 80),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,Z3012,(R Z4427 u32 32)⟩⟩,⟨⟨⟨Z182,Z5041,Z182,Z182⟩,⟨Z1403,(R (R Z6316 u16 16) u80 80),Z1403,Z1403⟩,⟨Z2270,(R Z7786 u64 64),Z2270,Z2270⟩,Z3454⟩,⟨⟨Z495,(R Z5247 u32 32),Z495,Z495⟩,⟨(R u93 Z1595 93),Z6592,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2506 113),Z3763⟩,⟨⟨Z600,(R (R Z5510 u23 23) u32 32),Z600,Z600⟩,⟨Z1847,(R (R Z6886 u16 16) u80 80),Z1847,Z1847⟩,Z2734,Z4164⟩,⟨⟨(R Z986 u84 84),Z6012,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u109 Z2121 109),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3079 124),(R Z4531 u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21760 ok21760)
