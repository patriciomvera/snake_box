import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s24023 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14227767363) (lf 57349) (lf 57349)) (node (lf 57727112241161) (lf 131956428636256) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472097464516) (lf 6789041407241773760524) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 68727329415253)) (node (node (lf 81000834017446539126980612) (lf 92369446043676) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154485289) (lf 698140415144149006) (lf 3154485289) (lf 3154485289)) (node (lf 680011) (lf 9076861011850404134926) (lf 680011) (lf 680011)) (lf 3162371)) (node (node (lf 5704491029) (lf 954855485616947240) (lf 5704491029) (lf 5704491029)) (node (lf 135802102669479) (lf 137999715794980) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876131) (lf 9076680881059448520742) (lf 1876131) (lf 1876131)) (lf 3547567)) (node (node (lf 10551960965571011592206) (lf 100067638165556) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 1062968269717995608) (lf 4362592287) (lf 4362592287)) (lf 139104127639757) (lf 756694357259911184))) (node (node (node (lf 1409392645) (lf 17046683715) (lf 1409392645) (lf 1409392645)) (node (lf 128104447385737) (lf 1130485978969063432) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192721) (lf 7969669056758351577100) (lf 62128917192721) (lf 62128917192721)) (lf 2023543)) (node (node (lf 6346382602072256233604) (lf 8855392004271011168284) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362412049) (lf 1130534357884059662) (lf 4362412049) (lf 4362412049)) (node (lf 9224371956932425629850) (lf 1044916484390387732) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490059)) (node (node (lf 2080563219) (lf 138549740404776) (lf 2080563219) (lf 2080563219)) (node (lf 4362543157) (lf 1062940781927301158) (lf 4362543157) (lf 4362543157)) (node (lf 15906709733) (lf 9076843027138708570180) (lf 15906709733) (lf 15906709733)) (lf 3424597)) (node (node (lf 15033663632) (lf 1080963973643943990) (lf 15033663632) (lf 15033663632)) (node (lf 565315) (lf 1099009161364930670) (lf 565315) (lf 565315)) (lf 9298226494919463764140) (lf 918820090991370268))) (node (node (node (lf 7231862348606289805445) (lf 92368640737296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3020201997) (lf 1130533257969762312) (lf 3020201997) (lf 3020201997)) (node (lf 64327672045637) (lf 8560117989505461846028) (lf 64327672045637) (lf 64327672045637)) (lf 2056435)) (node (node (lf 10671497359) (lf 8855256897381701435422) (lf 10671497359) (lf 10671497359)) (node (lf 31339638464533) (lf 972862741596012564) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832803997) (lf 9076626829067826954262) (lf 14832803997) (lf 14832803997)) (lf 3440925)) (node (node (lf 3825393673) (lf 1144008871808335916) (lf 3825393673) (lf 3825393673)) (node (lf 1548443) (lf 1071957876786708536) (lf 1548443) (lf 1548443)) (lf 1621357445551800420) (lf 3195235)) (node (node (lf 99517145063557) (lf 139646433148992) (lf 99517145063557) (lf 99517145063557)) (node (lf 1777801) (lf 5534689829625983565832) (lf 1777801) (lf 1777801)) (lf 1974385) (lf 11275624488))) (node (node (node (lf 1138699) (lf 9664200720) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 1130511268005314572) (lf 1433647) (lf 1433647)) (node (lf 8117540287063797563540) (lf 7231862345302922264590) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 115457101795695841518534718)) (node (node (lf 79724190736521) (lf 139648580960286) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322458773) (lf 137998776270870) (lf 134702322458773) (lf 134702322458773)) (node (lf 1843297) (lf 972867685371740196) (lf 1843297) (lf 1843297)) (lf 3227943)) (node (node (lf 1302683) (lf 95663283503150) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 1130537660042870852) (lf 4094074925) (lf 4094074925)) (lf 16040943819) (lf 3342703)) (node (node (lf 88859811120682653817520134) (lf 138552156323916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921925) (lf 747672310303211528) (lf 44535388921925) (lf 44535388921925)) (lf 925777) (lf 12214362166)))) (node (node (node (node (lf 1138821) (lf 15033720928) (lf 1138821) (lf 1138821)) (node (lf 57728185999397) (lf 139654083887216) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707854107422429315212) (lf 8559928838321111941132) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13724936101522781798452)) (node (node (lf 95118293049483) (lf 95667980976156) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362461225) (lf 1130494775464869902) (lf 4362461225) (lf 4362461225)) (node (lf 1810635) (lf 8707538824106122330132) (lf 1810635) (lf 1810635)) (lf 3227907)) (node (node (lf 117108525670547) (lf 7822338313941447966760) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642742935) (lf 1071946881670430756) (lf 105015642742935) (lf 105015642742935)) (node (lf 133056612303010) (lf 9076861025044543668262) (lf 133056612303010) (lf 133056612303010)) (lf 3293509)) (node (node (lf 12819095703) (lf 7822338320538517733428) (lf 12819095703) (lf 12819095703)) (node (lf 8523341879) (lf 1062977065811017832) (lf 8523341879) (lf 8523341879)) (lf 132507057823949) (lf 79169334018064))) (node (node (node (lf 4630683653) (lf 7822122127965194256400) (lf 4630683653) (lf 4630683653)) (node (lf 1044928033423917192) (lf 1130494775062216712) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12396716473473078755344) (lf 738667310071709708) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 140204310421687)) (node (node (lf 7527046286980775231620) (lf 131951865233436) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11216124825265393434640) (lf 698140415546802196) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 6510321693) (lf 6125057705276382412822) (lf 6510321693) (lf 6510321693)) (lf 3211535)) (node (node (lf 5838921751) (lf 8264925065921484406828) (lf 5838921751) (lf 5838921751)) (node (lf 101717107974313) (lf 1098969578946330662) (lf 101717107974313) (lf 101717107974313)) (node (lf 15906676933) (lf 1062977062656868432) (lf 15906676933) (lf 15906676933)) (lf 3424599)) (node (node (lf 417827) (lf 138550679928886) (lf 417827) (lf 417827)) (node (lf 11953940565911115702338) (lf 5460866824533992112136) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 13503584177088541573166) (lf 10469531676))) (node (node (node (lf 1543626759) (lf 774698306516647952) (lf 1543626759) (lf 1543626759)) (node (lf 95119232770189) (lf 1130537656016338952) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632852) (lf 7969876222341210996748) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727329366077)) (node (node (lf 11745353871) (lf 1080950779504230430) (lf 11745353871) (lf 11745353871)) (node (lf 93091568025198314593337364) (lf 1062934734143586324) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510338135) (lf 1107967979624726550) (lf 6510338135) (lf 6510338135)) (lf 3359007)) (node (node (lf 5972860937) (lf 116559775957036) (lf 5972860937) (lf 5972860937)) (node (lf 1564827) (lf 107762542051396) (lf 1564827) (lf 1564827)) (lf 1621357445551800360) (lf 3260777)) (node (node (lf 125906229502117) (lf 1135039055815114816) (lf 125906229502117) (lf 125906229502117)) (node (lf 15637979273) (lf 8707529810309797806088) (lf 15637979273) (lf 15637979273)) (lf 62129856913489) (lf 1080958479508570156))) (node (node (node (lf 11476770955) (lf 116557896908816) (lf 11476770955) (lf 11476770955)) (node (lf 7449468943) (lf 972862741059141644) (lf 7449468943) (lf 7449468943)) (node (lf 12618104422856315822162) (lf 7231952417295469838350) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 1148555359906676926)) (node (node (lf 79724123619464) (lf 7527046293573482151976) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857884217955877012) (lf 1062934734277804054) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101305049) (lf 1098968476817162276) (lf 15101305049) (lf 15101305049)) (lf 3211569)) (node (node (lf 10478020865789331144716) (lf 1144009971319963694) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107757) (lf 138003205521488) (lf 8389107757) (lf 8389107757)) (lf 68726792478797) (lf 3162487)) (node (node (lf 95668787273890) (lf 131955623329876) (lf 95668787273890) (lf 95668787273890)) (node (lf 59928820162629) (lf 7969822176946659196936) (lf 59928820162629) (lf 59928820162629)) (lf 16175186156) (lf 131952334995520)))) (node (node (node (node (lf 1335435) (lf 16107462768) (lf 1335435) (lf 1335435)) (node (lf 101716168335525) (lf 137999849668635) (lf 101716168335525) (lf 101716168335525)) (node (lf 16040681615) (lf 7231790286609372577804) (lf 16040681615) (lf 16040681615)) (lf 134706483601589)) (node (node (lf 112709673787525) (lf 100066027552796) (lf 112709673787525) (lf 112709673787525)) (node (lf 7583834159) (lf 85221681266702) (lf 7583834159) (lf 7583834159)) (node (lf 1827019) (lf 747678907372978196) (lf 1827019) (lf 1827019)) (lf 3449251)) (node (node (lf 117110136348821) (lf 116559507521576) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 882796796832153638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047258181) (lf 972878680488017976) (lf 7047258181) (lf 7047258181)) (lf 3490125)) (node (node (lf 10671595665) (lf 12080300084) (lf 10671595665) (lf 10671595665)) (node (lf 12819292319) (lf 1130537662458789992) (lf 12819292319) (lf 12819292319)) (lf 132507057627309) (lf 1080953530431176720))) (node (node (node (lf 11074084997) (lf 6346436645261274316816) (lf 11074084997) (lf 11074084997)) (node (lf 11745468587) (lf 882790748243132424) (lf 11745468587) (lf 11745468587)) (node (lf 14295916691) (lf 7231871351402665394188) (lf 14295916691) (lf 14295916691)) (lf 17047675062)) (node (node (lf 25840603750411) (lf 92369580261406) (lf 25840603750411) (lf 25840603750411)) (node (lf 12282405043) (lf 828747553519894548) (lf 12282405043) (lf 12282405043)) (node (lf 6241755165) (lf 6789149499130388987926) (lf 6241755165) (lf 6241755165)) (lf 3391763)) (node (node (lf 100066162565266) (lf 98967589650476) (lf 100066162565266) (lf 100066162565266)) (node (lf 12416614568) (lf 882806692436803640) (lf 12416614568) (lf 12416614568)) (node (lf 15369543845) (lf 1108015258624950352) (lf 15369543845) (lf 15369543845)) (lf 3440987)) (node (node (lf 1466531) (lf 116554004594752) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 630578719991365640) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 132507192090799) (lf 86865915412510))) (node (node (node (lf 1140924423) (lf 783705504295010320) (lf 1140924423) (lf 1140924423)) (node (lf 130304812884133) (lf 698139315498287116) (lf 130304812884133) (lf 130304812884133)) (node (lf 117112149942421) (lf 1098955282677628940) (lf 117112149942421) (lf 117112149942421)) (lf 1139548161054703804)) (node (node (lf 1140973581) (lf 116558836432926) (lf 1140973581) (lf 1140973581)) (node (lf 134702322573461) (lf 738675561106538518) (lf 134702322573461) (lf 134702322573461)) (node (lf 6376054815) (lf 7231871364596804927524) (lf 6376054815) (lf 6376054815)) (lf 3522847)) (node (node (lf 1261056277933637652) (lf 11543429164) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 2056371) (lf 1130522266879852612) (lf 2056371) (lf 2056371)) (lf 15638241449) (lf 3178861)) (node (node (lf 8412490009117514285188) (lf 1144052852273938496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7181279307) (lf 8707538817509052563464) (lf 7181279307) (lf 7181279307)) (lf 7584194665) (lf 918829992434565166))) (node (node (node (lf 7453250302387237781643) (lf 131951059927056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458746023) (lf 1130531059214909452) (lf 131404458746023) (lf 131404458746023)) (node (lf 1777753) (lf 882783597659455502) (lf 1777753) (lf 1777753)) (lf 8523849793)) (node (node (lf 12013707411) (lf 7527055300772736909352) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508519) (lf 1098963531296833558) (lf 65424767508519) (lf 65424767508519)) (node (lf 827427) (lf 7231952430489609371686) (lf 827427) (lf 827427)) (lf 3408183)) (node (node (lf 10537312397) (lf 8855392014166615818286) (lf 10537312397) (lf 10537312397)) (node (lf 12685058205) (lf 138004547862608) (lf 12685058205) (lf 12685058205)) (lf 62129722466349) (lf 3187075)) (node (node (lf 2751782949) (lf 139652204838996) (lf 2751782949) (lf 2751782949)) (node (lf 59928551661581) (lf 972852292208951304) (lf 59928551661581) (lf 59928551661581)) (lf 16577896691) (lf 138546787147840)))) (node (node (node (node (lf 872488965) (lf 1144046255204073539) (lf 872488965) (lf 872488965)) (node (lf 128105521160359) (lf 698136016694919176) (lf 128105521160359) (lf 128105521160359)) (node (lf 130856783528078) (lf 8707529812508821061644) (lf 130856783528078) (lf 130856783528078)) (lf 1135041812513980596)) (node (node (lf 95118293049477) (lf 1144000075715313692) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583670313) (lf 1130531059349127182) (lf 7583670313) (lf 7583670313)) (node (lf 2056403) (lf 8560117993903508357140) (lf 2056403) (lf 2056403)) (lf 3227913)) (node (node (lf 954862087049461892) (lf 11274993704) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953558581) (lf 972868789379727398) (lf 35737953558581) (lf 35737953558581)) (node (lf 7315693605) (lf 9076770962947600744504) (lf 7315693605) (lf 7315693605)) (lf 3244369)) (node (node (lf 10604478608) (lf 139650057355316) (lf 10604478608) (lf 10604478608)) (node (lf 17114325151) (lf 1099008061853302892) (lf 17114325151) (lf 17114325151)) (lf 9298240007368016167116) (lf 711654507528044572))) (node (node (node (lf 13221601413) (lf 7527028265980833103888) (lf 13221601413) (lf 13221601413)) (node (lf 15772016811) (lf 972862740790706184) (lf 15772016811) (lf 15772016811)) (node (lf 64327135158341) (lf 9076545758776975998988) (lf 64327135158341) (lf 64327135158341)) (lf 1040507)) (node (node (lf 9961448981879765196806) (lf 783713200876404766) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 16308953267) (lf 882790749048438804) (lf 16308953267) (lf 16308953267)) (node (lf 16980386013) (lf 7969822184643240591382) (lf 16980386013) (lf 16980386013)) (lf 3424537)) (node (node (lf 100066162565266) (lf 1008900880973955116) (lf 100066162565266) (lf 100066162565266)) (node (lf 94905178124558540946620442) (lf 972878684984377400) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7986864231) (lf 9076870070726705397868) (lf 7986864231) (lf 7986864231)) (lf 3408225)) (node (node (lf 88255274414894044026257412) (lf 1144030862041055296) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1777861) (lf 5534662808028219293704) (lf 1777861) (lf 1777861)) (lf 17114718443) (lf 1134993975838007326))) (node (node (node (lf 9731907717) (lf 98965710602256) (lf 9731907717) (lf 9731907717)) (node (lf 1062944631225090188) (lf 1130494775330652172) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134705007206597) (lf 9076861010750892507148) (lf 134705007206597) (lf 134705007206597)) (lf 2089087)) (node (node (lf 1140957193) (lf 131951999451166) (lf 1140957193) (lf 1140957193)) (node (lf 134702591025317) (lf 1130504671606538262) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101321375) (lf 828752496758816804) (lf 15101321375) (lf 15101321375)) (lf 3309861)) (node (node (lf 253979) (lf 138550008840236) (lf 253979) (lf 253979)) (node (lf 9224227824150015983770) (lf 1130533261996294212) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 109412288176133265261412394) (lf 3342701)) (node (node (lf 30239321546759) (lf 13690912844) (lf 30239321546759) (lf 30239321546759)) (node (lf 13758980235) (lf 738665111048454152) (lf 13758980235) (lf 13758980235)) (lf 7584194641) (lf 1008905279020490804))) (node (node (node (lf 42333143965709) (lf 86871887822876) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071952929991475342) (lf 1098963530625744908) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510288981) (lf 972855590743834638) (lf 6510288981) (lf 6510288981)) (lf 8389533793)) (node (node (lf 14161436819) (lf 7822230227550390878248) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957911) (lf 1130494776941264932) (lf 101717107957911) (lf 101717107957911)) (node (lf 942115) (lf 882796791798988838) (lf 942115) (lf 942115)) (lf 3391803)) (node (node (lf 14832345229) (lf 123156980039726) (lf 14832345229) (lf 14832345229)) (node (lf 16980091037) (lf 135250333057104) (lf 16980091037) (lf 16980091037)) (lf 110016382146554406048989228) (lf 3441021)) (node (node (lf 2751782921) (lf 1144046255204073558) (lf 2751782921) (lf 2751782921)) (node (lf 112713566560397) (lf 5460875833932270125068) (lf 112713566560397) (lf 112713566560397)) (lf 16577880243) (lf 13691543628))))) (node (node (node (node (node (lf 286725) (lf 1335382) (lf 286725) (lf 286725)) (node (lf 3825541157) (lf 138553498501216) (lf 3825541157) (lf 3825541157)) (node (lf 990904631520952460) (lf 7231763265011608305676) (lf 990904631520952460) (lf 990904631520952460)) (lf 64329148440629)) (node (node (lf 86321394720907) (lf 7527046286976412385308) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362461229) (lf 1130485979371716622) (lf 4362461229) (lf 4362461229)) (node (lf 104576584825608356753915930) (lf 6789077440436839301140) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3187075)) (node (node (lf 5704687637) (lf 1008898681950699560) (lf 5704687637) (lf 5704687637)) (node (lf 135802102669463) (lf 972867689868099620) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990891) (lf 972868784883367974) (lf 1990891) (lf 1990891)) (lf 3178821)) (node (node (lf 10551960982613777399830) (lf 954862082686713908) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 1130533263338471512) (lf 8523358271) (lf 8523358271)) (lf 139104127639725) (lf 774708755769425936))) (node (node (node (lf 2483134469) (lf 1144052852273938499) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160329) (lf 738675560167014408) (lf 128105521160329) (lf 128105521160329)) (node (lf 1513271053890756684) (lf 8559964867118130970636) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 69826975031351)) (node (node (lf 7526974222789667537028) (lf 116558702215196) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7583834153) (lf 1130537656418992142) (lf 7583834153) (lf 7583834153)) (node (lf 6510321749) (lf 1062930883168305172) (lf 6510321749) (lf 6510321749)) (lf 3195149)) (node (node (lf 3691175955) (lf 139649252048936) (lf 3691175955) (lf 3691175955)) (node (lf 3825639465) (lf 1130533259983028262) (lf 3825639465) (lf 3825639465)) (node (lf 16443580645) (lf 9076861041537218084932) (lf 16443580645) (lf 16443580645)) (lf 3539285)) (node (node (lf 303139) (lf 12214517814) (lf 303139) (lf 303139)) (node (lf 614467) (lf 1130537662861443182) (lf 614467) (lf 614467)) (lf 9298240007367613317292) (lf 1008892084880957468))) (node (node (node (lf 1006706695) (lf 6420241635954756255760) (lf 1006706695) (lf 1006706695)) (node (lf 7315234853) (lf 1071941932593037320) (lf 7315234853) (lf 7315234853)) (node (lf 64327135043605) (lf 8707691942095406694412) (lf 64327135043605) (lf 64327135043605)) (lf 2056427)) (node (node (lf 11745239183) (lf 100066161770526) (lf 11745239183) (lf 11745239183)) (node (lf 64325255864357) (lf 972858891627593748) (lf 64325255864357) (lf 64325255864357)) (node (lf 16980353229) (lf 972859988790345750) (lf 16980353229) (lf 16980353229)) (lf 3473693)) (node (node (lf 5972877321) (lf 918828887755554860) (lf 5972877321) (lf 5972877321)) (node (lf 2056381) (lf 1130534360702631992) (lf 2056381) (lf 2056381)) (lf 13282160193960349040680) (lf 3178857)) (node (node (lf 125906229469349) (lf 1080987063388209216) (lf 125906229469349) (lf 125906229469349)) (node (lf 1908873) (lf 6789068426640514777096) (lf 1908873) (lf 1908873)) (lf 62129856946281) (lf 783720904101576748))) (node (node (node (lf 1006739467) (lf 8855355968876922372112) (lf 1006739467) (lf 1006739467)) (node (lf 3154468903) (lf 85221547048972) (lf 3154468903) (lf 3154468903)) (node (lf 9002984002601856041108) (lf 738668409583337486) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1148555360443678942)) (node (node (lf 9731956877) (lf 9372080983420424912926) (lf 9731956877) (lf 9731956877)) (node (lf 6936804533563976614036) (lf 1130522263792844822) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288977) (lf 1044925280483409956) (lf 6510288977) (lf 6510288977)) (lf 3309863)) (node (node (lf 1269907) (lf 1008901980485582894) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 1107993270875504708) (lf 4094074909) (lf 4094074909)) (lf 16040943787) (lf 3482023)) (node (node (lf 88859811120685952352403462) (lf 139651667968076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 8560036922513145774088) (lf 44535388921869) (lf 44535388921869)) (lf 132507192107241) (lf 112155286855744)))) (node (node (node (node (lf 1204357) (lf 15033172035) (lf 1204357) (lf 1204357)) (node (lf 3825541129) (lf 9372081028500401651824) (lf 3825541129) (lf 3825541129)) (node (lf 1062970472097415308) (lf 5534689831825006821388) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 13724904574675183108148)) (node (node (lf 112710479093899) (lf 810733699129049116) (lf 112710479093899) (lf 112710479093899)) (node (lf 3154452497) (lf 1130504671069667342) (lf 3154452497) (lf 3154452497)) (node (lf 2056413) (lf 738671708118220820) (lf 2056413) (lf 2056413)) (lf 3293443)) (node (node (lf 117110136283283) (lf 8855355982071061905448) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322663) (lf 1107975678689460260) (lf 135802505322663) (lf 135802505322663)) (node (lf 1876069) (lf 882806687403638840) (lf 1876069) (lf 1876069)) (lf 3342661)) (node (node (lf 14966579351) (lf 8855355988668131672116) (lf 14966579351) (lf 14966579351)) (node (lf 4228243487) (lf 1130533264412213352) (lf 4228243487) (lf 4228243487)) (lf 132507057823917) (lf 918813493921341456))) (node (node (node (lf 4630814725) (lf 85771570872336) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962468488) (lf 828747552714588168) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1728595) (lf 7969732107153134878732) (lf 1728595) (lf 1728595)) (lf 17047675122)) (node (node (lf 7527046286980976582788) (lf 138548935098396) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11216124835161132302352) (lf 738675560972320788) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 6241820749) (lf 738672807629848598) (lf 6241820749) (lf 6241820749)) (lf 3244303)) (node (node (lf 47832447049751) (lf 810742495222071340) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717040857256) (lf 1130537658029604902) (lf 101717040857256) (lf 101717040857256)) (node (lf 15906676901) (lf 1071984262045827152) (lf 15906676901) (lf 15906676901)) (lf 3539287)) (node (node (lf 1351843) (lf 139650191573046) (lf 1351843) (lf 1351843)) (node (lf 11953868503918561476612) (lf 5534653800828964536328) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 13503584177088541540398) (lf 1134992876326379548))) (node (node (node (lf 2617368583) (lf 8855211853688846254096) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125925) (lf 1107970729612066824) (lf 130303739125925) (lf 130303739125925)) (node (lf 134704738771155) (lf 8560172032700990390284) (lf 134704738771155) (lf 134704738771155)) (lf 114852565098911132447113276)) (node (node (lf 783713206245908618) (lf 10603724830) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702591025331) (lf 1130533258775068692) (lf 134702591025331) (lf 134702591025331)) (node (lf 8523620447) (lf 9076843001849941131286) (lf 8523620447) (lf 8523620447)) (lf 3408159)) (node (node (lf 5973155861) (lf 9298113870836938735660) (lf 5973155861) (lf 5973155861)) (node (lf 2056383) (lf 138001863278660) (lf 2056383) (lf 2056383)) (lf 1621357445551783976) (lf 3309929)) (node (node (lf 125905692565637) (lf 1144046255204073536) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638143113) (lf 6789077433839769534472) (lf 15638143113) (lf 15638143113)) (lf 7584211049) (lf 11544059948))) (node (node (node (lf 13624254603) (lf 1080943082923016208) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 972854493581082636) (lf 96218744414351) (lf 96218744414351)) (node (lf 12617996333166656897046) (lf 828740402130911246) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 9408965512754617893054)) (node (node (lf 1204243) (lf 8264916056523206393896) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 1130533258909286422) (lf 1499191) (lf 1499191)) (node (lf 123709958095064) (lf 1107975676206120996) (lf 123709958095064) (lf 123709958095064)) (lf 3244337)) (node (node (lf 10478164980977407000588) (lf 7822338317239982850094) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389107741) (lf 127553751547984) (lf 8389107741) (lf 8389107741)) (lf 68726792478765) (lf 3252619)) (node (node (lf 100066833784994) (lf 9298239993616737894484) (lf 100066833784994) (lf 100066833784994)) (node (lf 44535388872717) (lf 8560117987306438590472) (lf 44535388872717) (lf 44535388872717)) (lf 16175186152) (lf 131948912074816)))) (node (node (node (node (lf 1335443) (lf 16107044931) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 16844980251) (lf 92919941079177) (lf 92919941079177)) (node (lf 1958111) (lf 666609716033650700) (lf 1958111) (lf 1958111)) (lf 139104664461525)) (node (node (lf 95118293082253) (lf 954848888547180572) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583686673) (lf 137998239399950) (lf 7583686673) (lf 7583686673)) (node (lf 2056415) (lf 7231952420594004721684) (lf 2056415) (lf 2056415)) (lf 3514795)) (node (node (lf 810733704834072708) (lf 9298113868637915480104) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 1130511269750145062) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047258149) (lf 1044936275599687736) (lf 7047258149) (lf 7047258149)) (lf 3539277)) (node (node (lf 15100797085) (lf 123157382692916) (lf 15100797085) (lf 15100797085)) (node (lf 17114325175) (lf 1130538761970434152) (lf 17114325175) (lf 17114325175)) (lf 139104127590605) (lf 10939924496))) (node (node (node (lf 13221568645) (lf 6420223621556246741008) (lf 13221568645) (lf 13221568645)) (node (lf 11611234443) (lf 1130511267736879112) (lf 11611234443) (lf 11611234443)) (node (lf 16309182611) (lf 747674509326467084) (lf 16309182611) (lf 16309182611)) (lf 139654554599606)) (node (node (lf 81604190059559036492267526) (lf 774706001621647390) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12148170899) (lf 828743703551475732) (lf 12148170899) (lf 12148170899)) (node (lf 8389369885) (lf 7231871356900223533078) (lf 8389369885) (lf 8389369885)) (lf 3227927)) (node (node (lf 10604437650) (lf 100067101294636) (lf 10604437650) (lf 10604437650)) (node (lf 516157) (lf 1130511270958104632) (lf 516157) (lf 516157)) (node (lf 7449944167) (lf 9076861052532334362712) (lf 7449944167) (lf 7449944167)) (lf 3490139)) (node (node (lf 1351717) (lf 1080980466318344256) (lf 1351717) (lf 1351717)) (node (lf 14295867589) (lf 7969624018563054534664) (lf 14295867589) (lf 14295867589)) (lf 17114734831) (lf 1008893184392585246))) (node (node (node (lf 2751602697) (lf 8264925050528321617936) (lf 2751602697) (lf 2751602697)) (node (lf 130303739076749) (lf 698140415009931276) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237781) (lf 8560262104693537964044) (lf 121510599237781) (lf 121510599237781)) (lf 1139548161054572732)) (node (node (lf 1140973577) (lf 1080950779504410654) (lf 1140973577) (lf 1140973577)) (node (lf 103916265447573) (lf 747682760361295894) (lf 103916265447573) (lf 103916265447573)) (node (lf 8523603999) (lf 747687703466000420) (lf 8523603999) (lf 8523603999)) (lf 3178789)) (node (node (lf 1261056277933621256) (lf 123156845821996) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1400987) (lf 1044942876092203076) (lf 1400987) (lf 1400987)) (lf 16175145129) (lf 3195245)) (node (node (lf 8412526037914533249156) (lf 8265096220299510841420) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5167996939) (lf 9076473698983914684424) (lf 5167996939) (lf 5167996939)) (lf 62129722695761) (lf 954858789453594670))) (node (node (node (lf 1155085) (lf 9298239956233342550032) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 1062934733606715404) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332287348821) (lf 7969876223440722624526) (lf 53332287348821) (lf 53332287348821)) (lf 8523751521)) (node (node (lf 14161191059) (lf 8264925063722461151272) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 1130537656955863062) (lf 65424633159703) (lf 65424633159703)) (node (lf 876647) (lf 828753596270444582) (lf 876647) (lf 876647)) (lf 3506487)) (node (node (lf 12684861589) (lf 1080959575597432878) (lf 12684861589) (lf 12684861589)) (node (lf 16980091061) (lf 130852286480464) (lf 16980091061) (lf 16980091061)) (lf 68726792233005) (lf 3219847)) (node (node (lf 22542605918217) (lf 15033172054) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344237589254090412032012) (lf 1062924286098538504) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16443662547) (lf 139648916504640)))) (node (node (node (node (lf 1409359877) (lf 16912769148) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402121) (lf 1130481580922486792) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192781) (lf 6124994649384040972300) (lf 62128917192781) (lf 62128917192781)) (lf 1135041812513849524)) (node (node (lf 112710479093893) (lf 7822338307344378200092) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362444817) (lf 1062934733740933134) (lf 4362444817) (lf 4362444817)) (node (lf 1728667) (lf 8707691946493453205524) (lf 1728667) (lf 1728667)) (lf 3293449)) (node (node (lf 7822230220957683957892) (lf 8855446054063609479208) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825655861) (lf 1130522264866586662) (lf 3825655861) (lf 3825655861)) (node (lf 7852564549) (lf 9076861034940148318264) (lf 7852564549) (lf 7852564549)) (lf 3293521)) (node (node (lf 123155906789520) (lf 100061330014262) (lf 123155906789520) (lf 123155906789520)) (node (lf 1144019320927797406) (lf 1130537662727225452) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 9298240007368016167084) (lf 783715955829489692))) (node (node (node (lf 11074183301) (lf 7822176171160722800656) (lf 11074183301) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 1044920334828765192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327403610181) (lf 7231952416195958210572) (lf 64327403610181) (lf 64327403610181)) (lf 1007723)) (node (node (lf 9961448981879698046982) (lf 95668115193886) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16308920467) (lf 1130511268542185492) (lf 16308920467) (lf 16308920467)) (node (lf 15101304989) (lf 8707691947592964833302) (lf 15101304989) (lf 15101304989)) (lf 3490073)) (node (node (lf 1543675913) (lf 1080958476085624876) (lf 1543675913) (lf 1543675913)) (node (lf 1564861) (lf 1044936279022436408) (lf 1564861) (lf 1564861)) (node (lf 7449927719) (lf 9076897092324469669996) (lf 7449927719) (lf 7449927719)) (lf 3440993)) (node (node (lf 99517413531813) (lf 131948912230464) (lf 99517413531813) (lf 99517413531813)) (node (lf 1908933) (lf 6789041405042750504968) (lf 1908933) (lf 1908933)) (lf 16040943791) (lf 1144001175226966046))) (node (node (node (lf 11342520453) (lf 100065222246416) (lf 11342520453) (lf 11342520453)) (node (lf 1062952877763674252) (lf 828747552983023628) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121510330671253) (lf 6789068429939049660430) (lf 121510330671253) (lf 121510330671253)) (lf 8523800687)) (node (node (lf 44531361882121) (lf 9298239963929923944478) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025301) (lf 882790749182656534) (lf 134702591025301) (lf 134702591025301)) (node (lf 2089183) (lf 8560118002699601379364) (lf 2089183) (lf 2089183)) (lf 3326245)) (node (node (lf 221203) (lf 139649520484396) (lf 221203) (lf 221203)) (node (lf 4362575925) (lf 1071964473856475204) (lf 4362575925) (lf 4362575925)) (lf 16040960235) (lf 3162479)) (node (node (lf 88858040197222780681601030) (lf 123158993305676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1925323) (lf 8560027915313891016712) (lf 1925323) (lf 1925323)) (lf 7584161873) (lf 12080930868))) (node (node (node (lf 42334217707533) (lf 6346436651858344083484) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176664260750) (lf 1130537656284774412) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101272277) (lf 1044913185855504398) (lf 15101272277) (lf 15101272277)) (lf 8389533761)) (node (node (lf 7748434236364146507923) (lf 98967321215016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 828752501791981604) (lf 105015777091751) (lf 105015777091751)) (node (lf 106994141370981130044981282) (lf 7969876236634862157862) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506491)) (node (node (lf 121506572181645) (lf 131953073193006) (lf 121506572181645) (lf 121506572181645)) (node (lf 1135011022027194524) (lf 138005219033168) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 139104396091627) (lf 3539325)) (node (node (lf 7046766631) (lf 16912449622) (lf 7046766631) (lf 7046766631)) (node (lf 130306960629957) (lf 5534662810227242549260) (lf 130306960629957) (lf 130306960629957)) (lf 16309182643) (lf 13690830915))))) (node (node (node (node (node (lf 548871) (lf 704579) (lf 548871) (lf 548871)) (node (lf 2751766537) (lf 139653010145376) (lf 2751766537) (lf 2751766537)) (node (lf 1062962225558880396) (lf 639588118269378572) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 68727329169461)) (node (node (lf 95117487743115) (lf 774704903586414620) (lf 95117487743115) (lf 95117487743115)) (node (lf 3154485265) (lf 738675560569667598) (lf 3154485265) (lf 3154485265)) (node (lf 1827037) (lf 675621313334919188) (lf 1827037) (lf 1827037)) (lf 3195139)) (node (node (lf 46732801187861) (lf 1080956277062369320) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 1044925283906158628) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925283) (lf 1044926379995037734) (lf 1925283) (lf 1925283)) (lf 3195205)) (node (node (lf 10551960982613777399822) (lf 12080119860) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309039) (lf 1071975468972752984) (lf 4228309039) (lf 4228309039)) (lf 130307900154029) (lf 783715955024183312))) (node (node (node (lf 4630618117) (lf 6198808649475800924176) (lf 4630618117) (lf 4630618117)) (node (lf 828755251310133384) (lf 1130493675550572552) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1513271052884082704) (lf 6125057699778824273932) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 13798732086116386390070)) (node (node (lf 7527046280383705464964) (lf 10469687324) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7583637521) (lf 1107970730014720014) (lf 7583637521) (lf 7583637521)) (node (lf 6510321741) (lf 9003074038853966594068) (lf 6510321741) (lf 6510321741)) (lf 3244301)) (node (node (lf 3691241495) (lf 783720897457799212) (lf 3691241495) (lf 3691241495)) (node (lf 4362543145) (lf 1071947981182058534) (lf 4362543145) (lf 4362543145)) (node (lf 15638241445) (lf 1044953867785797712) (lf 15638241445) (lf 15638241445)) (lf 3359063)) (node (node (lf 319523) (lf 123157516910646) (lf 319523) (lf 319523)) (node (lf 680003) (lf 1108016360619688046) (lf 680003) (lf 680003)) (lf 1957999) (lf 1080949679992627228))) (node (node (node (lf 1543577607) (lf 774698305040252944) (lf 1543577607) (lf 1543577607)) (node (lf 7315234829) (lf 1130534357481406472) (lf 7315234829) (lf 7315234829)) (node (lf 102762974726248130400632900) (lf 9076626823570268815372) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2072701)) (node (node (lf 10671480971) (lf 954849988058808350) (lf 10671480971) (lf 10671480971)) (node (lf 64324987297813) (lf 1044920335634071572) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832738461) (lf 1044917583902015510) (lf 14832738461) (lf 14832738461)) (lf 3490077)) (node (node (lf 5973155863) (lf 8855355984270085161004) (lf 5973155863) (lf 5973155863)) (node (lf 1564851) (lf 1130537659237564472) (lf 1564851) (lf 1564851)) (lf 13282160193960349040680) (lf 3211625)) (node (node (lf 125905424130181) (lf 15033172032) (lf 125905424130181) (lf 125905424130181)) (node (lf 15638143173) (lf 666607517010395144) (lf 15638143173) (lf 15638143173)) (lf 62129856946257) (lf 94568939257900))) (node (node (node (lf 80396297311661228071944203) (lf 112159850332176) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 3154436111) (lf 137998105182220) (lf 3154436111) (lf 3154436111)) (node (lf 9003002018649834291348) (lf 7231871352502177021966) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1148555360443678910)) (node (node (lf 9731956873) (lf 6420241649148895789096) (lf 9731956873) (lf 9731956873)) (node (lf 9002857885867424759972) (lf 1044920335768289302) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12986944728738600517712) (lf 1062939679261327396) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326247)) (node (node (lf 1269899) (lf 1080959575597252654) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 1130538759554515012) (lf 8389107765) (lf 8389107765)) (lf 9224444023324234301610) (lf 3195253)) (node (node (lf 100617059377319) (lf 14227783764) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551710789) (lf 7231952413996934955016) (lf 59928551710789) (lf 59928551710789)) (lf 132507124990184) (lf 116553870237760)))) (node (node (node (node (lf 1335429) (lf 1135030259721961539) (lf 1335429) (lf 1335429)) (node (lf 7046897705) (lf 139654889193596) (lf 7046897705) (lf 7046897705)) (node (lf 1958091) (lf 6124985642184786214924) (lf 1958091) (lf 1958091)) (lf 139104664576213)) (node (node (lf 86321394720901) (lf 7527082315773431414812) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583686697) (lf 882790748645785614) (lf 7583686697) (lf 7583686697)) (node (lf 1810587) (lf 8707601874500905631764) (lf 1810587) (lf 1810587)) (lf 3318163)) (node (node (lf 99516339626117) (lf 9298077839840896450600) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968320663) (lf 828753601303609382) (lf 135801968320663) (lf 135801968320663)) (node (lf 7315726437) (lf 8560172056890246201400) (lf 7315726437) (lf 7315726437)) (lf 3391821)) (node (node (lf 105014031999119) (lf 9298077846437966217268) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341855) (lf 1071984265065775208) (lf 8523341855) (lf 8523341855)) (lf 139104396091597) (lf 1008895936393117712))) (node (node (node (lf 9463472261) (lf 6715326490739862650896) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279962452104) (lf 1130504670667014152) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5839167571) (lf 8560027917512914272268) (lf 5839167571) (lf 5839167571)) (lf 139654554599606)) (node (node (lf 1171471) (lf 139648446742556) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 747682760227078164) (lf 3691421747) (lf 3691421747)) (node (lf 8389369941) (lf 7969732112650693017622) (lf 8389369941) (lf 8389369941)) (lf 3293455)) (node (node (lf 84023517546408279781031942) (lf 7527082324569524437036) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416630964) (lf 1107976778201088038) (lf 12416630964) (lf 12416630964)) (node (lf 16443547845) (lf 1108013059601662032) (lf 16443547845) (lf 16443547845)) (lf 3359067)) (node (node (lf 1368227) (lf 954875276826345536) (lf 1368227) (lf 1368227)) (node (lf 11953940561512599404548) (lf 6789032397843495747592) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 140203907735787) (lf 1144000075715338268))) (node (node (node (lf 2617434119) (lf 94567664025616) (lf 2617434119) (lf 2617434119)) (node (lf 130303739125901) (lf 1130538755527983112) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307530389) (lf 972854491232206860) (lf 119311307530389) (lf 119311307530389)) (lf 139104664527069)) (node (node (lf 1187857) (lf 1134993975837982750) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 1071941933398343700) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510338079) (lf 9076861016248450646038) (lf 6510338079) (lf 6510338079)) (lf 3440927)) (node (node (lf 5973155849) (lf 9371900847131911159852) (lf 5973155849) (lf 5973155849)) (node (lf 1466539) (lf 972885277557686299) (lf 1466539) (lf 1466539)) (lf 16175145189) (lf 3342697)) (node (node (lf 6641602578041397330052) (lf 16912449600) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127557845942408) (lf 675614716265152520) (lf 127557845942408) (lf 127557845942408)) (lf 925807) (lf 11543273516))) (node (node (node (lf 11476787339) (lf 9664380944) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 1130522263121756172) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215151126) (lf 7969822180245194080270) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8523849841)) (node (node (lf 82814444134824463330082835) (lf 8855211866882985787432) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424767508531) (lf 1071941933532561430) (lf 65424767508531) (lf 65424767508531)) (node (lf 843877) (lf 8781695104366632828964) (lf 843877) (lf 843877)) (lf 3424565)) (node (node (lf 10478164998020038606868) (lf 8855355985369596788782) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 95509714830349899516968988) (lf 138004279394384) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 68727060930637) (lf 3277175)) (node (node (lf 100067236438178) (lf 9372026969911710318676) (lf 100067236438178) (lf 100067236438178)) (node (lf 59928820162573) (lf 8707691939896383438856) (lf 59928820162573) (lf 59928820162573)) (lf 16175169768) (lf 1335360)))) (node (node (node (node (lf 89070240874628) (lf 1135039055815114819) (lf 89070240874628) (lf 89070240874628)) (node (lf 128104447402149) (lf 698134917183275016) (lf 128104447402149) (lf 128104447402149)) (node (lf 1826959) (lf 7969660049559096819724) (lf 1826959) (lf 1826959)) (lf 139104664461493)) (node (node (lf 112710479126669) (lf 1080949679992602652) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362444841) (lf 1130522263255973902) (lf 4362444841) (lf 4362444841)) (node (lf 1826971) (lf 828743700665794580) (lf 1826971) (lf 1826971)) (lf 3178761)) (node (node (lf 954848892909928580) (lf 9371900844932887904296) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 91269867634726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852630117) (lf 1062950674377605176) (lf 7852630117) (lf 7852630117)) (lf 3178833)) (node (node (lf 15100797073) (lf 131953475846196) (lf 15100797073) (lf 15100797073)) (node (lf 12819226783) (lf 1071986464089030764) (lf 12819226783) (lf 12819226783)) (lf 139104127590573) (lf 1134986279256612880))) (node (node (node (lf 10000375941) (lf 6641584550441164013584) (lf 10000375941) (lf 10000375941)) (node (lf 15772000427) (lf 85221278613512) (lf 15772000427) (lf 15772000427)) (node (lf 133055135768722) (lf 7969741114352389636108) (lf 133055135768722) (lf 133055135768722)) (lf 2056315)) (node (node (lf 9961376916589078724614) (lf 7527046288075924013086) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16308936883) (lf 1130504671472320532) (lf 16308936883) (lf 16308936883)) (node (lf 15101305045) (lf 747680006884605974) (lf 15101305045) (lf 15101305045)) (lf 3375385)) (node (node (lf 12215050386) (lf 954857684640202796) (lf 12215050386) (lf 12215050386)) (node (lf 1007677) (lf 101165472284728) (lf 1007677) (lf 1007677)) (node (lf 7986815079) (lf 8781713156148537688168) (lf 7986815079) (lf 7986815079)) (lf 3318163)) (node (node (lf 88255274378863047984037892) (lf 14227767360) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 8707493781512778776584) (lf 125908377247941) (lf 125908377247941)) (lf 140203907735727) (lf 10940039198))) (node (node (node (lf 9740061023700435124228) (lf 95667175669776) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 846771849111306380) (lf 738675560435449868) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311307415701) (lf 9076770938758344933388) (lf 119311307415701) (lf 119311307415701)) (lf 1139548160517701820)) (node (node (lf 44531361898505) (lf 10603905054) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702859493557) (lf 1130494776001740822) (lf 134702859493557) (lf 134702859493557)) (node (lf 1843423) (lf 8560036937906308562980) (lf 1843423) (lf 1843423)) (lf 3195173)) (node (node (lf 1269787) (lf 131952938975276) (lf 1269787) (lf 1269787)) (node (lf 2056363) (lf 1130531062973005892) (lf 2056363) (lf 2056363)) (lf 131957033566376) (lf 3244397)) (node (node (lf 8412526040113556504708) (lf 8855392030659290234956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679563) (lf 6125057697579801018376) (lf 1679563) (lf 1679563)) (lf 7584194665) (lf 1080959579020197934))) (node (node (node (lf 24740957888523) (lf 138548129792016) (lf 24740957888523) (lf 24740957888523)) (node (lf 855780147877691534) (lf 1130533258238197772) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5973401685) (lf 8560172033800502018062) (lf 5973401685) (lf 5973401685)) (lf 8523751489)) (node (node (lf 12013723795) (lf 8855220874082240544808) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 1130538756467507222) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942183) (lf 8560118003799113007142) (lf 942183) (lf 942183)) (lf 3277113)) (node (node (lf 14832345237) (lf 11677646894) (lf 14832345237) (lf 14832345237)) (node (lf 12684992669) (lf 138004682096720) (lf 12684992669) (lf 12684992669)) (lf 110016824881924623630630988) (lf 3391869)) (node (node (lf 57727112241189) (lf 16107044950) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947084) (lf 9003074032256896827400) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16443662515) (lf 139646432993344)))) (node (node (node (node (lf 2483101701) (lf 16912449603) (lf 2483101701) (lf 2483101701)) (node (lf 101716168319113) (lf 698139315229851656) (lf 101716168319113) (lf 101716168319113)) (node (lf 53331750395921) (lf 6789077436038792790028) (lf 53331750395921) (lf 53331750395921)) (lf 1103514964915290292)) (node (node (lf 112711552835717) (lf 112160655638556) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583834157) (lf 1130533258372415502) (lf 7583834157) (lf 7583834157)) (node (lf 2056395) (lf 9002839851673342902292) (lf 2056395) (lf 2056395)) (lf 3326217)) (node (node (lf 954862087519248516) (lf 123156577386536) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362543159) (lf 1044926383417786406) (lf 4362543159) (lf 4362543159)) (node (lf 7852564517) (lf 972885277557784644) (lf 7852564517) (lf 7852564517)) (lf 3375445)) (node (node (lf 15033680028) (lf 12214337590) (lf 15033680028) (lf 15033680028)) (node (lf 4362575929) (lf 1108015261108060268) (lf 4362575929) (lf 4362575929)) (lf 8855504637150434525356) (lf 810733699330375708))) (node (node (node (lf 13221666949) (lf 8264898028930557345808) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 1130531058946473992) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 828739302619283468) (lf 48933972254741) (lf 48933972254741)) (lf 2072827)) (node (node (lf 9731956875) (lf 98966650126366) (lf 9731956875) (lf 9731956875)) (node (lf 8929043885775664726162) (lf 85222083919892) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14832804045) (lf 8781478923887937257494) (lf 14832804045) (lf 14832804045)) (lf 3375389)) (node (node (lf 3825393685) (lf 11543248940) (lf 3825393685) (lf 3825393685)) (node (lf 1548467) (lf 1130531062167699512) (lf 1548467) (lf 1548467)) (lf 7986798631) (lf 3514795)) (node (node (lf 95119098552453) (lf 704576) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613961) (lf 639585919246123016) (lf 1613961) (lf 1613961)) (lf 17114718383) (lf 774711505823563816))) (node (node (node (lf 11342585993) (lf 1008885487811166224) (lf 11342585993) (lf 11342585993)) (node (lf 8707709974640019669132) (lf 882782497342185484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134704470204565) (lf 7231790287708884205582) (lf 134704470204565) (lf 134704470204565)) (lf 69826975227999)) (node (node (lf 5435957261) (lf 9372026940224896368670) (lf 5435957261) (lf 5435957261)) (node (lf 103915996881045) (lf 1130511268676403222) (lf 103915996881045) (lf 103915996881045)) (node (lf 1826975) (lf 8707691955289546227748) (lf 1826975) (lf 1826975)) (lf 3162407)) (node (node (lf 221195) (lf 98967723868206) (lf 221195) (lf 221195)) (node (lf 4362575917) (lf 1130534361507938372) (lf 4362575917) (lf 4362575917)) (lf 15906726091) (lf 3244399)) (node (node (lf 88859811120685952419553314) (lf 131955086458956) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1663115) (lf 8707601867903835865096) (lf 1663115) (lf 1663115)) (lf 925801) (lf 100060054945846))) (node (node (node (lf 42334217805837) (lf 6641584557038233780252) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176664227982) (lf 1107970729880502284) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15034163412) (lf 1098956382189256718) (lf 15034163412) (lf 15034163412)) (lf 8389402689)) (node (node (lf 1220629) (lf 100066832859176) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 882795697320525860) (lf 105015777091735) (lf 105015777091735)) (node (lf 1925349) (lf 8560172046994641551398) (lf 1925349) (lf 1925349)) (lf 3277117)) (node (node (lf 8117414155484147122316) (lf 138550143057966) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 1044953871208480856) (lf 1564735) (lf 1564735)) (lf 132507057873101) (lf 3359103)) (node (node (lf 31338833174537) (lf 17046683734) (lf 31338833174537) (lf 31338833174537)) (node (lf 121509793800333) (lf 6051171644292049518604) (lf 121509793800333) (lf 121509793800333)) (lf 9224480056519836713138) (lf 1144026463994478659))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080987063388209219) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 138554572243056) (lf 7046766629) (lf 7046766629)) (node (lf 1062970472097464460) (lf 7969633027961332547596) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 13724936101522781798484)) (node (node (lf 112709673787531) (lf 94568469331996) (lf 112709673787531) (lf 112709673787531)) (node (lf 7583686701) (lf 747682759824424974) (lf 7583686701) (lf 7583686701)) (node (lf 1810643) (lf 7969669061156398088212) (lf 1810643) (lf 1810643)) (lf 3219847)) (node (node (lf 99516339626131) (lf 11274813480) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418983) (lf 1062939682415673380) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990819) (lf 1107976775717748774) (lf 1990819) (lf 1990819)) (lf 3227973)) (node (node (lf 10671546511) (lf 1144013269854847028) (lf 10671546511) (lf 10671546511)) (node (lf 4228309023) (lf 1130534362850115672) (lf 4228309023) (lf 4228309023)) (lf 139104396091621) (lf 89619861864464))) (node (node (node (lf 2483200005) (lf 6641530507245635469328) (lf 2483200005) (lf 2483200005)) (node (lf 1044936279962468516) (lf 747682759421771784) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1513271053890756624) (lf 6789140486433576091660) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 13798700558169410289718)) (node (node (lf 7527046286980976582794) (lf 123155772080156) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7583834129) (lf 1130538755930636302) (lf 7583834129) (lf 7583834129)) (node (lf 8389402717) (lf 9076861015148939018260) (lf 8389402717) (lf 8389402717)) (lf 3162383)) (node (node (lf 5838725143) (lf 7527055302971760164908) (lf 5838725143) (lf 5838725143)) (node (lf 11511056563710617616424) (lf 1130534359494672422) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 16443613413) (lf 1108004263508508752) (lf 16443613413) (lf 16443613413)) (lf 3408215)) (node (node (lf 352291) (lf 131953610063926) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 5239505895649074839560) (lf 1613893) (lf 1613893)) (lf 13503521126143666995246) (lf 10940022812))) (node (node (node (lf 2617319431) (lf 7527046280379342618640) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 1098963530357309448) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762089264516544363790356) (lf 882782498147827724) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8389566573)) (node (node (lf 11745222795) (lf 86867190480926) (lf 11745222795) (lf 11745222795)) (node (lf 93089501971846011145191444) (lf 1130531059751780372) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16980353181) (lf 1062931982679932950) (lf 16980353181) (lf 16980353181)) (lf 3522845)) (node (node (lf 3825377289) (lf 112161729380396) (lf 3825377289) (lf 3825377289)) (node (lf 1564843) (lf 107757508788251) (lf 1564843) (lf 1564843)) (lf 1621353597059760168) (lf 3228009)) (node (node (lf 99517413499013) (lf 16107044928) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564237449) (lf 7969660047360073564168) (lf 14564237449) (lf 14564237449)) (lf 7584211053) (lf 918828892922937388))) (node (node (node (lf 9597722763) (lf 9298077826646756917264) (lf 9597722763) (lf 9597722763)) (node (lf 7449468967) (lf 972854491231772684) (lf 7449468967) (lf 7449468967)) (node (lf 65426915254295) (lf 747675608838094862) (lf 65426915254295) (lf 65426915254295)) (lf 1148555360443547838)) (node (node (lf 9731940489) (lf 774711499179786280) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424759956) (lf 1130531059885998102) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101321433) (lf 1071946878650286116) (lf 15101321433) (lf 15101321433)) (lf 3178801)) (node (node (lf 1286173) (lf 11677466670) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 118757658394704) (lf 4094009373) (lf 4094009373)) (lf 1941613) (lf 3309941)) (node (node (lf 819750800968704162) (lf 123159530176596) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 42336231399437) (lf 828737103596027912) (lf 42336231399437) (lf 42336231399437)) (lf 132507124990184) (lf 123151745310784)))) (node (node (node (node (lf 1204363) (lf 1144037459110920259) (lf 1204363) (lf 1204363)) (node (lf 7046766601) (lf 85221547401228) (lf 7046766601) (lf 7046766601)) (node (lf 1663119) (lf 6789068428839538032652) (lf 1663119) (lf 1663119)) (lf 139104664576181)) (node (node (lf 95117487743109) (lf 98966515908636) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362461201) (lf 1130511268139532302) (lf 4362461201) (lf 4362461201)) (node (lf 1827027) (lf 7231871355800711905300) (lf 1827027) (lf 1827027)) (lf 3350935)) (node (node (lf 117108525670533) (lf 9371864816135868874792) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 1130504672680280102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852597349) (lf 8707746009480191049784) (lf 7852597349) (lf 7852597349)) (lf 3457357)) (node (node (lf 8191210140077751713934) (lf 116560312827956) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 1130534363923857512) (lf 12819292335) (lf 12819292335)) (lf 139104396091565) (lf 1008885487811190800))) (node (node (node (lf 10000343173) (lf 7526983229984559317008) (lf 10000343173) (lf 10000343173)) (node (lf 3154485291) (lf 882780298318929928) (lf 3154485291) (lf 3154485291)) (node (lf 16309199059) (lf 6789149493632830849036) (lf 16309199059) (lf 16309199059)) (lf 16577872054)) (node (node (lf 25840603766799) (lf 9372080982320913285148) (lf 25840603766799) (lf 25840603766799)) (node (lf 7717969971) (lf 1130494775867523092) (lf 7717969971) (lf 7717969971)) (node (lf 6241820701) (lf 8560027923010472411158) (lf 6241820701) (lf 6241820701)) (lf 3358995)) (node (node (lf 100615985488019) (lf 7822230229749414133804) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416630952) (lf 1130538757541249062) (lf 12416630952) (lf 12416630952)) (node (lf 16443547813) (lf 1071986461069115472) (lf 16443547813) (lf 16443547813)) (lf 3391835)) (node (node (lf 1400995) (lf 13690830912) (lf 1400995) (lf 1400995)) (node (lf 11953940565910645915652) (lf 7231754255613330292744) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16175194347) (lf 819741998096760862))) (node (node (node (lf 1122313) (lf 9297933711458680799248) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 698136016963354636) (lf 103915460010125) (lf 103915460010125)) (node (lf 134704470319301) (lf 1044912086343876620) (lf 134704470319301) (lf 134704470319301)) (lf 1139548161054703836)) (node (node (lf 9346855575561) (lf 1144001175226941470) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573477) (lf 1107970730417373204) (lf 134702322573477) (lf 134702322573477)) (node (lf 8523604055) (lf 6789149506826970382372) (lf 8523604055) (lf 8523604055)) (lf 3490079)) (node (node (lf 1261056275651919880) (lf 1080958476085805100) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1466523) (lf 972885282054144068) (lf 1466523) (lf 1466523)) (lf 132506789388457) (lf 3506539)) (node (node (lf 8412526040113757855906) (lf 17046683712) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663051) (lf 7969669054559328321544) (lf 1663051) (lf 1663051)) (lf 7584211025) (lf 95662008434734))) (node (node (node (lf 13624500363) (lf 123154966773776) (lf 13624500363) (lf 13624500363)) (node (lf 105015105872015) (lf 1044920335097200652) (lf 105015105872015) (lf 105015105872015)) (node (lf 12618104422856315822102) (lf 8560117990604973473806) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 8523849825)) (node (node (lf 10134659219) (lf 783718698434543656) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 1130534358420930582) (lf 31339772698647) (lf 31339772698647)) (node (lf 876645) (lf 9076861023945032040484) (lf 876645) (lf 876645)) (lf 3359031)) (node (node (lf 10478164998020038606860) (lf 112161863598126) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 129752774836304) (lf 12685058221) (lf 12685058221)) (lf 68727060930605) (lf 3449251)) (node (node (lf 1384489) (lf 138552693194836) (lf 1384489) (lf 1384489)) (node (lf 59929625468997) (lf 8707745983091911983112) (lf 59929625468997) (lf 59929625468997)) (lf 7986913395) (lf 548928)))) (node (node (node (node (lf 1089541) (lf 1144046257687216240) (lf 1089541) (lf 1089541)) (node (lf 101716168335497) (lf 1130480481410842632) (lf 101716168335497) (lf 101716168335497)) (node (lf 1958031) (lf 8559955859918876213260) (lf 1958031) (lf 1958031)) (lf 139104664330421)) (node (node (lf 112711552868493) (lf 10469507100) (lf 112711552868493) (lf 112711552868493)) (node (lf 3020234769) (lf 1044920335231418382) (lf 3020234769) (lf 3020234769)) (node (lf 1728715) (lf 7969822183543728963604) (lf 1728715) (lf 1728715)) (lf 3211529)) (node (node (lf 954862087519248530) (lf 1080956277062549544) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1515577) (lf 137999850012710) (lf 1515577) (lf 1515577)) (node (lf 7315693637) (lf 1107986671322398776) (lf 7315693637) (lf 7315693637)) (lf 3211601)) (node (node (lf 15100780689) (lf 9298239976024551850036) (lf 15100780689) (lf 15100780689)) (node (lf 17114325167) (lf 1130534364192292972) (lf 17114325167) (lf 17114325167)) (lf 139104127393965) (lf 1143993478645571600))) (node (node (node (lf 11074117765) (lf 756683906530738192) (lf 11074117765) (lf 11074117765)) (node (lf 11745452171) (lf 137997836746760) (lf 11745452171) (lf 11745452171)) (node (lf 1744981) (lf 8560036924712169029644) (lf 1744981) (lf 1744981)) (lf 1024123)) (node (node (lf 9961448974183116652550) (lf 94568603549726) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12282388627) (lf 882786895388696596) (lf 12282388627) (lf 12282388627)) (node (lf 15101305037) (lf 828744800177422358) (lf 15101305037) (lf 15101305037)) (lf 3408153)) (node (node (lf 12215107735) (lf 94563771875372) (lf 12215107735) (lf 12215107735)) (node (lf 1007679) (lf 138001057972280) (lf 1007679) (lf 1007679)) (node (lf 7047274535) (lf 9076861061328427384936) (lf 7047274535) (lf 7047274535)) (lf 3375457)) (node (node (lf 88255274414891845003001860) (lf 1135023662652096576) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026937276964839556) (lf 5460875831733246869512) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16175194287) (lf 10603749406))) (node (node (node (lf 92918464454789) (lf 7822230214356251344912) (lf 92918464454789) (lf 92918464454789)) (node (lf 1062952877763674276) (lf 747682759690207244) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 134704738771093) (lf 9076842996352382992396) (lf 134704738771093) (lf 134704738771093)) (lf 9335178535360133824700)) (node (node (lf 5435957263) (lf 123155906297886) (lf 5435957263) (lf 5435957263)) (node (lf 101716973625493) (lf 828744803063103510) (lf 101716973625493) (lf 101716973625493)) (node (lf 17114603743) (lf 7231952429390097743908) (lf 17114603743) (lf 17114603743)) (lf 3227941)) (node (node (lf 237595) (lf 9298239971626505338924) (lf 237595) (lf 237595)) (node (lf 2056347) (lf 1062957274601717828) (lf 2056347) (lf 2056347)) (lf 7449976939) (lf 3309933)) (node (node (lf 30239724216359) (lf 116561923440716) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772262603) (lf 6789140484234552836104) (lf 15772262603) (lf 15772262603)) (lf 925805) (lf 11678277678))) (node (node (node (lf 24740957921293) (lf 139647641436176) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664260774) (lf 1071941932861472780) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510288983) (lf 9002893891570336563214) (lf 6510288983) (lf 6510288983)) (lf 8523620417)) (node (node (lf 14161207443) (lf 95668786282536) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 747687708499165220) (lf 101717107957927) (lf 101717107957927)) (node (lf 942187) (lf 8781478932684030279718) (lf 942187) (lf 942187)) (lf 3359035)) (node (node (lf 12684861581) (lf 8855446057362144362542) (lf 12684861581) (lf 12684861581)) (node (lf 16980091053) (lf 138005084799056) (lf 16980091053) (lf 16980091053)) (lf 110016824881924623630630956) (lf 3416479)) (node (node (lf 3825541159) (lf 1135039055815114838) (lf 3825541159) (lf 3825541159)) (node (lf 130305886871749) (lf 9076861008551869251592) (lf 130305886871749) (lf 130305886871749)) (lf 16577880275) (lf 1008918473160097859)))) (node (node (node (node (lf 4630585349) (lf 17046986878) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160357) (lf 698140414741495816) (lf 128105521160357) (lf 128105521160357)) (node (lf 62127843418129) (lf 675616915288408076) (lf 62127843418129) (lf 62127843418129)) (lf 1135041811574325428)) (node (node (lf 112711552966797) (lf 8265096193911231774748) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583670289) (lf 1071941932995690510) (lf 7583670289) (lf 7583670289)) (node (lf 1663131) (lf 8560172037099036901396) (lf 1663131) (lf 1663131)) (lf 3358987)) (node (node (lf 1237015) (lf 131952670539816) (lf 1237015) (lf 1237015)) (node (lf 3825655849) (lf 1130531060959739942) (lf 3825655849) (lf 3825655849)) (node (lf 6778560549) (lf 1044942872669454404) (lf 6778560549) (lf 6778560549)) (lf 3391829)) (node (node (lf 15033680016) (lf 116560447045686) (lf 15033680016) (lf 15033680016)) (node (lf 532537) (lf 1130538762238869612) (lf 532537) (lf 532537)) (lf 9298240007368015970476) (lf 85766403784732))) (node (node (node (lf 13221798021) (lf 8855193839290336739344) (lf 13221798021) (lf 13221798021)) (node (lf 3020251173) (lf 1062934733338279944) (lf 3020251173) (lf 3020251173)) (node (lf 64327403610133) (lf 7969822179145682452492) (lf 64327403610133) (lf 64327403610133)) (lf 2089211)) (node (node (lf 96217938927759) (lf 819741997895434270) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482805) (lf 137998642053140) (lf 1482805) (lf 1482805)) (node (lf 16980353237) (lf 9002839852772854530070) (lf 16980353237) (lf 16980353237)) (lf 3391773)) (node (node (lf 5972877333) (lf 1135001672419377196) (lf 5972877333) (lf 5972877333)) (node (lf 1548459) (lf 1130533261190987832) (lf 1548459) (lf 1548459)) (lf 1908841) (lf 3162467)) (node (node (lf 125905692598437) (lf 138546787303488) (lf 125905692598437) (lf 125905692598437)) (node (lf 1908953) (lf 7969633025762309292040) (lf 1908953) (lf 1908953)) (lf 1144046262788374702) (lf 783718705078321192))) (node (node (node (lf 92368641532036) (lf 1080943082922835984) (lf 92368641532036) (lf 92368641532036)) (node (lf 1062952877763625100) (lf 882790748511567884) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9003002018649834406084) (lf 666610815545278478) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 69826975227967)) (node (node (lf 5435957257) (lf 138549069316126) (lf 5435957257) (lf 5435957257)) (node (lf 134702859460773) (lf 85222218137622) (lf 134702859460773) (lf 134702859460773)) (node (lf 17114587295) (lf 882795692287361060) (lf 17114587295) (lf 17114587295)) (lf 3211559)) (node (node (lf 1286299) (lf 954858784151830574) (lf 1286299) (lf 1286299)) (node (lf 4362575901) (lf 1098986071620747332) (lf 4362575901) (lf 4362575901)) (lf 15906726059) (lf 3285391)) (node (node (lf 88859811084653856798556166) (lf 9298239989218691383372) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 6789149491433807593480) (lf 1679437) (lf 1679437)) (lf 7584161873) (lf 12215148598))) (node (node (node (lf 81000833945388945089052676) (lf 7822176177757792567324) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959233624260750) (lf 698139315632504846) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 761931) (lf 9076770939857856561166) (lf 761931) (lf 761931)) (lf 7584096321)) (node (node (lf 3557007381) (lf 9297978760649094119464) (lf 3557007381) (lf 3557007381)) (node (lf 101717107859607) (lf 90170356006948) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990885) (lf 9002893904764476096550) (lf 1990885) (lf 1990885)) (lf 3350935)) (node (node (lf 1302559) (lf 139649654702126) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 1130531064315183192) (lf 4362592311) (lf 4362592311)) (lf 132507057873069) (lf 3383707)) (node (node (lf 57728185999399) (lf 1144052852273938518) (lf 57728185999399) (lf 57728185999399)) (node (lf 130305886822541) (lf 6124958620587021942796) (lf 130305886822541) (lf 130305886822541)) (lf 2007157) (lf 14228414548))))))
set_option maxRecDepth 524288 in
private def p24023 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38f46f68cab077e33840a48c8b006a33943a08ce899cb146c72b44f189e213b417781e088ab115422b8ce519bd39ce18181369ce30c0c1974de1834a3782737c5570af139b616d81169c7b014c0288e3d1cbb03646144e3d9c7a39b2729c171033138f672e8ceb1c7a334c29e81a5019a37b465581871bea09840ef86df0ee61c141df8ce11ca6395a736c0d318c539ae1fe83f9094139760698c63077e338471d814319560c0c72cc187026d394e00f83a101b230a41d683af07be10f46458e29806a03340698e2918c519960b8803501450bce67182f30cca3964332820b19b236b46558ded877e37b2672c51b19d1199627884ed1ca6397467283bf19c2199471d4e698bea0d6272ec4ed09e23974729ccd3008e394a731c30706160d62672cce50a2e395a3a0c17105b6186a179cce31cc60bca27dc7730e8213ea733c1ad03d51a3634687089ccb1dc43b44e639c7a39660fc8cd29bdb050c67042f399c60bcc6f68ceb1ca233643328cd3034a011c29e8e539cb21a6c39a86e31ca53986673841718c519966758521160206b410c81eb0aaa0bec2f186649bc314f46f04e5f8ab616726f6c3bf19c2397466980471cb21a5c3b98705029a33646f68e569cbb06b47288cd90432396e18081ea9cab0e8400f83ae8ccb1994673865b12450bce6718ce5077e338471e8cd3008e394466c8e590d2e1dcc38282f31ca9394e0ef8e5304ce339a179c3bb19be0e8400f83af075a38c421e8ded086e0fc46748c8b19d630a416d82f3006a37e46554ded874237b272cc055003e395e1dd8cde9cab011c0d2869b0e6a1b8c0f081db0a76394c6734ded803e0ebc718843d1bda33a416d8c8a9ca7105c1328c629c7b0efc6708e511c7a3362728c3bf029a3382727c6bf0d95393611c83589bb337643824ded803e0ebc718843719d2148c6f64e4b834a14f417981e09c9305046554e47886e11541d78cde9c8b1ddc39c84e49c87175c720c39f055538fe13281de9c7b36b40a18caa9c77053466c4e3982e200d43344e3785b6046271ac5030b7d38ce13381de9c630e8428d843b075d38be20b8ce69c5b10f41d74e2b806a38a60b88de89c4f0bcc70a4e258772388e2a3851119bd38860c58dfc9c3f1cd434d4df3805a03846f940278346009a70ac1a51c2938760d2826503be02cc70dc6e11c331dac3554e17801604c270ac537009a0782709c4db0b66198a6b9c3971ae5384624584850726199a312c5350a1e17bc2a087430ee21da43124e0f835600dc0e6461f864a261230dc0ef0225168e30f84ff0c35167e2d184fd0b3d383629881d49c170c34704c303044d381e22884a09c0b019c0504e0387220e540f64e01871e0c3a6ffc507002937f607781329bf710cc25042478dfe1d320dac1a30046091c0da4df981de04626fbc55b0b4137d603380ca9be7019c0524df181de37be03380149bdb17c430e4deb896a12dc1db4de980ce028a6f3c16502be028a6f2c42f0bf91d963b987649bc706bc11980149bc30bc40f04ddf807a04526eec1ad0a11376e10b81e88dab015436a8dd98ee61a5a6ebc7470dd71dac3754dd58a8a077c6e9c73f0e851c6e39a871a8dcf1dc43734dd18ee21a523bcc7790e431dbc3904dcf8a1219042fb84a09b9b0e841d64dcb891a127c2014dc9834606d26e2c6411b89371e1d08511075937162f984a0804f0b042898027036d370e28885469b83185c329466981de0452055c4df073219a2053c0a7001202aa25ec4bd0766100a6dfc159070e04940c14dbd8c2618342844dbb8ab636ca6dcc46d1b6f1a443664655898619526dac3db0c86136c2dc8669068e15926d9c63d0ca619542f885270a11045e08b800b023936c60d580310a5e0b6410e81d28d0f001c34386848d731dbc35c4daf872e19aa6d6c1ad05fe08640f54dab8a2606d26d4c3931ab5116622b847c889f113c22c84a09b4f01b413580ca9b13067c25d8198800b00140008d889b4b0ae41ac4da3897a101a6d0c2b1062136760c38d9d0195367e01e845d0231367600781329b370dcc1bb81d49b330efc2f5489d909a227403d8886954303bc09a466b8c7e19aa3b3c1ab007e00523adc7710eb51a363468766953f2a8454f84a09b2f363c3a24d958e6a1c226c9c1870262364600780ca9b1f1dcc36a4d8d8be218ba6c5c2bf06591b6e07883588d1f1a3c36d407182ca01c26c4c5110a8e35541d74d87896e36161ea84029af7003c09c46c99af61b226c1c63f0cd1360607a81309aff03bc0984d7d87aa10626bdc77f0e6d35e60878109002935de118827a9aeb12f42304d738c7e136c2de86689ae306b40f64d6f8e0e1a963b586a48eab1dac3aa4d6d896e100a6b5c4b91ad30dcc6b3c63d0ca935963b987049ac7001400085170af20eb43aa876b0e0d1c963bf87249ac31afc39c46918d221ca26afc7090e6a1b626aec6ed0ede1b026adc63f0cc9356600280010a220eb46abc5471aab1c143b987449aa7156c2cd4d51846209da6a7c1af03620d626a6c23104b51afe3bb86be9a970dbc12a4d49885a11b26a3c2b11a8b08c41b783589a87055c259816c8e7f1dc436e46838d061cfc27d4d4181de00523bac7770ee91df63bf86c88d9f1cf436746c58efe1df2349c6930d8921366a0894700f221326a0c07700fa219269fc3d7080134f62b283530941) (q (ReplayFast.packedGroup 6 0x15663a7855889071cc424146898e5a120a342c72f09050db637e836c86731bec19c46818df20ce2076c6af01d9199e35880ec80cb1a7c03246638d420192003c689000d195e34080068cab1a2c0034653835a380a328c1ab1c19193e3208de4836b14640da45fd8c7e384a104c63d0ca9009e10480268acb06ac6cd40fb82c603ea193c6410bf908ee0d7823a85e718fc33142bd8c7e199a0f4c1ad03d1079e0d681e682fb057c0be41d5835607520e9c1ab03a5073e0d581ce83a306ac0e8425f8c8615920ebc63d0ca5073631e8650831f18f4327417583620af205dc1ab039902e60b0818e816b18f432b40b389b636ba055c63f015500161d680b30172076466c83c119c2052c64580ef035a00bc00a806105e60ef466f85111d0e04d46fe8ceb05d605fc0c3853518c6075c2a387430e921dc43af86a70dea02d417983ad016602e40ec8cd9078233840a58c8b1d0e33ac29a83bd19be144471080ef035a00bc00a83dd03ae151c3a287730e0a2bfc5808001000a38c421b8174816b0eb401780b3017602d4068828f18520c9c0b882bf0c35078672e87028173334c17981fb05e60eb41de8cdf078233846698537016639c46e18c8b0e8603bc3b886dd05e614dc0d280b3017204cc0f081870096318a0bac66919d205d471d41d9842e38ca0ebc20d05e502e61d683bd19be0f0467082f30a6e0bac1d680b3026a04dc00580ef02fe322c7168e710e0607bc0eb877100be1a9c06680c118c6076405c40b381663a4a12cc259067e097a27cc48908310ebe2db85e681670eb405983c119c102ce1d683af042e32ac059804918c604fc64580e508c902ce1d683af077a02ca1d7ccab19a60bcc02681fb0a6e06941d78c6304ca077c37286ff0e9a0eb417983bd1c450ebe1d682f30a6e0ef466f85111baa38ba0f5c5c30a8104b624183391d0a1cca059c2f319be14441d081ad075a3a4c10b81eb05d63a3c6708cab1d1233ac2338535027e322c017874100be30a4072802518c6018c05981211d161d143a187730ee21a143b4800709f2189a059ce8f19c232ac1d68e93042e04fc6458741185200bc02f80e518c6018c01280cd05e614441d081ad03d209840f582eb1d1233ac23380b30d521aac3b9876b0e0a1acc1d78e31025a10dc67480eb1c6d3a4e7478ce11956051466c4e918b6e17aa716c0291c5937560fd8dd49d1f0f041d64d47871e351a742c73d0df5376e10b81ad1bb609b41388e849d0f03bc7434e8d857e0462745c5410bba0bca744c2171cb539f61068e7c9d0f0c3409a4e8583d63a0e17b83589cff0f542034dd5834a099c2e58dd49cef374c2a24e718052370c6aa8e2c83ff07fc6f08dd30a8d39be0d6830d03d539860bb80a8823b0b4c0b9811c9cb706b472d471f8eee1c7a716c3a10a2238b26c6c3011b1938ee6e284a11c5303dc21a4e0788b6381a673c3a1075d2f660d281e08e53033c02a41ed835a0c340f6469b82e2044a1d6c2f317b20eb4107869b19ce1ca40a18cab1c66334c29b8e290dca1bfc3a68149191603bc6e1854719be143c67482db1b3d38ce0d68e829c530bcc29b81a5041e077c7248e6099cf1a6c1798bd9075a14fc114814319560bfc5508e768e13031c00a469b97b238ec1d64455834a38ca1d6cbd919c21c241d68c8b028e3364394801b05e6083c09d8cab1ce21a6c675845500a91ca60238e85035a334a34dcb0115fe033406980d918c630a40c38d9d00ce04dc099838f05fe002c07b840f082e105413b84a1046239ba22ac4550d39113623484830e521dbc39843ad99c2113466c8bd905e6083c1d68cab01de04d417582ff0606334c67581a50a6e011c0f086e508ab1bfc3a682f3041e39fa1d6c04508aa334c179820f1d121a6c02a80d318c6339c1d68e868d370bcc29b820f0d3a1a6c37f87350e9a1b8c6738e289d13007c743c3b919bd3a16023804519a632ac741c2ff03d5392629b8e3e889b39246fe80ef19c21c245ec82f3041e2c0457f81870316318c06987c110820654074847d006a114c226801500d61282724ce4917b1339e17983b9082e337c6738e818a2214cc722c5cb0a8938a671f8c629c4b036402a4dd19c8a1c7a384c2f30a7e08b41148bd9041e1c2465582ff1ae204dc13080c9077205fc6318cdf0086034c00f80b900aa3744353470985e614fc116822917b2011409d845519150eb600f82f30a220e8410787450e961dcc39a87050d360eb402a83df01b238a461444558772337c00f82f30a22083c7418ceb0a6a115423e84e70bba3a042a284170e96318c39a80d30d36015222ac2f30a6a0ee466f83a108aa1c2439a874b1c493a0e0d683010c6235cc0f64e8199ce33ac179853f160217ac331865b141139fe17985351c49091e123869c9b5f16f46d74e7d8baa151273dc5b30bd139e622684a09cef05246454e75882a1282730c2671cc139be0bc80a08ea71dcc3a9460b8a36110c3054e5d8ee21a9a3aec76b0eb9395e122851707e239ba728c6e705510aae0d282aa8ec3169c37286ff0ec1391e0c381328def1dfc37b83389c7f06940fc8e3e9c7b36240cf8ded89aa13aa672c5f10c55338e290855b0bc6167222ac4551c8d0bce1798bd90786338a232c02f00bd118e231848708c91d0601680e700bd0aae0ef82ab0dcf1b9c36e42f399c60bcc72e8e5119b2) (ReplayFast.packedGroup 6 0x4840f482b1071e351c0e8852f1a7610ec0f08d1b041a244448f84630bce0b7470d41e19a66366c677812105ee342416b81d91d39048617b8d09078634dc69885df077a348c7478d9b19de00c409080cd173e2e7405d823d03d209840f085e71c92320437f820d1a36376c1278d6f18b11bfe1548dd70a950bde1de83c31a6e3a3c37f8e8c83c30ef46918d331b3633bc747803103a614bc69d843b078634dc05d8d310bbe04840668b9f173a1c4410681fb1a3634240ec8e6703d239e466682f705f609841188c8100920d6412781e118b13a5e04b84049d1f04846cd8cef044234dc0bf82131a1207bc2a587430e7e1c647474e958a4a0742747c0e519013a2e6c787450a8938be3a5854a9b370ef4691802b0a3e048406680e501ce32046988c5904820fac0318d9a9be700ac28f8d41058237c6385868f036d350621e8ce68df309046a041219a66048400b8033006200bc0168d2319de329c62c843d04821be26a0c20704451be61e18223040e34da090c1211a661be46408d4103de017a6a0cdf11a120ef41e18d231a6e34c428885370bbe1514398874518b235940338df31c5a33bc65381ab1a8137c60d683bd0786348c69b8d310bbe152c3a28d651c5a1c146538df118b11be60908d33015a0ef41e18d231a6e34c42888e970bbe34240ec8d1b041a152c3a28d651b1e38b465380ef00be084c74541219d3e1be40908e971a110486666812118b200b46998ea100bd1be60908c59005a1be402f46ff877a0f0c6918d371a6207ec37f46f9824231646668d3303de1be46778e951a12085c10d8d37035a019c01683bd1d1e348c6f985331a72395c1398e2e9d2b1be467781ef077a0f0c6918d371d1e14dc6f946f9843a3a52111c51f1b92357c67341218242320403982230df20ef41e18d231a6e34c420285df07d6218c41c85e703f6392468446f981ba34c2111cd3303de33347508d09028a346c10e822319de34dc01182410a2614dc0d18d8f0e8a15140bfc5df1a6104866668d3300c60344090817f1d3a11940f786f91a123a8610b8e948df31be429b8e9f878634da74ece9d199920be292878b9cce07a40e98d4703a104860688063199a012409046578a62074a090c073077a0f0c6918d371a6210141d0802507d61c143c5882f0e06048432b4e9d827e329a74dc34704b53a6629881d09d2f0ef47464e95828a346a6f9c02b0a2615143a28d651b1e37346e483df047a37ca747cd310b92105c69c46ff8a6e3a3c37f8e9381c2017a747c02d0dff1bfc62c4e8d9a62348c0fd872f19013a2e6778e878056339c0db84371d191cbe29b872e9adf009403183eb0e0a35bc0404e858772348c69885c90e1d39f617f8d711c6e399a378c5370402077a205c6f105e91016202848908150eae01483aa9cf3030c0f44e3f835a38dc71f8d709caf09cc6b84e4984e607a271fc015025e032a71bc1e5019204da398c7310e0938be00a80cb056e0e441894e23886617e407d445388a639e2710c437057e045a70ec17f03391cce1f587330e09380e2f08424922f09342af806883c3018c01283eb03c113be2778e028d43150431386a10e911c462a589170e21386e13683589c3308e42844e138ca637526d7ce2d0a2236ba706c7450a81380e13485a69bcb11741db4dd589ba02e22b1c56300d301a411d4dc18e0a0fac6754daf9aaa15026d5c51700c600941228d9b810235bc6e6491788ee245a6c4c17f1aaf13840ce4d3d8a42178c2aa4c8b83f6322a676c3e91b8d33ae3b48424875710f41d5432b85d60afc1954ce9896e13aa670c3d50801337e1c9835899b312e40c74cd58a1a174c2a042f985f204d2669c2db08bd32ae6c484eb033d1cbe38c85df0e5d322e38c85df0ec71cfc3b14c638bb60012614c17100e12c0625b840083c302dc0f083aa8217042c07d4aff8a1e151a382c0250e091dfe28d8ce68eef13741c880b88ee709940ef431586760c52003c007016d1bf613286fc8ee310f4396476f835a00523b6c1ad1cce00543b5c2b701f51bee37d8cdb03f6333a003ce19000d1da634f87068ec71d0c2a5c54b09da15223afc2bb01f51d3e26f80b88e9b135c27543d987b201c239ec34d06291cd61f58dcc8e671c1c34f85df08491cc66aa870e8e5f374c387472d8e1e144401487451aca339a38cc04b04ca14dc0ef4711884e1c6c3a5470f8a221512386c5df0b9e33b2382c3eb1b8d1c06287854a8107020c00a46ff87d600942888d571b8d1bf605b8e1b03bd1bee10681f719a91be60258e1c8deb14dc6ea46ef8a1a39f20ffc53703fd1bb63218d3c8dcb010c72446dd8b8e395a368c0471c7d13c602684f08347068c6d546c78c7a37020b6c15702d906160ac81848c9718dc32541b9834606e20dbc1a3036d05be0ab816e82d3055c0b4416b82ae05aa1d4c3a107510eae1d083aa87630e841d8418382b2060a0c0c1590301078e0d281e283b706940ed41df834a077a0eec1a503b9198631c86608d771c0436846b38e021b1a331c73d0cc51ac639e87108d5f1cf435d469d8dfe1a7232ac7350ca91ab639a86ac8d571d8c38746a98ede1bb2342c7770d091a063bb86808ccf1ddc33346a78eee1c32344c77f0d1103b63bf80ec80cb1dfc03246a38efe1bba1b6c75f06d91a863af876c8d3f1dac38c468b8ee61a8a32bc7710cad))) (q (ReplayFast.packedGroup 6 0x11760908bf71d3e04760bf812117ee083c64080d300a2010c5cf8b9d023a03bc0f48e6704e209b417f830506b2346c22e8cef003a144c37c80550d2e35946c78e87058606dc6918d3b057e367a22ec03b05ba02ec1ba861a823b05fc0908bf71902034c0218ccd023a117470d8017003a007c67786571a45386e0908bf71902010c0698ccd023a117410780550d2e363c70d8cef0df23aec0d18c59047a39146918171022e044c00783b3015139160908bf71902010c10780d300aa1a5c6c78e1b19de068c11e8ebb18b21be46b2811d1a76143c6e68e8707be003c7594e1b82422fdc6408043041e034c02a86971aca05fc666811d08ba34ec287803b0176074c2988d2319ce10dc08b837503d205c46a6445d9a76143c0908bf7041e0afc72286971b1e386c0db845c9c37048470d8bf69c8b04845fb80551c37007422ece1b19dd0476666812117ee047416d8e44823b32040bf8e8d19de1be408e845c8df304845fb820f006a316475d86d91c3e018222ec12117ee007408c8113086e11740b88d230df23162746c03b0a5e0b840e9411d999a05fc0908bf700a22e7c5ce800b01e207a4733827104da0c4c1ac811d08ae3a120bfc12117ee3204021820f01a63a34691801f02fd1136264842d08993a360908bf71902034c0218e8c82ff015470f874b02fe152a746c12117ee083c69885df07723a32757ceaf1d6e3ad2746cd331c5e07bc0908bf700aa00740a68e8d19dd3aee28980229d7314c401f83b69d6f14fc2f64eb58aa634da759c171015138be70f8e2e9d6308f428581d09d5f01442db81e89d171bac1544e85828634ca722c1411a3535be0a08ccc9a730e4c15e44fd8a0613f430e47298a2614cc2e585499d16008a030c01900861ca2028c0611a6e34e472280511c3e1d2c69c80611a6e14cc6b785489c8b172469844ef842238ca028c4ef199a014462c8d3900c234dc2998d6f02422fdc7228047008634246408d310b921cc469183b91a66061c0908bf7029205346538d1b1ceb0bfc6bf4e4582422fdc0288c59003235bc71244ef82422fdc0288c59003235bc0228e251a72018469b85331ade387c3a58d310b9215220bdc3df1b9901460308d3702f633bc2898d390a6635bc02884ef1c3e1d2c722405182422fdc0228047008601446668d091902018469b8d6f1a72038c0c38df50bce172c71b883e89df3abc6b7812117ee39d402a417b9d5e35bc0908bf702f6320402184ef00aa38fe06a8d3089df05ec6408d3900c234dc2998d6f0d2a387c3ad874b0b9613bc2a2417b81c600dc033817b194e3abc69c80611a6e34c42e485331ade04845fb80df0bce20fc0a48d331d0a1d2c70f8055008a011c6668e3f1a113a361088d1a82f700dc0d58eaf1a72018469b85331ade04845fb8eb31902019c00a80ef199a011475880551c3e1d2c0bd8d310b921c3c2a28d230a1e3a3469d417b82422fdc01b81ab1d663204033801501de33340228eaf1ade3ac402a86990d3e03cc0308d371a722e7c5ce840f1a6205ec2e4842507be37a2758ceb11a613ace01b8eaf02422fdc0218d3900c234dc2998d6f0b9609a406980550d32387c375874b05521c3c2a2823d1a46143c32882e11a753ac609080df17ed3abe00b812117ee0074677801f1a46006c65383b91a66050c0a68ccd1a363a3e0b880ef05ae044a746c53108ba0b841db809703a901860908bf700c239d606f8d309baf147c6a0406182422fdc0308045008e33347478d0880c301846eb45ab84820aa2030c12117ee018400f8e7480c334e40308d310b9e35bc0908bf700aa1a5434c873f0dd61a7c22a8d09035a3a3462c8067006a16ac00a80ef19993a3674684249d4b08544174e8d87d639d61dd8d228b57047c69c8d6f08aa34240d680611a62173c03380350b5635c40f48015042a0adc10c817106260cec1a38257084a0f7c054440f881e39d222ac53b08a916ae01a8d3900c234c42e78d6f04c20aa411e85a982e2038c70240619ade34e40908bf71902010c13480d30b52346c7208e8d0e7e39742d58d09043202dc030806318b2399c0f482fb04f608c47528171006a02a41ef8d310b9e0154212869f0d313a9664085a91a3604845fb8d391d1a1cfc2d58d091b5a3a7a746c5a91a3639040908bf701a6010c6b7869500a939060908bf7002e007400d8cef194e173610f852505ae074a2d4c12117ee16a400f8d23078a3a322d5c53b0da10b0e1618ea48b5334e46b7826902422fdc06980431d5a1a6437585cd1c8113ce2d484f30b553ab6090805517ed3aae1ef8ea98a3e3732753c1471a353a9628e81b68e6b147c39a4ea387ae097a750c147194d375e74e8ca69adf35bc6eb8d3702422fdc0fc820b040a342468d8cef1b5a00ec74fc73319993a760908bf702920efc6994e8f82422fdc6d683bf1a363a360a68d329c3704845fb81410276346c16b8ca69baf04841078bf69adf04845fb8d6f040a33ba6cdc4e1034135be0908bf71b36346c6b781f91a11366e090820b17ed35be0f7812117ee083c69b85251b5a074c66682d70e6704ec653471181ba1cca37ec69f0849118e6e68d550a890bde02582f68047008c1208dc885df01341778bd885ef018c06886fc83c31c84241412187822e7c5ce8d331b3633bc0188e8f078634dc1de8d231a62177c17b8d091cce) (q (ReplayFast.packedGroup 6 0x1a946ca8ed9006600f45218acd01b202c62038b7307da127c0b18495091a126c0b08927116a02040588a9f0276391c5764ed994ee005c5ad8ed787e2373275bc10115991d863e3834106a6096c24f816302be12340b28767006200ec204876116b629dc5218acd07e209144418eb7038203fc4964eb791d207e4590c1e916491d860b281630ece1f1c018801706820d4c12d85570b8e2c8475b8a150ec23b560f48a568ec307e43b04eb79d6e09145188ec51d8f07a45884ec584ce07e44724b218b8e00ec018816502c61d9c00b81ef1642091475b8a31157203647628b110dcf099c29d804705521b9c0ef4ec582ca058c3b38211028e2cc275bc3f10a2e3a5636e87571b2a3732590c1ef0b8e155c0188a150ec2295c10a8a6f0a663ada3b0c2670a76011c3b081de8f8f3b4c74a834106a6096c0b1834902ca3b1c3e3876f04ed1f1e75e816302ca3afc76287c7172a099c3b78b208f8f3afc3e3816302ca0fb45b982670ede2c52762cebf02c6059453b82670ede295a75ecec51d7a29ca762c241048a2c1a760cec104d209945924ec1893e1254246849b150e099c54f4e959da60d241a0835304b63b0c20b82751d82058c0b28ec51d2a0052768cb1104ca2a32762ca57149e295413282431d7d3a56760824506820d4c12d8ec11d863a543de849f091a101c3e38ec51d993a56761849f091a3a542038ed09da7058c0b28ece9d2b07bc52b81f103f6295474a8a6e9da3058c0b282450f8e3b341f68767162a07c40024ecf835600523e3c16302ca1f1c00a4ecd9d9a0fb41f48a5e9d9b298c1f88b489d973b2c0f88205144d3b2e57b81f914453b26764820703f62bda764cb0503e22c72760c34106a6096c761816302ca29cc590801503562c1c12081f10f7a3b047628b569d8f127c24684069d8b0ef41dd82289d830d041a9825b03562c1c5398241093e12341d384091d821f1a761c16302ca1dba760c3eb16dd3afe0b181650f86005275ec24314a93ade0b281630ece297c018803b142a2944396844314f214bc0a38a5b0422073a0c0c12703011b1e25f83730d8d073e16c81ce9d6b01f40b7457d8afa162428445618c8615842504eb3835e06b413a4eaf89521aaa2c3c5870af61422756c60f0c2a1422753c4c90996270203bc36700ee05ba750c1e504f11de625686050c961de474e4e9f86f2075a74ec42d08ea11226a0c4c71a813a3e29781d484fb12041f0844684f309f41a382789d0f030c2db827a9d0b16d47204e5f872618ba722c4d71c830e5c6c14e3f87ba01c2710c23f058d386e29581ce9b3f14bc29580b49a830de46b34d3b8b6e030c20c4d378a4e397a699c3dd017a01c22bfc58b0afe1422698c4b906ee135c1c98d67057a160c6d94c5986ee3162684c08f1a11348e11880c30b7a0e5c13d4d1b83760b8a684c085002933be2488406999b125c2034ca786ee320625c81d698b312e43bf4bf78d661c8a5cfc255173b14ac0e9477f8b1e359a3b9c62313e91aae07f816c87e71aac1f946c3817e09ea355c6ab0d851cce29781ce8d6f1afc35b45cd84aa08d42cc40bb807602ea278c1e504e9008e28f8022825b10b409641fd89da077a0f9cd4103a901fe00e80d90daa3aea028c07f082e01420b3c5370a26177c2a2412189ae0af208ec4430efd01fe0908bf7023a3424399807f03e607f401d8cee80ff04845fb8c8100861734691801f173e015434a873f023a34243b9807f02422fdc64080430b9a348c00f8b9f00aa1a5c6c78d650e66047468484ed0a6e339c69b84371ade33bc0db82bf022e008c0b88c5880ff346c278812117ee320402185cd1a46007c5cf80550d2e1a2c399816702e23164031807f07d634c2278c12117ee320402185cd1a46007c5cf80550d2e363c6b2873309e200ec677851f19ce38840db44f182422fdc64080430b9a348c00f8b9f00aa1a5c6c78d650e6613c40a08ccd01de19a45ce843719de339c170851b1a7513c60908bf71902010c2e68d23003e2e7c02a86950e7e1a5c6b28733023a342408b861b086e33342788ce6973f32040908e3f17ed1736399803d03fa2e7c1dc8d3283fb1ccc08e8d0902422fdc0f981fd040233bc68d85cd1a6d2e7e0908bf7190238fc6538b9f18b21ccc01e812117ee320402180550286053400e8ccd1a363a3c6774d41813e045a653c11d1a1204845fb8c810d2a1cfc1dd86e51a6d2e7e08e8d0902422fdc64083bb1a6e14dc10080610d2a1cfc368482f80363502399cca71d3a34dc08e8d0902422fdc100801b1902010c28ec0d30e320b0e41786e2823b04845fb811d1a6e0b0c68d8dad199a1ccc08e8d370586346c6d6812117ee35bc67782050a3a2e7c6914d6f807617325cfcccd02422fdc1e28e848a3b047469b82c31a3639040908bf71902034c02186d50a3920be70f80548a3b3abc08e8d370586346c6cf8d3b0a3a39040908bf71902034c0218023036e316415f805502e21a5c08b8d65086e339a161c12117ee35bc0908bf7041620bc677801d023a34dc640804301a63ab434b8d8f058634ec0a681471a66329c1e284571a4638e428f802318b12e7628f8e86905f04845fb811d1a6e2e7c5ce8215105e00ec7504d9f8a4608642aa41758bea05d237cc4db05791176298803f0f1505fe2ee854a823b05fc0908bf7023a329c22e8e331d4d) (ReplayFast.packedGroup 6 0x2aa208dc75b0a2228545158025023607bc10381fb1446289c3b08e2d1c6228747468a468ec3396c52585351aca1d143b085408237046c29985350a6e290c5258a270602396c6b88e570422098450c8a2301a209042ee86fe82370094288816302be151c7388745143a35946c78ce71c62008c21b8a4714460b6c01d811a8eb714440b1815f041a1d6c2a38e710e8a35946c7814d142a2874012802319ce38c45118437148e00ec170811a8eb708343ad8745029a1f1e2a587618bbe28d23adc537041a058c0b28d651b1e38b40a68a15144e287401181ad144600ec00a47598ab637723abc16302be123424d811519a6044a3a8c5350a8d1bb60b181651bfd1ba621e89088b4f100c2ce440981ba0fac42340b181620d041a9825b0f8e169c5ab86e9147e00c475e848d093e10245398b6f07d6251a374c0b10f8e169c5ab8a73002e1ba4583803b0dda2e241078751082e2e542e585330e622dba3a8c0b10f8e169c5ab801714e61ba4583803b0dda2e241078a9b00c21a5c6b2870516dd1bb65648149077e2e02374c20500461b646ca873516dd169e019803d147e2b2409d8ae90a73058c0b081328103018c068808081630d041a9825b0f8e02c42d386e9048a127c24686ed080e28d41f680dd0a711bb6374849f091a00cc20486ed006609147668b4901ba016442346ed891a127c0198409048a0fc44a346e9893e123450a80330062102475e8ecd128d169e02780b102be058420b80e9033114e64238519882e03a2121c4171521073e6e681b99bb201520dac3f11b5502c63e3800d06820d4c12d849f092a0d24246849b0dda02c413b81b503de06e4102820f0416090c1a7849b14aa29bc52d85251cb6073a121c48d093e1f1c1a98349016209dc0da81b9040a090c204827b0682096c06c8ecd048a030c42341cf8a12073c1934243807e1d820dcc1b50f8e06e412183a71d8a081c1dd8a3a848706e450a824506820d4c12d8349016209ec24f848d081228c41f880c31db2211a0dcc353069202c413d80e50f8e00c475e848d093e00cc204834106a6096c1a480b104ee06d4121815f03723b1452f820704062d4c5988e891b5a0f2c5b18adb169e119c442894300f221220dcc353069202c43e380311d7a123424f8033081200bc0da827704c2005c1a0825b037229541f88a9f108d06e62e381ef04063b3428b855702be220c2bc87510eae1d643ad8d950d1e169c1d881b90a7204147338ab106022b3a121ca43124e00bc1038203159a2e345a08dad15da0f2c09f8b84836b0d4c05882610f8e005c1a0825b116a06d43748ec5048614646e486d70eaa3adc521803316b53ade76285190486155c2e385791db200cc76646e986820d4c12d8261036a127c24683a708121ba475b8ed9942a037451a4eb78062295454fc0dd0009249e521803116111ba628b801702be090c6e486d70db21d546ca86e914ee290c1f8802f11063adc1d846e98a2e0e9c2ab85c7124d06d600b8a9f0b8e06d450a80330062297c75e8a550a2e0aa46e486dd9b1e1ba20dac5c7048a0aa437487531b1e1b740da8ec59d8a00fc0198a229d8b28c40188afc953f127c2468a7714860914019840916b60fc44748057108d22d61a98349016209dc13087c7002e2a7c75e88b50a32372436b86eb1ac6175c1544a9f86a60d2405882770f8e0d0412d849f02c612340b2876708122a7c6b1c0df01b2298a54fc03b02ca058c3b38261002e2a7c7628d629dab2b6c5988ec785fe385a762c5c702ca058c3b380550d2e1a646b286eb0552091452f85171d9a37326b1c26114ee2d6c12283f111d208545c685d50dfd2a7e022816502c61d9c0b08a9f0266171c2ab8a5315b609141f88d62953f01145668aed028e13bc5a048b59d7a295458480d90b8e0aa437487530dba2bf43b0c03d15561b4e0b18161028e04ec57d8ad10d4b0bfc09840b18f8e0d041a9825b0ec23af405885c70d4a1b4c45a8a2301b22a7c76286e715ed3b163b086a5116a2a7c3698a2306820d4c12d87c701623af40f48d711d8a086457d814d077e2c0a762c017144603641168b0505fe2b4402280550a1a171c2ab86970ea615e41f680049643091c02a48b58d4a1d8445a8a9f83de07a476548b58da60d041a9825b0f8e1d8405885571d7a171c28c81b50dae1d542bc83ed1d9a0eec3948b6a8da71a941a0835304b61f1c3b080b11d7a005c52a8a150a3208146e486d30e7e22d454f8a57008e115254fc5c714aa146400b82051b92363c3a28a9f14de086452d83bf029a29a254fc5330a8922d61a0835304b63b1476a46a586820d4c12d87c70ec202c475e86a514aa22d40f781f11da922d628c80330b8e155c00b8a9f1b911a96246849f0f8e00cc204834106a6096c3b080b10b8e155c75e86a5116a14640da8a9f8dae1d54493cecd0af122d6019816502c22bf41f8892711d209a402b80cb15091a9601981ef0d4a2bf41f8892704ce07a457b46a583de00cc0f886a507e23b1a352c1f10a3207bc01785c70aae005c0af88830af21d6434781e9037203fc55640b19d7a127c2468a77161222d40588a43006610245ad83f111d207c459040b1916a29dc00b849f091a08140da86d70d4a02c4566803d08122d6c1f888e8816329dc06c8a77093e123405848b58a3229dc00b849f091a07bc0da86d70db2)))) (q (q (ReplayFast.packedGroup 6 0xbc39480dd04820fac582870d19d6371a394ca5514de29dc52882070bbe14cc396843d078229a2374c3c3004515265318241000901d63948a5e80af040c3bc403380661b4401980e5004500ce1a083530dd2095402b802301621d8403a8ec10a923b2435682410f3605fc36c8d9500661c14768403381ba00cc3e3878300ba14fa3cdca9704ca2c72356caf704ca2a122a4c54919c501d602b876101ba0d241a9827506821ba412a815f0f7a1f0c3cd824100fa01d457b8a850fa2012c6e580b70d5a1b8c1dd8af71d921c6458247bd80461ef43e3c16302ca00cc00a47bd80ae1d8406e835306821ba412a80230162127c0b1815f092a12340b28403002a1d6c7648ce308311d861a983410dd2095402b80230162127c0b18495091a059452b8a4f14aa07c420c8761002a00cc2018a5f19c61cbc53747618046015c1a4835304ea1ba452a8a5703e2293c06b82650f7e01743c2475b80b60164412883900fa20c239ac5b704ed1ca61208afc8dd3113401140578046058c0b280570356046e018801480af046c58a8a6300460d4c1a0834904aa001412081f101ca09d4548826511ca015c75f411b94c61b4454880d102351b461a9834902ca058406585a7882e09da29fc16302ca1ef400a444d80623b4a08dcb1514c6008c1a9816306820d240b28275152209943c280150062095400282411085010606180e88047010401183ab1476046c0b28163035a005401e8ac50772113208dc04107562dac51d8a6f02ca058c01181ad002a005c5a9811b160a00ec562853f02762b9229fc16502c606b400a801714de2dac08d8b0500762b14277853e82371b4408d45498776372a28cc2191a790eae1df81bd891a1254275815f02c206720aac1471671008e0aa8023146a285428c80b10a42127c0b1848d093605941d5855b0bc615240d58767002a100c518803b0b3a0fac50e83bf037a28e423086e88a9302c428c83ab0bc6156c290849f06a60d0424682550776169a1d5c1550046289c51a851906a60d2413b8a4304ce173c1dd8a35142a127c246840314620fac478855312d905560118a27146a285428c80b1093e0d4c0b18349091a126c0b281ef03ee3b2c51587671ade0efc2018a31143a118451c83eb087a34f413b8a4304ce25aa011c519004607e41058ecb161a35bc35240239ac614640588521093e0d4c0b18341091a05940118a57008e1524201815500aa1a5439f8455075629da2d5cb4915fa173c2d540239ac614640588521093e0d4c0b18341091a05942a4840300460eae2ad85e30b3a09540d58015037a34f2011c01902c6059401181ab002a00ec394804700aa1a5c34a8d650e7e11545b98b5b159a0fac1d583bf17091ca6011816502c606ac00a803b0d4b2ab40a483bf1631008e00c86a5162a2c4457b80230da3357c39a46a58032011c02a86970d2a363c39f84551612008c5ad454987761466020835302c60d040b28a6f14762dac58e80d903f215245c686a516a61d9c12a8b050452090428c88308d4b15245c6804703f2036400c83eb00aa1a5c34a8d650e7e3734276807f8da201fa2a4c04703f2036400c82c308a914fe0a38b3a889b05245be43e19d8e2b920aac019003e297a08dc205004501fe20b8a9680c3144c1038548808314fc08d820f008205546b18061141e29a453185df0eb62954289801d0d4a1a5c34c8e1f1aca1a7c3a585450a6614d453b83b9082e297c213842501d2339c25183e1089a21aa030c49f091a05940b180610ece100c058852b0356046c6b1853f041e005403f855b0b3a06f42ee8519107d01fe08d8d6300c201fc2ef816502c606ac00a803b0ece1ca4398cab9027614e456d407f82ca058c3b38b731692172c3944061823601fc08d820f00822c0c00285df00c22c2429987310ec1018600280411606046c6b1820f00c21a5c6b287050ec30ee457e453f82361d8429f87c70bd5212628185a08e53083c42487451aca1ca4382813b0a722b7a424ce811b822dca3e3c5c11ac6083c71780608e53058c0b281ab0ece005401d8abd0e0a2ae2030c01900c2015402285390f8d01fe107807f0e52010c022853915da1f1e20b8a808ec3358c107875b14aa00743528e1f0e961704107854a8d4b015402286a48eb7058c0b281ab002a00ec528813b0d4b14e4529424396421c3a08dca15023628c43888a3482ff081c75d411b942a058c0b2817e8083058c0b2804102362854518817f8ece288c1038ebb1b1e1d140b281630ece288c10387c68237083c08d8a5f02fe036400c820f0e8a1d2c6c78e1f1d76015457e814d0286011c5988adb09de2c4208dc20f02c6057c0b2876702362954289801d04861d146c781b7057e050c0a48a5314a200f430d42438a96177c531411b823603640b281630ece083c1218e1f0e96318c2a542438032058c0b08055029a050c0238afb15a21a9457b411b841e3aec39486d91b1e387c3a282430a95010608d820f0082387c3a5817e8083046c107875b008235943a2854b1d02090e2ef8a6316e601841214041841e007c28883a71c5a339c71884370082296c3828b348083220c06c80550082011c0af8b291cda2ab2020c14302c605940d687610422212402080149093057c0b088489107057c5288e6d14f11d860af816102861d84424ce75022e0b6c57847619c66) (q (ReplayFast.packedGroup 6 0x59400d8027002e007c00e88390759009e00d802302ce009c28e8ec300722d22013c02302ce0eac0d18ec3007200d401b8b5b0b96009a0d1c01b02ce0eac0b1816503461d9c0028b73162a144c12141a39622068c0238a8d01a60154760868e82cf059c00d85390a3b2c5402383ab082e1474548453982ce14441d3801b0756068c760853900861a3c369c0d300a91a3e34a8e1f0e7e1d2c37887bc8a732a1c5b98243808e1bd20d1c6d116e6033429985cb162a011c12141678036008c761803502ce2af429c8ec3006e14441d58b73034614cc2e587450e5a363c34e4539882e06ce0698a9082cf008c761803500362af41d580230a22006c0b386971aca363c6738ec3006e144434e41679d8600d401b85110a7201540b3841703473a045b9416780862a4200dc0230756006c0d18039006a00dc0b380df0bbe06cc20b80270a2214e4740870f16122b3429a8147174a2d0418086d30e161a3c6c581b68da73a0408e8d8d174114e63a2874b1aca363c70f8ce700aa011434e853915511a7643586d2804f058457e8ab90a262d6c29985450e8a363c013813b1da906ce2ef803901be00dc01a83ab01621a7457e8ab9151a144c02180550d2e387c6c7874b036e151416285350a662d7c5b181b316b51a762ef80df006e00d41d586d902c21c2c6b2869d0e8a01543878043008a14d45408aa5061a385a36cc5df07561b643a2854a8db3144467383ab1b1e1b643a58e1f00aa010c542886b14fd1b661d5854a8367156c2f885271bb9059e06f801b0756059c02a8047008a14e456941678046068c01b80350072003400d83ab1c3e1d2c0d981671c3e1d2c34b8d65075602c458887bd155a177c2ad811d0e1e2ca429a8527165a17c428441678756387c3a5816683672bf457b85110bbe14dc2a241a38036008c1d580b102c6059476181a307be0ffc06f81b30db2015434b8d651b8e3b3c57e46d982c60594023801503562bda0d9c0230036068c06f8ec3009e0eac0d982290dca015402186d900a91b9605883ff07be0eac34b8e1f1aca1d2c6e3816716211b660b18165008e005454380e30f01068e761801b00460eac0af81650152379c11e80cd0dca068c36c8e1f00aa011c02180e3150d1b966f380cd016205940af80a904a608f476183ab15ee177c023853700ea015458486951c3e1cfc3a586e50e1e20d200dc023009e0eac058815f02ca000400b801f003a006c76180df0bbe21ec1ff80a9047a094c57b80750fa2322c41ac417106921ee57e8ab90a561a3412981d505ae08aa1d6c0a904a60eb2435c103036d213611e80a890730ffc5a447d182be05945ad87d1161120d60af8165151a2a143e8c3ff04a602a23e3cdb3092a0d2415e47bd963a2c947408b10875702c40f783ab0f7a1f1c34680228f8f083c1028b048f7b0eac3ad81ef004628ec346820714451a3601b87bc8c171a3430547bd8a56094c0e8475b8eb61e6e01680228ef30d04246859f0b3a149c0eb476182c6059428280148eb707bc02f872981ce008a058c0b116dd1ba601781148d33048c34340b18d3202c453986e906a60d0412b80e70e191a6651f86e9160e007410287291536035402180550d321a7c0b280b114e61d6c01c815f06a60d0412b80a907be380a3adc6e9160e2d5c28f802b091a127c2008729153602c4539834102be05943ad80cd0ef228fc021876100aa1b5434b823d1aca363c0548ce7036e00d421b82bf159204745cc8d670b451de61a9834102be0594016825701511d863748205160d1d6e37480b114e60d4c1a082570e191b5628f802b0daa3722394c6e9016229cc1a9834104ae038c386c49f02be12340b280a7014200e420046e981621b5c53946dd835600dc00a46d7806e3b4a058c073016116ae26981848a931da46e6453f8a1a08042a2424384862d22226c4e31079102643788770cee21821f3cb7308aa2c521a7c84d10550b060af821b82c2066208dc17f0dba0aa203ac2671ca21152019c3e70d11008e01180b1006601d4160811b16d6086c69e411b804600cc0d6816302ca046c1608a63006601d42268e491522034401181ad0f8e127c246840306a60d040af82550a920014103875b0a7d0b060118033035a058c0b28409069e177c0588033093e123401181ad0f8e100c03a8d3d058203741a981630682059400a803104aa3704018815f0e1a1d6a1a7c0b10066127c2468023035a1f1c20180751a7a0b041a98163068205945a983eb002a00c412a8b050482251a160c075016211341608d3d14dd0b060198075089a392401181ad02c6059408d81ad0bbe293c06b816302ca005452a8207035a1f1c52f802b0a220b0472d8a7d0a6a1c3c3a28d8f036e0afc19842c1805e294452a8341069e296c17182c100b220d2226c023089a00ca03ac023006601d4226c1ad02c60594204c05b002901d6374849f091a008c01981ad0f8e100c1a981630682057c0b280750812298c5b98b6b0b9607a400a826100620954002820702fe21ec47486d700f23a2a204c023006606b40b181650236008c01986e900ea127c24681ad0f8e100c1a9834106920954226802f03d2098413d872901ba16ac06184088b572d4c57e8b5b0e1a16ac36e817e8e531ca452f470d96a6081c57e444d82c6059400a4075889a15240d687c700ea058c0b28015002e) (ReplayFast.packedGroup 6 0xd96287875080af0d9402b418189a206020dac0d103690be61b186aa81eb03d417c40ed82b603b22acc63b0ab1199e0ad86668cc70574331406582ba01922cdc3670b351a5626a8d7c8d1f135467442a986d60aa232dc02b1d510476014811c89e307ec38c42d189ba13c20d9c52b0365059e168816680ff14b403f4651807e3a622dfc4c71d3d16d601f86508b3712c475a4539821e05f228ec1e51c01146626b8d3883fb12c40fe44f1872a032405c449b8b6a02aa226ca6d14d2128221ecdb90305108e1a3833b04ad0fde20c848909d50f9e268812703050f861c784f087bf137c1cc82bc875b16cc05542c5869a0cf40dd8256858737bc13d42a9896605ba111c59704110866270819e83fb01e40b741eb872e16d46ad41b987321d3a0d9c03704a607520bdc3f707f612820bac0e31c55059e078817482ab011c378407f807a379203ac50d03d5009e09381291185007647b828f120d006e73b81de802f005c0b381550162058c0b2807f1d9e006c03a801d02aa02c41dd8349002e0d4c0b382751432289c132807f02f60eac1a4835304ea009c3ab822482f728c451c8163091a126c0b28a1d08c210f43e9801480ff127c24a807f0831059e03a801b003a28e451a8155004602c41dd8a31002e286406b83ab1d860f8401a8a23143a37cc0bd8a2a82ab01d400d801d146a28ec2ef80171432035c01183ab0162057c0b281551d86289c132872f0e3228c437083ff0dd602a411e82a882ab008c01c83cc802f04e43688139075a007400d8a4300ea28e401183ab02be28d42e78ec3002e00e401a803714622874511843d0a3e088c673823d0e0e029c34f83df09c6108a09cc0e300450076394879b02c605943b786d100461e6c05881fd1bce0ffc0b2815f014208f41ef83ab06a6058c1a4827502aa00743568785002900761d580b10f36008c0fe8de707be0ffc0b2815f014208f40aa801d02c604e41e18b53169200542ef879082ab059c0aa81398a3e06e203ac3c100360eac058815f00460efc1dc8a35147628c42ef851102723b0c00b8035006e287451181b3148e149c10c80750e8a3a042a28a430a6a156c6ee85f1149501d66b28d8f1b8e01d41ef823d014d0866058801b07560ee451883bf1476144409c8ec3002e008c01a8a1d006e288c0d98a470a4e06b451a85df02c634240488219148614cc740872d0e8a10dc6c781b7057e187428185eb0ef1086600d8023075604e476180b1077228c41df8a3b0a22005c01a8a1d006e288c0d98a470a4e28d42ef855b1bba17c452585350e1e1cb43a28d8f10d504e61dc8a31077e28ec2888a350bbe289c29b872f0e1e28643a1873f082e289c29b816302c2290c37a8267009a077450f82eb027107f60af816504a602820dcc02b043106ce08e82c51be1059e5a480d71519055600280d7150901d6015851f1b91009e0b181650f7e005200ec15f02ca02842c880a28037008c0138ec302aa009c761801b008e010c543401b8692009c761835304ea06cc0b28163002a06ac3768023003602c41dd83ab003a178c03a8a8d16222d2413285e10fa901d60d5801b0776009c76183ab003e015434b86951aca1cfc03a816707be3aa46e686ad03f9059e1d580271d86006c1dd81ab00ea007c02a86950e7e057c0b280a9047a1b5435681df03b614f4175862f161501d60af816515ee06e40b386d4803b06cc00e807516920f9c00f82c2803b057c0b28b0916b6007436a8055047a1a5c0548d651d5501d60af81650b9e01d411e80a907be06e422a86fd0dc106e657b8b11003a06e4754407580ea2bdc36a8b1087c3085434643ad82ca058413980ca8367037c0d942199b9a357c6e4416787be213203fc02306a60d2403f841704e9027624a83491b05009e011801b004e0efc04e415581c61b4204ec047006e00d401c801701620eac398809d15562af406f80550daa1a5c34a823d1aca1cfc754845507be338c566409d808e00dc00b83ab0162027434b86951aca1cfc22a815501be059c4178dcd16062e141ef86d5047a338a0b3c037075602c4276851f03be2c24130807e82ab00146eb8b66813b01540a480df16cd01fe0068521068212342ad85e30b7e1f1c2cc809d0b35009e013801b004600dc01a8039075602c424a8349091a126c1df846102aa037c5a48abd16ce01fc21e82190a32396c6c18b7316f2196c48a41558036009c1df816702f605240aa41a382060404413417b893612340118039006a11841d580b106a6057c1a482190a3207a413d8e791076040441241678036008c01380b1006a0efc1d58353092a0d242468abd1582053455882190a3207a413d84eb1cf2113203fcb49157a001459a8df316cd009e00d8023006a1a9200dc01b0046058c0b280270dba2c12013c02302f6006c58e83ab008e009c5a9801f00fe015434b8d8f1aca147c0b38ce7036e00d40818ac482f7006c01181611d8600d4562807f028e05ec59d804507c105ee00d8023004e2d4c7618037160a147c01a8ac5003e0eac02a86971aca363c34e8ce682cf009c5a9851f003e0eac0af816500fe015436a8697047a35940bd80a880ff037c5b54027875602c40af816500720ffc0548de7047a094c58280271d862c72013c01d019a011c02a86970d2a363c39f8dc908aa13b403f8b8c8037008c02780b102be))) (q (ReplayFast.packedGroup 6 0x37c06e8ba68e9f0ffc3a7478191ca2d3c06f8bbe846b142411a8780969f239463c4b49801e002c0524b4181e6045259dc1f1040a2f8259ac1ab16692ce626380b4927f0dac49f411186e20442085c4310215184615a861094a705845294a15942a082c1078b3c966b06bc12b48438a5616820d8c371021a06c442142e58a4614941724b3181ba2eca596c4a7094626da594c623137926c623c847713612c965d680dd17cd11ce4fe847313e128ae5158b2503f608345ef4b2594562f8c0fb8bea909313fc42449e5835627923e1c64f0f0a0a0c3c1464f85360a3c3e142b381220052085c2b302151846308864e904f209c68a4b21935e24f42cd8896963b06ec2d049e5835a08923a7c5290e9d24963648182908b18fc1588cde906320c442247799a9e1de41ac48e581a6035c5f8484591ca21144f288e691cb2494477829710a120c6472883093cb0a041428836908705f400a848701f520ce23b847913c920c64188843052a20ca472c29b051e0a844724469899211a258cc47713792c5601b822c90630a0c1448830908b0a2c140884494d30e645344b11897e36d46de818e8def055c08286f70d492c266b98b0914012c362df8d371a812c2e3288e1b1c1e1012584c979050e254a583c12714ae0f9a45ac8b512112c162908d52960714bc30c4afd8a56075245ac8b5148e1b94537c39902be18fc1bc8a6e95f70c0c1964af7976231340a48c128e331c642504aa58676075a399c7331c36063a534c1610c7e353c534409f86ea027a29cc4c106ea026429c489f81fe227a1adc2ad15490b261ad82c895e300ec12a4aed836608b2574c1031d392b962958a5095bf0ddc1ac4adb8a561662552c363154a1a9250ec3990c7e05846a78a1d1acd2b5e18d82f4943b160c50e44f9890a13e2569c433064d2a3654689a495a3190415d8358959f003c00580a2913f040c44f422386ee088a566c1ab035a089a552c10515492b2615b8312958b16340c74ac18aa617b2316c5f10c59292e261858d07aa292a28ec3e1069a147255ec5b71d41295652a86c08def1af436086f70d52388211fc23f06712ae612a8aad8a562ab2558c2b706b1074e29281d2955b00c40e94aab9c9e16aa352c363095e04140b64387870e1a9232bc03f0cad2aa635486cc954b3574164464b89660dac32582a8953f004400680a295372814546c62313e5293e2a9822c8d6f1adc5278a8d116a03340cf8a9f02be0dcc31e83951a9e16fc6a084c70d8e183c30a80c909ba16ec54d859d0aba106254fc5bf0c1e35040af83730c7a0e546a7858695370b4426e83d51c752a5e269838d030516ae1c685aa952329243238a40951b293c6b98a5a950f140c3174a85876635d2540c297120529fe11b8e3e94fb06bc0d6827694f3190c72645bb8b76142253bc12f00291d5e320875694e7399c13a46e58dca271252dca5b140529be6a784c71a8228742ad80aa94d3130c10485811439298e1ea85b30831297e2a985ea94b7281433889c48d032b5c3404a578d9a295635c81508317062c71d46d587aa10642d786d494a70ac43554a2389a211d45114a519ae2089a527c9790d6e293a358c6b107e9293e14782851271292e73f840100723812523ca43138928fe36086b9029d192e359864a8dab14242be852d0801118624c848b08c11ade36a88b5098e057c31e836f019a28fc2c186b7033e0e646a78a1c8d6f271435b8a4390f6281251fc6d51a8222d235bc6d5107222d221ec4d10879054e35b8152947312bc51c47558eaa1d1a51dc4af06be28e6080816c943b36cc1ef4885910a2712394c729143928d62c785e89287040474e41c786de071c4a14a3189b6360c15e85b90db128b61b786150b2a0732515c20b041e07e467a4a2786d6350a3c0c57f0f021422511c42d08791b5636a89c48ef7148c2f6464b8ef6192a50fc02d00bd28764b1828b120528663cd8dd4942b28b41068a3c941f017c4b5c0090195251e31784ff0aa90b361668358928700b412a46d58daa1b92493c3a7088d245608f81b8921303340cf48f79c2e017a478c4751a9123ae2d985ea8dab1b5450141118982044236ac6710da923a62698dbe8dab033436a48b5819a06820b4c0fd02d11b963728a02910b0c9448e488386e620d20b4c07302d121ee33a8a0090d7163c16246618c421694330484d8376096241dc59104b120e62c78d40906b163410441fd86be07f2417c4dd0b6e03246be41b183621de2413c3f11a151dbe321823506b1027e04f876e904b0e4c3e9c4db1b0506161c581848fa3058c1598d448dab1b5450247c787261efe26d85b31b051ef623a89e6821b041c08680148e5b110c396479b818a0052305c60b02390b9e17282e7007607423c0c3db04bd1de615980148eeb1dd4325476f898a05f2386c2a1053623aa24fce6704ed101e246849f0e1a101a3b3cd4f1c320d623abc2b506b11d4627f862e8e9f00e41db4731801e04d2394c2a1051e23ca38cc5f70a111c2e26d82f28dfb027c0d046f180da08ea376c1c704b11b9633d8a00822304440be46d98c52142236ac3ad033d1b46217845e8d5b08d475146ab87220d62352c12b0bcb13440c1453f8a7e179234ec5af0a111a5e0dd822c8c7708c412b453f8b6214220f9c03503e50fde26a83f688ff14dc29f427d88fe09f203ac53300e9) (q (ReplayFast.packedGroup 6 0x6ac38781dd055e0bd61318b8a855f006410a821100021c3c0d581dd0c86190429a821f04c714ac284421f82b601420eec5d903ba05765998b550a6a2d940a0815d15b90776276801f07d23734383869f01be1092000c019042a00040f78643093a190424581ab147a1c3c2848a330a1614ac29781bf0386290452485d50a961d143a98d65146e10041f483a903ba2a442ba41dd8c7a2784302856b1259076e2b4800309f50576320863f061a18ca00cc00103de0c440ed801914521c3c589812385562cac0ad8b2f06ca1d143a58d651c3e055421b812282b7190431f862a8247007c08e8aaf00760b5c08b811901de2b54022817100aa036452c401983b6000400c831103de14dc09187430e7e13c450d815d02b6293420b8355069618fc13b8a4504ce25fc311897482bb0774133815c82b7056c17583031c2a28820adc63f0c61048e00c80010622076c29b81ef0246150c28782ab1491048e2ef8a368033006439f87430dc6387c36f8d6503b60c440f7870f0556048a0aac5111ca9048e2b885370a8a048c2ef8b4a824714dc2a28047003e371c02a841f0dea034c5ba84171525006618886410c7a087c0f7804703b61154278812300322e8c20b8aa28247011c0f781db0e1e11542788b5d00cb105c5474019808e07bc18881db0e1e13cc3a58e1f00321d146b287530e9215c40aa826309e214dc5ec8385034a0c5c31a83a1003e371c72a811d088210e47188b8d02b6037c149828f050a019427d82af0bde1804301857705ea0f4c34381230cce102a17ac54707ea0ce4389836d01db1acc0b5406583de0c440ed870f09e61d2c70f801f171a037c3a28d651c62011c2b88e550872110408e8dc7074200643b2815504c61154278853717b2069418b84f707a214ec2a385690de6182415682f51c4e054435a806501da1a1a17ac1db02aa07bc18883170a6e011c5ec8385055a0bd4094863d13f5151e35786630d32054229dc3d10d621562279c57103de151a155c6410c7a087a123c545048e2e3210fc2d91605076e188821f000228f458f804703de2db406f870303b614ec13384550b9e0aac370869f0eba109c33b84f28e070c4410f8b1f16da190c1aa86410696122c0d5827515320994387850916aa14ac5c58ce107d225ba32ac147158d0bbe0d582ee82bb105c522415b82b6057450881a50ca9169e0a08ae08a4b26741abc9a90ce226aa188c1ab000208ac177c5250443190c3208508843b0c744e341df92aa25ec14189c683b7105c5c740018782000411081ef0e061cfc10e8b3d04262c7c320863f03be2a64132804b03b6378417586331725077e1108213043a00041de81ef0e061cfc59e8b1f0c860d5424e835709260d2c24581ab082e09dc5c7853b04ce07740ef82f11b9e2e4a0efcb8f16aa2dfc24584990a5614bc5c58b9108be10ec2e385e712e10006381873f043a084c0f788630e8a359400081df0a6e13c41e08311009a0bbc22a8a8b082e2d0a188cad915062b8c1888af50c8612741ab8493091606ac6e7870f0a5614bc56e8aeb15e61454570431185e20774133841715dd077e000821315aa087458783c1028a2c6a000c1ef0426087443187451aca000429b8310800307bc381873f0c8218fc00085a709e2077c5ec826105d618cc175821d154221cc5454aa183de1c0c39f8de110e62a9a2d3c213043a07bc43187451aca0c461a8834b042608742d383110c8619040d5870f0a122c4c2978b2b023a2a8455745a78c8612741ab8493091606ac1e08dcf0e1e2c6c295852f16262c5c5918515165500060f78213043a1c0c43187451aca1cfc321849d0c820d5c249848b0c7e06ac00085a70782373c387863300ba14bc1758aff16362c4c7188b2a95ff13c40ee82611b3a2a545478e31154521ce0728d928b4f084c0f787030e7e190c32081ab0b4e21cc278870f0a122a3c2958d59153a0fa454948738c8619040d5870f0a122c4c2958d5916460fa458b45a786a20d2c109821d06220d542d3805d1b251c0e3a18703043a084c0f7886310e51c3e321864103561c3a28ac51508760fa41d448738442190c24e83570926122c0d583bd16aa21cc5c98dcf0782142c295852f16fe2e2c5c8843b07520fa45b648738442084c10e83bd16aa2cf4321864106960d440d58621062214242978b91023a2b1c55083c115ce05145bf48638c8619040d587010e1f14c428447018e022c3c599853710c61c3a380c6430c8206ac284852b0a5e219c29b8b231656175438048678dde2bfc5cd48638bbe2cda2b9cb1b09e22a522b8c5110a1e2d822a4c3e90a2e1524214401b809607ec132801a8adf15bc439857310c515be2b8856f10cd151e29b8546803714dc00d4b958202295451c4019803207e47124b8d808e07e402a4b8987e2009474a4b858282330a5c0c4b508be2df624784ea96f335842724b73894613246e88e9c96df12ec0be4a27944e393c0c14b6b85f2393c1f34b67872e356a569c5811d4529fe2c98613016921ee33b887a8e5f07ec397493f86be24fa1b1c3631d5d031e0638a7e94fb0aec569435386a6005c2b3834104b50b0e53e82c296c7081c0f88d0495a3058c5684b5f8152003c08a4b5b86ce05ba5abc20d0416080c5ed493f86ce24fa5a9c52d076d06161c083e6815f02bc0c24b4f81a6034406b8bb091cb) (ReplayFast.packedGroup 6 0x1d42e9850d023a2c4c00d8047151e1bd420b8b5c823b000c032801905de01d42e983111aca1d1423f820f02461c0203acb55163e007c28b83e901be04746e6406585de0064001806516b22e2c00f851100ea2c8c100853701be177c123407580ca06ac320864302aa2e5c284852f173600645ac801f05de2e2c00180011c9201d454e80df0086015470f874b0259055603282ef17160064001800106aa0d2c2d285c902aa2c8c0f480750bce09ec06f80c3107d05560328b5905de2e2c288824300310196022864103560192096c365043d01d61778019008a19040d5820f171601960ee857f07a10066177801900ca01d40d38a4080eb069c03a8a7500021d0203ac12d02b60f040d38b83035619043218b970a1214bc5cd843b00ea1444001804507d61c146b287450bbe150429b81551645069e32186410356098a0adc6430c8206ac1318b58825b06ac0ad812d16b1056e29980030b9214442a087451aca1c1400081ab039e04b6295822080eb0004245849908c23a3422f4065855e0066000801900ea00c40328b5500be039454c80e7036a29c2032c12d16ba0f04001815b1626174c286801b00c9056e0d586410c8614242978b5116c2000c2e9850d000207a47338e4904c20bac54780d702b613bc72d8add16ca14d42f784670d41056e00185d300022ccc10686ff048a1d04530412d878206ac09682210a5e00040ad8ba31c922a8c0da874114f5056e0d5812d044214bc24c848b08be000c1f485d30ace01140ad85e7034e2e1a0adc001093a124c24584991c92055421d8a95036a1d042264155800207a42db89d4825b000c1f485d30ace011400086430c82122c24c81ab025a1424297815516560f0458d845f087617b44ea415583f614dc1f485d30a1a15141e087450e861d1c6b2873f0d3e105c2b98515084a035c551412d964e179c0fd890a80eb00642b38003008a000451e8a451466174c1f4807519aa1d1c34f812d14521cbc20b8a1a825b392450d80d7084901d651e85370a6a28a45268e5b142a17b448540198006006451983e9074228f4299850d0b8a16942b3804500020d541a5863d06a212640968b890bce25b450b890b13be09dc01b8a1509de396c16182ab01f6293452482d702aa18144c54019800617142d28567008a000401881a90a1a179c0ad83e917120f040e18e93003229b4297807514f5070e48585a506aa0d2c13d81e912da09a40f0415b8a1a17142d283550696056c749827b151e07a400d8b1282b7159c1aa834304b629841f68245128901d60ad8514803300c400081d1047a143400181c314c20fb403a87550031070e018800103a208f4299850d00060fa400c87530e8a33520d4c0030b8a159c5aa83e916aa1694022848b0932179c1e08b7f060614bc5c8845f034f10ec4ea415b9aca1d1403a40bb85ae02ea096c26104ce07a4514411d9bb22e32062ce311aaa370a001c6430c8218f40d5804505ea000c5b8852b0afe1662001c2ef16da175417a81ab0c82190c28481cb03920bbc5b68003166e08341d48b77047a2d2c000854b0e8a1d0c6b2811d157e031429b8535162e2dec0f48e6f04c22b8437f8141019a119451b40c596ee2d2c6b2811d157e056c59b8b6d16ee2d2c28883a10c7a2dec2f780c51cce2c5c0d281ff05e21a0c6ac856911fd03161a58351018a0c4a001c2ef16da0ea45bb82f5047a2d2c2888a13000218d40e18b171cce13bc175830115c22dec2f7853500062dd47248a930baa01242a087430e96399470f862708ce2da41e08a37003e083c36940038a6a17bc28883a10aae170c03a86250e8a1d0c32f865d0ea6359427d8e65003215dc0d380030352189c1f283ef0c9204b467341c387522ddc5a5804506da0bbc5b6851103861d146b281db14ca175400d81751525070e29b81c286db0bbc5b685370a222afc1b6811c8753190c32081ab0a5e142217ac2ef16da011417a8a6507a20ea45b843d18c8618f442143a9969614440ed8d650e8a056c5bd853503850bd61778b6d1696000434680371c1e2dc40e882bf0a5e2ddc17a82d7157e17441d442f585de2db4000803703a214bc5bb868d16e218f417a864712410ea6288811d0c16359427a8e0c86db35943a281c285eb083459b40e181c2287a0f0ca9903f62a220eec6430c7a2b6a0edc0251dad073e3a08a74838b10b40f08e9c838717442a041558a2217bc2a087451aca1d940aa8ce70752181c0ed8a40808b000424e848b08061a3420040198aae170c2bc40018356006411081c3038a14bc29581cf008a0004108821503de07742d38b3683bb2db45bb8b71018a175455f854b1aaa04720e7c70f169601160d580450a5e0882022c0010032084410a81ef0356077417a82210e1e142c0e281c306da01142e985450e8a35941888b3302822b72022cb5515ce037c00f83e9008a073a1c2c5d30a8a1d146b28311157604ec56e436d83de03141b68b3d16662d1455a85d30e590db606f85d906da1c6c3a586ef0ca90db621283e9028e2aea062c0ef002a0d5424e8dfd0c3603146144311803e33b217ac1ab05ea14c411042f585ea07740008019042207bc181852b038a070c59f8b591736219c3a28d6502aa04740a08437159637e457543038356088217ac019042a0abe321864103560bd20eec0010032084410a86430c82))))) (q (q (q (ReplayFast.packedGroup 6 0x63a2abc24f0492398a2a4c00b0269151e32b84048a770e3c6bb85b7071e3acc118840307c214be49089070cf6247a201c38f046218f41bb84031a12058c558440386ee18f41c7823106a636942014517992e04ec5f4424b8002092a0b5c4af02d50476014811c8a2b000475244f5896a13d2285c5e316090d2e01a834a8a0b130c53f4221835a088227dc5850d5913de0008af885a70004512417385a605cc08b44ed86ce1bda11ac69d046912762908ae489270ddc50e447f872628c2233c2b9064d08e605985bd04721b62050c37701410f4e04b883a85931e1414782910f2109de31e8ade84cf0e5c1ac425d84ce07c41028bde84370c6415682c88143163c59a401184ee142c1bb8011019a06bc0d5821b0b1e09746a080a084ef142c1bb8517019a00440cf421b843603341e9421b8a8e1fcc33987e88023004462c850a80231fb4008846704360e5c230421b8fda0a9c14787d481470b6c19640118fda004462c80a30676033413b40a380223164066863d0436353c0668199072a193a008c0cd001b0034008847f09ee1274051447f835e06ac27b837704a9118640f867510210aa628385fd1cbe1efa0f0c7a7008a206c0f083ad0a6507862998465096606bc0d588030f6a1f5c0c281e10d961f6c35f82a900e60a0c6a587ca888310b408242f585ea1af216ac329088109de27d87c2808b118440f40138aae004c0cb88090026011413b85010a0e1864249832d08ce0e4c29d87ec808b01143f642798aa623aa022c5570026065c28a87cb035a06ac2ab849304ee0b5400982db098e05f4073822901c606440d485050a0235042ce804504f1004e2ab82770926003400980110a5e1fb43e587a708fe0ca416d82d50c2e1f7c3ff8101053a0a0c40887d7106a13b405487f90f6a04c403e8125181511fe3f68317065a15243d387db01fe1fb40d787b5033a0e04401829d05062dac0da88110fae12c423887f907c2038c23f452f8fda1f2c40d867d0a5e202228bc1610a2d155e285879284ef09dc3f6850b0f961e4c2a4c4ed04f111762618ac484ef1fb428584930f961e4c22e852f103612e40d681af0356063c0eb833b06e60cb414e828310221f5c1f0827701ca178c114452f8a5e19c440f846504f11176404819d0b7e1172276c1ad035e0e5427645478cfe19dc40b453b8cee207a299c81b0a5f19ec40845178c7e0e646a7451588ba2022286c67f1021142e3f6829b0f95117e22f880889f706b40d7873489271fb44f2805d159a1e4c2a9849284f30a0c3eb41a7898e069a022c1ad035e09e413a85e30676011227bc4f709261e0c14e879089ef1e1c3f4829f0f8913d623d8dec89e707ec5ed44ed817e09d224ec59706ee2cd2249c29b054e1f2222ac62308a9028600680110142088c54f447f897233a42c68cee88cf057c31e83791a9d119626b8e8488c319c440d445f8fda117633e881a88ab0ab456b425f8af611546c184850922359c19f825e88ab0cec1a38d670912097a226c6d91b510d6e18c835a888307946d0443b969e23945de80d9180910e62b78847109615b4427413982c6059400a81391d6510962128bcd196e051c6424425884a2f140a08c94884b04f409d8be6883318dc256868488171b2c35f8a3a847308e456940af899a02ba1a1c2310685100e1188d77068709d46a6834304a9100652b818287df0dcc0eb41c389ae12e415e83d11b050416257810503850f960938a2284a316e4284424b849609441ac43d3916a1e321e8cdbb1acd0ec62ad85088753133449284e4870b136c1ed85b908310b7e01b824f05be3a3a1b6c62f108a18aa1b2c0390e9e0edc29680b4831b06341848d7e86ab00d42d4434b81de1a6a05bc0d7016d0b8e0f882051451046e068811a82d704040b542b3869a0cfc171411b840e090408d4087810e0aca041c08d0105015647d8321120d011e02a8046868714ac3ac43118dae008a181c00b02650c064f18677135d0bd63be818485e30e5436142ef8726360a161c36714710abe1578cdd04162f72157c203040a2fb2155c38d07cd09f637d8203040e07c467a427b96760012134c20503e2081c5f14267999e07e45eb4263885a040413e8688848f049c1064245812e361a121c00106aa0d0c12b421f828e321a100c4a9040108361af8b9482a728e4080815283ff11dc0ff8184840313946b0836283ff1b2427241e187162daa0eec0ff02a1076e000878a839f16346a041cb86ee163c0e641c986ee1dfa0e1c6a517ee11220dac185024e295a088c095022106a6262809502f9069e1bc817c82bb12e46f6415b89721d320aac2b106de346a096c6c10e42111a091c4d719d1047622183b0817714d46d7407585f63a0a032c55b0abe09ea02ac10301fe21fa023c8f9020221f2021c04301aa0152022cd671a8212e40ce401b807e0004761845c80031c3c000401988f613aa001c41d13b900060d582210a1601941778019000600045aa801f07d2373406f85d919d5000600080650032000c022863d0c7e006c1f4801f0ba6083c06f890f121a19bc2a4401b800601942e981ab00360884285800103d209841778019041e037c0238b3302ba15143a386eb1c85011e001801901be083c03285d30356006c110850b000207a41308e6709de0c045b285350dfe0e1411e80ba8037019417780190006) (q (ReplayFast.packedGroup 6 0x369201ec03d137a35cc241403d88d226f2003c03d000d128e01e8686890719c44fe446992ea0a3c43644458cf619c44fc44378cf627d21f9c5b71b321a3a1d2c951050a25d21d1c101144d0e864e0867313750e1e09289a2866f0db42b94235839628b430782348307188437c40578a9a17b201ec7ef007a015c19b86770f7e2082095c4bf035e063a01ec057066e170419d87ef0cfa19dc40e882103060e641c987fb0f6e1f84266803d09c604ac402403d80ae19dc410867d103a00f425483a1074615b41f987cc86cb0aa42f4425f954a1efa0aec3d50979026e2d6825e807b057401e880a8117022c04d8014807b00f423b8804807b00f440243378fde19fc40942398352067a01ec7a900ae08e401e4183906a204a01ec057007a049c0ae819f019a1ec433e83370f7100f601e80570f5205740c180cd033e08e63f7867d0cfe19dc11c8a6f104108e640a83ad1045060e0c187a904720cde25186770f6e06445378796847308e433e84a284731ee40c8879483070e94264846b0e561aec0ac858703060e1c19b8571094a129c3cf87e503060e2c54b88210fe21f743e787e306f2141411c405782ba202a01ec15d090611142e187a30f66015c01e880d02ba19c43f3403d886e16941bc84c706ca069c01e807f076e14a4291405782ba120c2e187b30f46111402b84690afa12ac25687f7101a16960ae81910f1e073c45a457d82ba0e841d285a50e3a111c08185ba88d30e845a683c1145d015e0ae84830b861ecc3d1844508d212ac02b85c102ba06442dc446982ba0e842be81910f1e1adc3ec8103156e05c45a380db08d115f6267863907420e942d285710e3a171202bc5c302ba1fdc40384830f661e8c22284cf0c7217242be815d07461adc3ec810300ae350440684ad0c0a071202bc15d0ace163402b880c8b93057421b83a108fa2d322e2c13b088d170e22286770fdd128e2e287b088d30e8453383b914b9111624184450f5a05743d184a30992120c3cc83a1074a0f7c31084690e4e1a4438f873b088e1394081879d0b921eac1b98a690f42106c2e145c982ba1e8c33c85c3875a1e92222c15d088a20742e1880f0cfa1fd22e1c5c302ba1ecc33e87b08b87170c33c867d075a1faa2e2c1910f11170e0ae83ad100e19ec3f345bb8fb2057435b857d83221e3a222c3a1074a15f426484a30b761eec2e184450bfe16fa2e1c71f0e7213942e187fd039e206433f87f48b8710740c887968b77128c26483a1074a16fc6a08a6f0bfe149c222871d0e4a11ac094847f0f5d15f60ae880f14de1eca241c15d074a0e8c0ac858709a2049c2be872b0d221aec0c183370906128c3f345b9916a1e3a2d2c3a5074618e4267868887af0f5c0d54571874a15c22c3c4d10afa36dc0c243f380fa0fcc2cd44d986920d040e14419872e070a0aec5870b4a106426c815d0f71136626c85870b4e169440e45a7897213aa2c3c7ef08e211ec2c3880107420e942578101025a28ea2c3c4190b0d169620c87b70fde169433d8813075a20822d2c6710fdd161e3db81930f5115c62b8872708d516165fb8a388833106425c85848833207427a8805100213440ac83a5074611d420c87270af916162c28dec82570e94095846b0e561aec1c3458588e20e841d285850e3e2014268857d0e561aec0c285870b4a169c41085b90f3e12bc08084468b7313442be872b0d760de40e185a986fa0f9a2d3c4d10afa1cac35d82aa8b4b11ec402847109a215f439586bb030a1f922c3c47b0b0a201423884d10afa1cac35d81850fca05641d283a308321fc22c2c58509a220122c2c72708e215f4402457f8726070a2bec3a5024e11aa2bcc17115e204622baca5b0aea15de33e8677141915d652d89cd0cde273a2b9c231067a0adc12b86dd1a9915c61d183a50d0915be2c081aa86370c6c18e8984816b12e405a456d8b6628d2038c23700e1100e10381b6801b00342014239801a08e2226c00d08990ec600683b084a3003412843d1801a0f420e1c00d0385020e0068082810f00340434235801a08d20d8c00d036115a60068718821b00340864555801a2c4229fc00d14ed14ce00685ba8a1b003436a4509801a1a72283c00d143111fe006847e8a0300343844461801a1e6a22fc00d0db10db6006857e8593003429f42a9801a161a112c00d0af9080e0068eac83ef00346bc41e1801a34220e8c00d1a6106be0068dbc835b00346d941ab801a142200ac00d0029028612581d0809b013472540139cd2075a006c7ed0142004c00681ef0a0206b40d781ab0aaa09f4198832f08c20dcc422875b1d95028600980a10f96003414a87ec808b07dc1018bd4802701141548532802312ec6f6400d8f82004c0f0863d002202841bb850d166a159c00b8d4f06da0e5c006819705921e1a006c7c1002607841bb80a106da06ac0d78255035a0034073822504510db623087ec844b14341df815a83c3117c02285330fda135c3e0801303c2057c1ba84bb166a13ac1e0856909ae06b40d7850703560894114832d0bc60db4179450d8fda1434404456b89ea0eda2b4c63f0726353a299c5330fd9011602287ec803312d400c41bf837e18ea2acc5eb0ab617b2182c22b0062089a024c309060a0d62003c04900c6001a281c5030b3905a6248848f097a05a4542452386f22ce2290c5230a42) (ReplayFast.packedGroup 6 0x23840c286cb0e3e05444f88ae90a2626620eec1b9006619dc25288ad13fa23841c0818516d61b2c4cc86bf0d8e08d42ec41b983ba0eb4019867d03ba06e414082e90cfa25646b9828312f90ba633e89fb11be10741c0867d0c2e17f4223862107ca27ba140c4a513f607fc46f41dd8aee00ca0dcc0330aee059e1d68d5681db0c840ee403381da059c019845514de17ea019c0ed08aa0ba40dc867308360a0444b841b094a0f8c264847709ca1cdc39c86bf0e3e197c2cd80330d8e24d2140c4a506463a9c5bc861e83730ba422a816701da129444a89bb1276132423b859b0d7a1afc392873909ca107442f80c10bf602ac1ef8d73070a06e431081ed12ca047c47889b30aaa338c2ce82810ea214ac704890485d311540b380ed08de106c44b84a50bf6124c25f89b1137a132427287370e721afc38f8033136909fe33482e883031c9447841058d7a04143604167919603b41d08d5708aa35042df85270ace0de4263815f0c7e129426684cb0b3a157c2ae855b0856106c4de8477024e13941d487370e720df41c5877d0e4a1a9c6ad835903021884056846d09020fd403981a702ce0c1c13f8966885718fc4dd8477024e136c3e982f309420df4310842b0879132e6ab8455094a11bc20d837902be2c644de812707520df41c58967046218d2237c0ed138d1156076860687c724dc14385a4874303b42fd434981fe2952191c477074105f605585ad07be163c0e58539025617c43bd861c81db03b41d6817c84c702ac2d6849b07be0e640b0863f0be217e40e5835904761bc436c417d81da35cc07689bd08ee13244658967024e17f41c5862107ce1b34348846e821b04340be41c58252049c45f41058e42055c13140ed81da193c08281c51d4e1ac458c8d410ace16fc263815f094a13840c88409083a01ec27287390d4e0fd41e784dd1b8a0aa20e2c9cf0c9e04142df85ff06f2131c2528667137a0aac365871f02a2144c36b41519a8215ec0d785be820b273c6ab80ed0c9e129431c84cb137a11dc590889709ba1af436086bf02ae1a8c35c87210e72139420e8861018204143638263136904164c280ff069226741c880b9023e05440a783170646013c483855301d22bb42f640ed937a193c0e484bf1066072c2ff858f1a8203b444c89b9085a041411a898681db13242528639112e26d40ab8101038a115474e83e301da1c8a12fc379098e097c6b385fd0be20aa236eca8716cd1b6e14f893c8db31cc40dc46d7930a1b5657489b48da704a4093882c8d9303040dc45398396026c101403382ae10b451c816b020200ca16ac88105aa2222223c4c101260dd429c43358b9a0462019c447066a00ca361cb29133914e629c817d021207dc6f18d328d331a644d746bb9ae617ea35ac5b102551ace01d82288d63256c33b893c8d5f0c7446146ad83ca1cf41f046a5898e19ba159c00105651a86049851a8d3b166c4aa45fb89c217ec43d867f1411199e47086771195187e33388988bb3166c4a08a3b1299171e0618abc80ab0154191c3230c3d0036061800c8b770034071851a8aaf14242f445139ace12ac0eb4003800616ea050c52b0141100e000855685bb17642e342cd85ba0b321c4c51308050d261c483488ba3181c372451b86ee174228acec30a290b561c782d4823b146c08e44638a22118a22ac47716e50d26094845482730d2409c41ff89a207fa34dc093034d1a6633f89dc8d0f01bc11d46858cfa2782341c60709c20eb42ba466f86e6080c0eb46678b362502331c67f12f5197e2cd82f9125519761b986150399195e08089828cab24f414289668c9f13842ba45718cfe19dc504431189c2181c2b881a0806f075401d8037034d0ace1188310838f00c401782b3038d19265b180048c6b18f46a084c70c69191e2c88ac08c6b004c2b943378a4e0ba2188c33706220d6219bc2b9066d189e1a680fb1bc5034663580d11879189663580d317cd16665f880d91899019603285988bab171c69485cb1a5d171e2e385d51a5517360b186da89e7173412c405380a609a42798bd48c3705c421246199b2225ac08c46178cfa21d2303c6070c1719fc33e8a068c07180c33f86770cfa282a304c9c70526259a303c9c70cf22732301c6030cde19cc4e44603939619e44e845fb939e19cc4e345d3854e0a3c15088f48a4726bc03c889689fb174c43441a3834620a407f885684cf18fc11882668843160c27e8522863717ec18d899c800710840014601854e0a3c4bd45fb86360c844c045f7863a26a22f7c985139a18144da45d390ea181442c42cd80020b3204cc089013117462c78d4c84ef0adc13b45c9846209522e2c8df0cf223622e1c8770cde21d22ddc865083621c2281c4ff0a05141641989f28957183c154444398a2311c2218c12874b26f401e84ab074a3164436829b12a112ae4fa89bd0a0a19d425545b98cea27f2282c50510d90e961d289f28adb0f6c0d7450d87aa371428643a58ada068401e886d137a19dc25584c703920e9227dc4fb0355026604c80148b4b35cc4b0458781ee04d22bec5f71c5115ce2ca8583035515c6537819e8adb21b445a856d07430e8433f867713f115b60cf81a114de00f2282c50512c20a9c4b94505851e0a4c4dd44e3894217ec21a44ad872e1efa01ec03d13f512ae6b989fc894f0c844c844698c82))) (q (ReplayFast.packedGroup 6 0xad400189d9056b0ad44de867d110627ea178c883058f232c33e88de858b1384162409f899a0b1c18e8125080203f404f828312ad0b1e23c89ea858b04440ce42b593ea0a0633f89bc84ff025c426427584ea2572088c111033d09d613a866312cd09d618388830437259c33e897c8407086c101898484a3088c0194233844e0c1457e421b843609440c884e106020eb411985d080f701ec51c425184360eb4188423f885a249a11ac62310b5086e11a864e840708fc101867d0436000c4c6420384a208fc101867f132a04ae1ef84c308ba04ac2c685f10c3a14842f6420384a208fc101867f0cfa265c26f80c114c5094611f8677133108fe128823e84c70a44144891e84a309441b98a690435096e33d88a884a30eb4305423f8aee08d62fd8373106a086a119c37314d1086e1808a6f0065080e3418d9b14de07762fd81cd839e00ca0e5c0970b22151c1e9417d893615d20a8c629044a05420abc3930f7e17420a8c4051b460ed41eb40bf867a0c52055c059002901f60778dde806301f41bb863d0062055c0b080ab04620bc405f83950eae0d0c3e881e0815702ac03e815700620ddc31e88850d8e05442c7817d039607240e6832f03ba26920e6c21b14a608cc0e682028437023c37642038466121c29f8626839b0e447468259011e14fc0e64151815605420eec631153611f40ee8d18839b0ac416d81e9061d02ae03e80310376055c0b08377145a02ac2c781cb10d6108c10140ab806201f40ab8a470d8e28b40dd819106ee07341cc84930156107423f864d04a2152415a827e839b28b40dd83771ace07341628423091a080e307876f0355055e03e8031033a35042df8583040505460a883e312ee0a2448d415192c6270c1468902813b123424a83f5013900c603e803102a21a840ce851b0b7608c41bb82f1017e0e542d8827514e60d2419b8ddc82a300c45238d2300f900c64e28993006201f40a88839039607242ff84bf058e229a0a8c031065a0c8403e815102ae290c46b8493097e045c44f847d192e07763de850482af38740a8c07d02a235042df8583035d05466a0807d0842131c1bb8595148616fc30e81ad0b7e131c0af84db1b8a1034179403182a2055c03e858f06ee235c1c880c1083a04bc0f0825904b603a40188de282af054470e883900f905464e28a01052225e2082c0970b2e130c73f407d874205441b9883512a6086c0a886c703ba01f44f38191114e106c35e8725134a2a344f984cf050101f60ee821b02a20dcc31e819114a6276c453859b00fa1b0439086bd02a21b1c4f381010962055c31c8373074227cc23e84cf085a11d474e81050d1217fc1e781cd09ba34ec48b8c4c83bb054410d83a103ba28141b9826283bb05441d081dd1409086e4e2819d050605441d085bf0c1e08d44bc412b8b1a026c09541eb9c9e2a5a0a8c953132627140f5815106b60e84196821b134a0dfc21e88a7088e18e411f89db0b1a10aa223c43d0936281221ec28312f1086e1908117113e2acc4d2837f055a229c27689e683d706740a8c95302a210f44e2415193260e841ad8191088e05440f585bf0bfe28144e288d713ce269408188e91552086a0f5c37903d5111e1d0803706b60cb42a98a5086b727144a9835b087b0a5448e4365871a1df436285ab152e02b408f8ea10cc20d92215c6b50bd10d6e1ad85c7074110760608dd486b70d6c4e2441b8586166c4e943d186e60f446b387591b410d760eb8d670a4e11fa11fc15706ba03fc11f440988ea2e521fac3d105790d961c786ac806f0de42638d9f006d0d6e4bc828312a50b1e4d2835b13cd07ae04d81eb1d0a12140d642358b6e0d920eec09b046a0774708423f896201f45ad86c10d521a4c18c82ad047e0b1a1f1c2a3052223ca1d4c2331a650e865848a4683870dcc0e143858b1617b21b1c45f0a31041e307810702be18f4101843507b612821a6c63d0ada113a1a4c23104e22b440f0433786ee16540df427784620e3c13b432389e60d3419b426782be0dd41334307860200cc12f82f980060be2180c0030d32355c1d6803285f31a144d7426387be098c31742e986920be211ac09b0cdd07fe5a4813283bb18a422f82a90cb906e60dc888d0206226a0dcc0ff020226220c0ce4f058501ee0c086bc80670c04001c4e1006601ec2b881b9000629bc2e84003837200cc03d85710cfe27d423b867f094a13842e888d91a8216fc0ff852700061aec23f897b134e0c740da828301fa1a6c4aa41b9806601ec2b8867f094a355c0dc823503b90a0609488f0846b11dc26483df0c4219fc27085d111521b1c4f4842d14761af435f87250e7211b4272811f0d92000a0eec477099222a44ca836304021b0400186b90182245407641b9806601ec0b3c67f13e901ee0dc807b04be059c03dc1b9046a35042b384c703920774019867709c227f4358847700f60ba420e828085d3132433b84a509ca1cdc39c87250d4e0a0c1fa897f09020b4408f846a80f701ec140c191081108d60ee81b9006619dc25284e1115a27f42648477050208d4358807d0b361b0435c82e913321b1c4f8847d020204145618a6b006a2d7a174c0ed0506047c168897e846b07240e58235097e17fc4cc844113e10a0627282010e72266435f86c7147627c20eec1b903ba16fc2ff8379098e00cc33b84a513fa) (q (ReplayFast.packedGroup 6 0x6421b7c00304010d6e1da839507520a241ad43238b2615ba12ac36f04b20c8c12a41558652055222cc5c107c511561598197112d113e33a8922889b19d447144478cf6278221ec325138d10ae65b8be702863442214c2ef03cd109e31f822e884719d4456441b8836241a210c675115d0c7e192831f133910766878d1507d6310a20dc325063a23f2205c897006226f21c5c95f071623121fac1af11b50fc646c867b11bd0fbe20581848743033443883e310e2065c4544319932a040c45042ad86320ab4276436189720fba1a7c34f06c20a441d043e78a7e2b2400a43e3800617421a7c287053a0d3a1efc4750642040c0da43d98bfe1dd21ebc4b719c105260a48c891976051c5e841498292326c09d8bec8293050409e8bc882230524088814d02962f020a4cbcb1972052464143d3824e04a44604201840206421e8c55304550f3e6968c5707d6348216ec2dd0baa173c2ef8d348747105c2f5403189a2049c1d14003800600c21dac0030e510ea600188528743000c49443998006280a1cac00310b90dfe001842886d3000c2134361800624e21aec00312a50d6e001883c869f000c4b14349800628021a1c5d11c8a08ba1a0c8ab067b19c445643399ae608ba12dc25b115502be2b38017015d0cde1a38312862b233433688c8862326fc33689ba861f190432181aa860f049c2044301996207e45e542f9851a0a2442f42ed872e0482163c33b1d35086e10d86db138d0b16001870c8567000c4e24281800624e4540885c84bf189406b80df1775095e1ba8de301320952128c003123908d600189788393000c0e4422f845e08d433d8671141108d64e3866d139d08be5038a0d0cea273210dc2a70536255210cc4d5094107260e488b48403000c35b41df8ce227c20e6c503086906be33d867111b9066e11a88768323000c4374167800622d20a8c5f3086902be118838f08d20acc1b6825680ef16f41cb849e806703cc08c400382a217ec0578151039a0544019807700061384417819a80ef01dc0a88251015f0544327407782a201dc4bf867712cd01de0a884e10aea07340a886b102ce064425480770d7a1df4057803309c215d4001883508ba130c0d783410cee232c26e81cb949614320d7c4e10aea20d41a084c308ba000c525850d09ba23820c8c8970cee22b20c7c2751149059e0a8803302ce000c27081cf0341059e0a880030b8505460b384e10ba2054453780030341059e1d681518006086204fc54f061d027620884a08007000c04f809d0cee27f204fc003013e059c001809f050226ea04fc09f058a0c1a04fc09d0cfa000c4fd409d937a000e270809d05da35cc0a880030cfe225c04f84c908ee26142f082008007063c04e80030446077a0c7c09d0c0d04ae65481fb195d027604e81af032204ac0c784bf03921ac433b821b0c1a0aa40e5421b83ae0cec19f8e87050625fa0d7c18f02a204ac33b88ad133206444f884730435063e0c88151045e0c0425f858d031e0ecc69f81ae845f26140a88897032226d423b821b888217fc22e830083bb056432b41cb8c1a184c2ab41a98d86273a0c8c12b0c9d056607f8103112504ae09581511b1104ae0a8815909c20c04095819c82b30eb4163415182b2138417681dd013e05640a885bf06f2131c2708a6f06ba0c44001813706360cb423b81270352116465c415982a2073c019825f02a3181c270857503ba0c1c04a81910436027c0e581510cfa0a0c4ac4151858e0e2c1f386cb0e3e049c4c2893d045e0d8417c84bd092205641c98151057905664c282c702b204dc4ce831b065a0ab434042f9930a17bc59686d483bb35cc27081dd0ae909d613a88ac8397191c0e54085810a00520bec17d0ba10b961ba82e485e312bc4a1412b910604aa176c5fb148d0b861c082e084ef058c13b409f857e027a042c08507510b9e2bc811685cb057c31a40138c82004a162c5b305890b861c6838b12d10b6e6948d1f07e2313a162c58d0bd10ad644e834e8563385c6bd80a884eb188c4484209898e35042bd866e813b027415f809f04120c1c001420989c2088c2ba84ad0ba1027604e8307013a220c15f809f09c212b42ba409d84120be410482bf013e0dcc019827505620e5c04e8a790d4a0c0213ac20900660afc04f83010d4a2c3436e420989c217441b9820909861604337423f826e042a11cc487199908de14d88ec843f0b94173418b8aa206aa0b0c1610315080e11b83d882af13fc3194111843e2f3a04fc09f056a09d4101823f09c206740888307110611dc270823901fa06d433e84e10aea055c2fb423f847e0b14183423f82220e2c1838883136a0f94310823e84730dc411c423f89c217f42ba411185e20c1a04fc607013e088c001409f856a09d410182db1aae180c2e2838b06e2138417c811102ae08fc33f867d013e269a11fc2f909c2067c093847707160f9c365871f0d9e13140ac84c90352025407e8401047e27244d389b3127618dc1b483e5045e0bb419c423f965a19e44db823f1b090b6e2fd820309c206741b982b504ea080c0af84c7062216fc6a086150c1e0b841c98845122e157c0d3844d05b60f42170c6c70b7e08641b9813707160b84001c0030d310b860d4809501fa0b84270847d106613240938401184232b41cf824112790c4646c867f11950c3e2c485ec856b) (ReplayFast.packedGroup 6 0xef4074817d076e07941dc82b1021601b426a819c818704f4061819082633b0c1de83ff01d2080c0c8801509aa05ec21983b10d2902f609e80bd018611da089c03f0a62000408940c389aa14c401f8deb077213aa05ec531007e04f403383b9077a02f40748179032102f605e80010a6200fc28a8ec300360844061827104da0ee41de811102270b340ea824f0b9a026408940bd800214c401f85151d86006c0f280c3082604c405e85871cd502f6000803f1d8604f403383bd01d208e405e41318a6200fc28a8ec3003604f403381e5018609c413683bd02620ebc4384131800205f40748d8102620d64007824f1cc1030e1dc85e705ba05e41a440c185ba0512036c015010e04c403583b71c0e0442033c0670a6200fc0008ec3027a09cc036826b02863ae475181ab0a02030c21980bd84320642036c06704de050c75c8001007e3b0c29883bd0e9e0fec064840f0082140421980f902961d9c2da83710331019e0a180670e9e0004298803f0a2a3b0c75c806d031a0ee420a840f029a02f40608015029616d40d881f389d606720a6c03f0a2a04f40a18eb9031a10541dc84eb0321019e0008531007e145476181431d7206340a6840f1cfe019c07180151b22052c0c98e04831b12dc1fd814d882e0532036c1431d72000401f8ec30a2a01b407b8417092608641fd814d8bce0b741a4406d807e3b0c6b8814d03da04f40008531002a019c03680490aca105c699841510ea19ac22e4143800200fc761814306aa0ee400d8211077a0444000803f1d86050c2498e468287006c10883bd0772116c25a84c1031a04460888142831b061c0ce41799bd637b20a6c26f061235c20a5c433082e13ea0a2c5e70d2a0d2209ec0cd003608441de8179027a0514243825e828b04f40bc80730772006c10883bd0856037c0f9413d82f200fc1dc801b04220ef428a8145027a008c0668781029605340c68bc4828b05e4066803f0772006c10883bd0a2a04f43c0814b028a0534225818d01ae2ee20c6c1711c720d2c1d98697014d04f60bc80cd027905e6000803f1d860ee400d8211077a10ec0c681f702f2116c1aac451081d06360c681f788362c920bcc3bd077205e40c6c18d01be036457b418d831a052c240418d978a03745d44179807e3b0c1de83b9019a03f40bc802301be03745d98145091905e60c3818d1bf2369c166413d800200fc76183b90036084429883bd0862019c00a83b71bd205e40fb8354822304f40884431807e019c00a80011d860ee400d8211077a0ff42428355827a124c08841f3819a000401f8ec30772006c1088531077a097c5d68067002a10c41d983fd0926050c0f98354892703dc2074431876e37a42188179081d123606683bd003612345d48bab030e37f2246c4851782121e0c38e371be9121603385310cca0d541d981f3837607ca240cb310b31112e5e280d7176d10f6430832110b10ed630c843a86ef0a84152828b12c9050e0888517027e050c5e1434d8c1a1b42011c34d029a2e12001c19500050036006805906ee0ed40eb800309aa13ac006808f0046002c31e80e902a3103c225815086a7232c33a88e0854716e44de4085863205641518046801b000c26a83b509d6003404283c101d10216042800d06a60ed41bb863d081e10cc2b98d66884b000c26a83b509d50fb633a89f085c3232409389ba828310f448f413d827a05140a08bc6849b265419089c6820b0b8458340b587da209a006c3b506ee359c2428253020a093405a800301ce038c0f084f5001907462f085dd1a250036001819506ee0ed40eb84d509d6159c00b85830ae619bc00985f30bea03ec2b380170006065c62c83770c7a04dc1df81d1001a012417e8e35045228ac02a80470902316c64c8c930e5e3252174c5e1084904160f08485049a094c073800309aa0ed42758471032a0ddc0eb810518b227742b380170b0618f41d084b1077e15cc33785f30bea265407d811f026e0ba4024822900a912162c18003032e0ed427a866f022d02d60018105016a16542b5448199ea172c67b434d97e205145e640b5800613541bb8105016a2d4c306852d03561d841a64201876a12e410042ff9a820bfa23fc0ff020224ba23ec47513690ea62d180470752327223ccc4501ba345a236c87508bb21dc33888608837037c06c8c3c863f0c7c20d40d181a210e606b80dd180105ce0b9876c82fb0654001817c880f107461d83e9187904361b8810c85ff35a408b415786be055a0e5cc590b1a101c22e84b909aa072a12cc475020228fc51c415782520c742044135890e2df2032cd4119b211b2028c2ff1ae235cc17f847900a2065409b405188f213542d382c103b236b41e6847908fa13bc17f803d00ca37b434784bb026a152473e8acf1bd610ec12c81570872066c028406583b236b41e6847d05fe35c42948221026a04dc73e80f70ca60864032447d85fe35c46d68e9088f30bfc6b88dad1d22059e1a4816708ef11640c84077846201da239c1df13dd11be4ca8a070c0a27a21aec5370ee10a6e14d835c88db000c0d042c580de0d62140c2c50501117e5048773134d0ea61d48920884f13fc31542d3861e1d9a0fcc4f703f20b4a1dac4b900050ea6488860511f5086625b83d50431077631e842682b307740ac888a8633265407f831883a7074c2f643958006)))) (q (q (ReplayFast.packedGroup 6 0x13a400141978976000a0cac4b90005059e25b80028273000c177855b06c5043e54382f28213139c00140fb81ce0f32048c003012212dc04381391bf503765068623135102be0ca80028113065c0014057993602d40dc40338942114c01940118006057c1188375002203ec06e8b6f01120264733838f08d20adc13b82d304ce08bc057805681e337b400140dd81ba026407d83750462059c08782e681bb03ec008837502be002c07881090462399c1c7846901ba0b4c0ee858b048503ee001819703ae119400881e506ea064c11f80fb0b9208541088213026e0e9418d81ad041503ee001801103ae08fc0c981e5032e04dc1ba8099037e03ec19681e281f7079409b82130c760db421982bb1ca603ea0dfc00318b2092c1b6863b042a06fc164424b88660aec19380fb08ae168a11fc00308ca079431841e39ca604420ebc003032635cc00881e506ea12ec0f1862d03ae08ba0f1c003032e0cb418d8137047e0e92008c0030022000c127824b03c6065c0c98003065a0c6c23d83a5026e094401380d981b22f2a128c5a3026e13f43698cbe849f0f04127424b83c6092a127c0110005092e0018197065a0c6c1ba841918b2064c1d281370c6208fe1058631026e08fc66081c5054e0f4a11fc1a9054e117a105c19b0da633020f1c1e304620e3c17241e3871e082c19c41af835e078a105c5b71aa107de6c3800282cf08c45cf8d4c8007000c0b3404584ba082c02241d384fa2ab4515414d8a9e0e12001c14d00060e542ba419f973a074a001c0cd0006067a0d6c22d019a097c0fb8253075e37d206cc04f01b2037c30d8c1e81a7034c06f8c5e834319d44384191896e0f241e584eb0e8212446b6409b813606b2001c167047e06840c880030731068606681a0849311d421684cf024e0aac366869108d507261c6803083430acc0d0814d032215d426381c90536064211fc6450aea05363df839711d6154c0a6412b84d204aa11cc433010d08de27881fb0ec508d64da820393de19ec4f441c38386218442a829110e108064638125133507e602e8a4e83e710dc4fb41ed8cf627ea090c12709a20d9c03d82c30c421af4090877d0b5106be0d7844d07e9078e18a88ce839728e4360872105e206c62ff80bc83570b1425040b5883a02d42034175863a24ca098c47f110d01ae03589ae820f192c19e889681c30b8c0fc40dd84620e3c6a3833480ef045c1d4402f819a00bc07081cb01ba07b403b8107075a0cbc18f8df503ed0386066835b00ee04c206ec02f039601dc01780cd020e16cc1d68178805f00bc3a080e0805f0c7c19780cd005e0e9431880dd1a2d038618f832f019a0e94318847901bb06ac15081a8805f07b406681f309ea00bc18f81f6805f00bc07080dd0d1e00ba06ec02f02ea03841e2874f0bda03740834175805e038425b80cd01ba041c0f1883081c3033437e813081bb07b41f981b1044614bc1a1822f04e60bb44a38a2a805f0c7c0708471005e07b40fb81751cb20442017c0dd019a287c21c805f005e303c09f8c1d030e23da070c0d701ba08041e08c6d01c230fa100c0df17d20ee406f81ed03ee05d45e18be500520efc5f585df0a22399c5ef8a2b0a6e1514231874507d235946c78bed19ce1a3408181b717ad07ce1ad80c91211052e0a5890683db0cbc18f825e803b0074150828b12cd078e2c88ce083c312ac05e41d586c616b417741cb819a06c42328830838718043044107819a174c08341b183620a841528297127506c60d8829f054e239a0d8c237120906ae47e8623124506763a18544831b17c467288250c5d05f639f81e2809305f41888675009105f64ff8445138105ee3288b010d1a35b20bcca0f07820fda009cdc50d0e004a0a6c25105660a2411a40ff9152271c4ca89f501fe06d20a5c9230ce224820a2c34715720b1a083c145029620dc083885082970ddc14988ee828b24141bb887082870e441f3413d839e072a098c0cd0501044e02e83d082173904214410785160be2061c4bf06990306100866e817b0d841b74095832a1162049c1c306dd020e100810680ff134c1b2406d861e15a2035c9e30ce22782034c97f0ce225f2033c2a313e9012622289f68047008c215403f9ae625ea00dc03f0a620004761801b077a08441dc806700da35c406180e900d201ac1db807f0492100c049824f03c2012415b81110626194c0ce84d507b6381a03fc06d0a6200fc035806900ce0004061801b042214541db8ec3077a03a41dc83db00fe05c470384d509ba067203fc0e90222156403f8133001e02a40cb834f069101fe0ca83e280d7000401f8ec300ce0ef406180e90772145404a808707fe0ff4060806b091e03dc70981f280d7104c7354069800200fc76180670a620ef406180e900da35c41dc801b0a2a06ac0358069010e0ff421984a108260ffc0604069842200fc29883b700fe16d4308806903da0c2c089811080ff14c401f83b7085e00041248403049e119c024807f022101ae29881ab007e3b0c03383bd018603a40368d710772145424b848909220fe40358015081a020c2f382dd09d60d22041c531007e0edc0d9808303da042a041c2b90a6200fc1db84670c2201fc0ea876b0612092a036c531007e000409e8067017a04c41db801b03ca08441de80c302fa03a40d9825300da08fc041406d9d86) (q (ReplayFast.packedGroup 6 0xdcc12580f3064a0a6449e40ad939e225c4da893d02560d9c51c80ad155504460ac8111063a04944e78897136a060454b41118222269a095c9cf112e26d44e3893d05861af43be8a97023e147414389668247161417840fb8aa603de08e805480d301a44b340e1882201b2059c35311b1025e0cc83ad08d9024600188e10292237c057809111a207742124091815e28ec3608721012222f405e85ff05e22352048c1e3116e0e0c31c82ad05060a5446188bb0b8e22c2043cb21139e07ac465405f93d20e8410689c6807f07bc19881d280730714100402d8a520ec200dc167003605940b183ab0ace39fc13680390029006e10583b9005a082c0f7801b02ce09b46c281230e8209ec1df85e1007e3a442c88830807f014c438402d841607bc00d83d5015e021c02f8741012e03840bd821904f603dc219802d077209b42f0812b0646089401f82e0810f021c02fc3b903ed006e0eb816703720ee40f7816703ae006c6c2826d0ace0eac1ea805f044208640f48e3305a209740598433011602440cc40b38a660c8c1a1405f84da164c2c481ef003607a472d80b3045d006e00d802d83ae059c09d401b83de006c0b3817d077a3614016805f02ce0ef46c283c101f5006e00d812282fb2d5c0be8bd7041e336a0bec205040e2faa0bcc0d3089501de03b8cca828b01ac001814482eb17842ee8cc4828b277422389ae824709b434681f6822326ac33a899c81e7113c483403581e62d046ef803503ed013615a804d1855042e46f81491195037e34e89dc81370d4c4644077999201dc1e08bd280ef083c2a587470d3e037c1b440458366011c1e685b5012e3ae2017c05b0d65008e424862a8007008c00187c70659000e13c85b3037e360c19d82ef0e16008c02a8003075a006404d83a5005e0942001c0231cf606fc00c808911d6154c2f1833100aa1c2c6c1810b0676026c08885911616000c0228076822306fc00c8023011223ac2a68553066239ec2f1870b1b060cec04d8117075a05d40d6833b037e075409b81230222039c0a24175837e23ac09dc3bf0371026e0ca809a80470eb4011412d912e04844654123837e07544248df70c5e1c2a06cc3a301d1008e01184ad0b661efc3e38345067604dc0138279063e0cbc0f38cb701b20334475812d0796087c11e817481b312b43e3827903ce0cbc18f85b3004e04dc0bc819901b20c0442040239cf606fc256812302b606e40cb83ad0b6617f43e3819909f204ec6b880cd026e2a1c0728a5f0b420c7c197823d0046009c0baccb1197a2f2c1808276804f009c1c388d482b305d449e40db81b6317a0a9c321111d02fe05f823082a306144ff404d9892314c61a8c2118aa147c0fa804c81b72edc06d8bf8829319c4470413b884e1f1c3a84131887611b2096c5fd0b66063208ec1e104d5013629a85431ba60132084c42d020205ac257812c81c709b40fb824501c6085207fc3d313420494469408f811e0122058c0ef0076005204ec549026e064c33440578bc2175c02b408f824e06ba046c1dd047d02160938280807f08bc131803e80cb05f438a40578bba34a2023c04708e2015c05780890bae093407f88d880af0efc2f6404783ba011c0448116808f015c0578047011e04c2023c057010a04240d680af01d2011c0588065026e391c07b822f0c7e0274177406580ae021404480e903ba011c2d1814900ca0472042c1dd008e168c02b808d026202240428149062e054c032c065063204ec2f08cc6810b02340578131008e04dc0428393045d021604680af026e04240d680890262011c02b80b103ba054411782ef057a18a42be830d0ac2056402a8085193505660c5822a82a30234098804715f61be41174131808e015c0ee80891582067c1988055055e01da046c057011a02bc047c30302922b04198408d811e02340ee80470b4604c4032cca3194a17842374047808e00340ca863d00ae02c40ee847104e2359c0328ac1067e17fc0da832d02a20224098824082a30b7c74780e900160542098c15906320a740984241994632342f0899513d20e84220894f137609041418c1912e6038c1f041b5808e01940ee8271015e003402b814906063a3c1df822c808f00340ca805703ba0cc402a808904e21ccc64d82af008d015e0ee83c700ba1d0404484050662015408b8056823b0c5c08e85ed02a72fcc2f081dd13d20e8405784710202054c5e4836b04e206d208ecbf30bc2038c5da80cd078a2fbc20283eb06fe27740ed87170aa62f746b2833105ae2f245f980e306622ed416c83eb023a2fd2148c69f06d10a2e4e782ab11950a2605788ca850326f413ec48313f509de2e786e6842b142c10a427387e2232a0dac9f711b606d44e64271832a0bfa137cd2518f213c468141db86fe1da432d41918a56076a001c19100050486090800284db0f5c001426b9ad6000a0bdc17b000507560ea800282f305e4001413d827a000a134cc810005099e1b18002826b04d400142198432000a122c2450005097e2d3800284bb0fcc001424f89b2000a125c57f0005006600c80028247048c001424389ea000a0adc15b000508fe5c0800284632dbc00142158d2a000a109c3f700050846674800284171a3c00141e5994e000a0f1cc590005077623d800283af135400141bf89ae000a0c9c193000506e62758002835b) (ReplayFast.packedGroup 6 0x10244f686c7045d012605781bf0032017c0ad837308e2092c02840398cb2006c003822f001a019c17a80de803700e405788d90512006c0578090807302bc01c85c1013609cc00688b3050e35cc45c40398b8202bc1f8800d053a22da00dc089015e21e2003c007015e232c02a80070072273400d824300ae19643368049039226ca02bc01b00aa001c01c89cd06d602bc000805700b200e402a8007011201ec4de4057800e26d200dc0070006273c0018055000e00e44e6836b0966006c2b38089015e0e344de840b051626d436583d900c100e62128057000e02bc01c89b5137a232c12489ce8073006c2c08593000e02bc02e8267026e00e41df817480ab022444b800780aa022400d858d0006001c1a040618766023202ac00700aa0e82003c055000e006c2c68057015e23644f48a3b0d7a1df40c289f480bb006c2c680570b2602bc0df815b08e204e4028400780ba00041af8007050200840c284090d961afc23981dd02d2006202ec055037e000c10881dd00bd015604480af0b82015402e806100c609cc032c07b0159018e02e85c10112096a030c05d0112018402e80550b8202bc51d86bd0efa19ec33a8151035d018633d842080bb003402e829d12a10176006805500020a7423a8089015e221c12388b680ab01540068057053a252202bc01b03ba0ecc061832280ab015402b80e702b9015e1d981dd01c60f3202ac5c10405006e10581dd00ae011c135805d00aa017c14e867b00c2082c00d804704d607744a5827f1225018602b820b03ba011c135805d00aa017c1af80af14721af43be81ed030a09ca02fc35f015e23644f48a390d7a1df40c281f280ab015c4e3820b00aa082c023826b00ba077402b80af1d2e08bc13980ad136a048449e405d8112225c02b820b0112011c135825a80b32704047840880af09b41dd85ec80ab0f1402b405180aa03fc02f404b8c8210cc10c402b8b3e18f40e684a0804b00140744021810a001e057810a800b0f0400080cd00ba016407380e507860ef4002800703a231046898d0d18de0fac01281db06fe336c38b8d650d1637347588080800f017402c80e701ca06f4030800507860ef404480cd01e2082c1218195028a0084015804b1a3e349463d8d05198a00940d28265027e001c65080eb0229012e2f083eb06d231d467e871500c6012c1328e5d016d00ae04480cd189e312c61b8c531846178409f8369182e1c5c07b81171b1e30b415f802b0a3e07c40db402181ce0f0c1de8005041603c40ca814500ba016407281bd00c202bc0668dfd1ce604cc09b80f5079e03ac17582fd0042313c61b8c090bc214f4025826500ca0da2010c0cd00a217841f5836918ea33f464f871700c6069402580210945014663d8d0505b614f417b80a10c9100160de80e501ce016402e8051000a018609a81d9018d001602880050bb60ef407280e7011202bc02e8061015614440388c0717fe14dc0fd87710a8a2fe43a287431bfa03dc6c7873f17f62ff470a802b06560e22038c0e701ca0ef400285db00c202ac0288089015e01743978c3500e2081c61280f7181a04fc05d8c1b1ce630e2038c0050bb60334038854a815730c411b8c0280c3014400285db077a0394044805d0e2202ac6398c650a6e07ec0308c611b6203dc0468c7718ba10fc48840ab800a1c4464580ab077a33ec02880050bb60224057805d0a96081c6688db101ee33fc647850f027e150465985351ce63402055c005019a176c038c2910e8d014600285db077a0394073800100a201c43888c69046e33c2038cc3b18021cbc6174051800a0ef40de80e501ce016402e800103ae399c0f4821103720e3c244819500e2051405580b5056e028402882070a76167c001814a80a3335c3888c26800b0ef41e181bd01ca039c02c805d000201440e88c6b187a03640eb81e9042206e41308195023605140028191104d01460de80e501ce016402e813500a20314063c1d703d206e41218213018e122c0b98dda818b01441e183bd01ce022402e80c51a0630cc65a85dd027e324407b80050c9205fc6cb854a81ef3a3416b808d022d03161e183bd01ca039c02e853701ee14dc2ee81fb046e30146388c79004a018406280051d1a31f2028c3bd078603940578dfd00a239cc07d853701ed03ee67c8d031922341c2ee80ba81ef177407b80fb1a3a09bc68185110e7e07ec0ce40fb8bba08dc67c8daf192103de6388c7918be319c2ee81fb06b9036600081d1046e33ca04ac47508e611f2043c341112d015610e89a68003090c00040459196049c0434001862e015400080fb01ee07e402e80d9023a0112000c05500060c5c140800102960c944da89cd0006273c05780891196072444b4001958207e402e85530226159c29580010bd6005c3ac80d904a637dc11c821880ab015411782350112025405680af00f609ca056c9bd086e27ea03dc3ef024e13444e6840b06d60df40c1807a812b096c44b4055801a015404a8373017a17fc04480af015a092c0ac8111136a04944de41118d5e0c744d188910242267a056c3170166019c08880ad073a03cc504824913d103ce33a8423024627c204ac24d01e626d44de8125139e025412480b2824b003449e8089015e04b2079c24d001a129c1908675131e24c44cc8089015e054c09088bc80ab003418f80550282))) (q (ReplayFast.packedGroup 6 0x8ec3bc400583ae000400980050016003c01a80530ace005c02385590bd600b40d6801900aa009c015802f006206640eb800302861ddc21380e08063011c00d849d163a2942017c1d70056006402980050026009c001801b06520162015c1d70002006402980050026011c2f5802700aa002c0078567002e1564001801b022e168c015862b0a120db4295823b005e126407c803114a2050c0cc4031800206641bd86ab065900be0eb8053008e17ac00280190026045c01385a3005614242958055005a006c3b580448057388c53e4027823a0aa408b84330ebd004e0eb8001006a0014005800f00a6159c00b80470bd600b40d680130c7a078c1bc8b49046200ac2068032802700040c98005001e00b400180550026032c0188023878210ea009c001003600d40028b49029a064c72980470bd60154284802708661daa002c1d7006a011c2ac8053005a0064001801b007e013402e804b000a00dc0098023005e016c02f402f8002004c01b804b000604c2009c1d7008e00640298559006a0154026805d003600fc016804b000a0ca401b8567002e06b40d385bf06f20aa401782fb002500de0eb804700a6006c01f8019005a156401a804d00ba012c0028329036605dc02a89170ace005c1e0822900ea18f40244005808e006c01b800500120f04116884304122bf2002c001008e006c0028b15014900de0eb8567002e06b4023801b008600141168843006e069c04185be8087075c00183dd1c7e010c00e833680bf006c1948217023202fa02ec00100c200fa026c001007e011c02f809900020dd411880fd0326078c01e8055005a11c4001805d062e013202ec1d700020dd4118819303c6015401680190006019c30c805d01a200c2033c04700361a5c0e381bb04ad017600083c1076a10f2017c047003600bc08c403f83ae015400c8003007e078c013819300b3017402c818e80bb000401e80030c6201740948524804f000c3188067004e017602e802c80cf0004001803d033606a41478068807f015401a8053008e1564016801b007e210c022cd71078208a201fc0551ae200fc08e832c807f000401a8045000601541cd8193014e011c00d8305007d01160eb805300aa011c2f5802d035a00640258dd50002075c31e8567002e011c00d81990b7e0de40338233044e08ac30782cf000a10d4022406786f216fc31e832d0596028c1ac8563034d012e02383a2806b006c04f80470bd6014c1d8804b03ae006c04f80470bd60c3c20b802d07720f04029858d0ace005c00c821903ee00d40458001000611b40438063020205e2032c0010279018e001803880bb011c2e0807680b300041d2800301ba06a40ef815706ad010e0eb835109c5007e00f8042809b041408540498002000c2368069050a01244ad402d83ae0004001805d0c6201640dc819704be00f41088019008e006c2e080530bd600b41d8852b029a01546b880a7012a013202ec1d700020172030c04700bf17ac20b8777033101660eb800100b2017602385eb1956105c3bb40598002075c12f8211008e00642f581b900a6051420b8567000618c40cb803d026a32ac04b8087012a02e403c8345064e17fc08380dd1a4e035c63f405788ea042202ac0471d21014e560801a8097058c025405180020ad2024c93d0ce22562023c553003501160b281aa808311c408084490bfe02f408b8442807f141c00a8461068e38fa01ac171006900e601c89ee803b065c0af842700d9006e00d85b70bd60efc00e402b832e043200ec00103ae32ac00d85b70192084a00dc01b075a000400e802b03c611b201cc1df13690096000886110560834434402182ce164467085ed078a082a00dc021077e006a010c001005606641ba80390b66009401081e9029617b4515803f08da014c34682d7046100e600081d71b3232aa018c00108d900ae0008830804b00040f1883080430f0400dc0011c79003600082c0800f00040cc400580b60052000c243003600841c08005000602240128001114622ac0068887114a0f941ef82950506188413a82d5111d00060108025003600140018001000e27bc124827c800f006c00084d30042003400386bd0efa06146df895113460a54141891900fe25d2003c021000e28ec4a4859b13ad0006010835f00020014001801b13e20c1c4fe4025803600841c0800500060224322833d03be00c41404021804227344de800d000a000c0038089015e0112010c00108aa0014001864506d60a040108409048626d2002c0050112225c00280890056108c01580050112009412d402b8742001601589bd03ae0064000802b003602bc0938047000a10241c6838b1ae626e2002c047000e006c093803903ae0064002802b0bca1b2c35f8a39135a12c42cd8b6b02da05bc49a898301fa01cc0068255008206ec4af828d1201011e015836b06ce2734006893c8073075c00c80010056006c05789b302020b844dd84d1081211d41998400805700ac01c8675045e003414e895a805700e400d8089037e009400c8065040500960df80af02b607740128137005609ac060855b021d00ae0028089022e0cb4174402582b60774127800d032a06fc003808905de0e4c0498047082e0094206802b001e002c054403980360e0400389dd096200e44ca8b6b13e900e6000803906be006c02489f9024e) (q (ReplayFast.packedGroup 5 0x11c4000800d000e064c6a085bf00120014013800309a2049c0c286cd0d22002c216846a8017090c1f68018801306541ea801f064500160008025000e064c4658127002e003431e89af003a002400281931ae600446a38631026e06a46644007800200940ca80f10486001c44b89b5002e10b4257800b004626bc0b58057003a1b041d3872105e201042ff81e50035002e0058024800f0094003800b84460012003c007001e002a003c007001e004a003c025032a03c4003800108e2090c010835f0d821ae40048d7305a2047c07680150cea03cc0d88998802b090c00c81cb0029009601280279ae60022001c00301650016002800304350096001822e8047148c002400180020e92010c1fd0009007e0eb8dc4803b107c002401b8002029a00cc00313d1005e00189c6802b000c4ca4013800622a2007c2a70009002e00189dc8013000c00081c2800b000443080030002001443b8d730385001600180010341000e02a81d70002001400481970372367400581d700020024001800f032e11b40dc80051b3a008c0eb80150012003c0c98005026e006402380130035005600481931bfa0012007c193000a078c0e78379001e37f41184013801e055402985eb0b4606cc705813314fa006c0a68508801f00040ff400b83ae064c0af819700060f546be850d0b5e007409983b914fa089413640098012002c0eb800100e600f40028199030e047c00c800308da021c03c806300d60404010800f127e096402780cf01b5002e00081d7001200f40028199030e047c00c8003001638e42368087012a018c080816b0d821ae4069814e801f075c002801900fa07da005c1d7000a0064023801b0016027407786690dd2045c01d83290459002e0008009007a075c00080050332061c00c8003012a021c005810100263052005c1d70006006401c400983ae000403280051b3a078c053825f0032002c02880090cd2003c0098015073e30f200ac1d70002078c053825f003607bc2e080170a9600543a3869f0782007c1b483b901aa2eba00fcc01028e2e9a00bc047073e310200ac029003607bc2e0854b0a221d146b28ce70202040c08e888e8027011c00d81ef0b822fe460b8c130a961d2c70f83c107722ea400f8c10801f000432a886080130004002800b1b3a01940f180a703ae000400d805b0012001400c8047087608b405881c1034610f4607400b83ae000418b800500ca097c2388d9d03c6029c08f80190036002c02d843b0049002e0eb80010332002c0028d9d00ca078c0538019002a38fc31e8195067e01bc0b08268801700140c4800d03c618f4007800b025e0cb413583730af6) (ReplayFast.packedGroup 0 0x12819501e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24023 : (runProg 6 (evenMask 217) (s24023,get4 s24023 0) p24023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h76 h80 h88 h96 h99 h100 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u107 := (R u103 (R u100 (R u99 Z1796 99) 100) 103)
  have u115 := (R u103 (R u100 (R u99 Z1797 99) 100) 103)
  have u67 := (R u103 (R u100 (R u99 Z1798 99) 100) 103)
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s24023 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4663 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z999,(R (R Z5863 u60 60) u124 124),Z999,Z999⟩,⟨(R Z1971 u104 104),Z6890,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2952⟩,⟨⟨Z270,(R (R Z5085 u60 60) u124 124),Z270,Z270⟩,⟨(R u24 Z1202 24),Z6106,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u45 Z2306 45),Z7165,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3317⟩,⟨⟨(R u12 Z472 12),(R Z5366 u96 96),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1395,(R Z6372 u104 104),Z1395,Z1395⟩,⟨(R u113 Z2510 113),Z7595,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3620⟩,⟨⟨(R Z746 u16 16),(R (R Z5595 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),Z6634,(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2768,Z3986⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4727 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1031,Z5968,Z1031,Z1031⟩,⟨Z2050,Z6925,Z2050,Z2050⟩,Z2999⟩,⟨⟨Z294,Z5174,Z294,Z294⟩,⟨(R u24 Z1218 24),Z6156,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u109 Z2328 109),(R Z7266 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3368⟩,⟨⟨(R u12 Z513 12),(R (R Z5415 u60 60) u124 124),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u12 Z1425 12),Z6430,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u113 Z2549 113),Z7757,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3710⟩,⟨⟨(R (R u80 (R Z829 u76 76) 80) u96 96),(R Z5694 u107 107),(R (R u80 (R Z829 u76 76) 80) u96 96),(R (R u80 (R Z829 u76 76) 80) u96 96)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6690,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2785,Z4155⟩⟩,⟨⟨⟨Z87,(R (R Z4796 u60 60) u124 124),Z87,Z87⟩,⟨(R u24 Z1107 24),Z6012,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2153,Z6986,Z2153,Z2153⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u103 Z335 103),Z5254,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1321,Z6206,Z1321,Z1321⟩,⟨(R u109 Z2362 109),Z7351,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3454⟩,⟨⟨(R u12 Z573 12),(R Z5463 u96 96),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1487 93),Z6518,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R Z2649 u36 36) u60 60),Z3767⟩,⟨⟨Z923,(R (R Z5742 u96 96) u107 107),Z923,Z923⟩,⟨(R u100 (R u99 Z1853 99) 100),Z6748,(R u100 (R u99 Z1853 99) 100),(R u100 (R u99 Z1853 99) 100)⟩,Z2840,(R (R Z4302 u60 60) u124 124)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4856 u60 60) u96 96) u124 124),Z194,Z194⟩,⟨Z1148,Z6064,Z1148,Z1148⟩,⟨Z2184,Z7085,Z2184,Z2184⟩,Z3237⟩,⟨⟨Z380,(R (R Z5311 u60 60) u124 124),Z380,Z380⟩,⟨Z1353,(R Z6264 u104 104),Z1353,Z1353⟩,⟨Z2435,(R Z7539 u104 104),Z2435,Z2435⟩,Z3501⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5536 u96 96) u107 107),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),Z6560,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2719 113),Z3825⟩,⟨⟨Z960,(R (R Z5814 u60 60) u124 124),Z960,Z960⟩,⟨Z1925,(R Z6810 u104 104),Z1925,Z1925⟩,(R u64 (R u24 Z2860 24) 64),(R (R Z4503 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4698 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1004,(R (R Z5870 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1975,Z6895,Z1975,Z1975⟩,(R Z2968 u60 60)⟩,⟨⟨Z281,(R (R Z5112 u60 60) u124 124),Z281,Z281⟩,⟨(R u24 Z1206 24),Z6120,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2315 109),Z7183,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3321⟩,⟨⟨Z492,Z5383,Z492,Z492⟩,⟨Z1403,Z6386,Z1403,Z1403⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u115 115),Z7625,(R (R u113 (R Z2521 u97 97) 113) u115 115),(R (R u113 (R Z2521 u97 97) 113) u115 115)⟩,Z3639⟩,⟨⟨(R u80 Z756 80),Z5618,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1566 29),Z6654,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2772,(R Z4007 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4761,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1038 u88 88),Z5980,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2056 u36 36),(R Z6951 u104 104),(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z3038⟩,⟨⟨Z298,(R (R Z5187 u60 60) u124 124),Z298,Z298⟩,⟨(R u24 Z1224 24),Z6170,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R u45 Z2333 45),Z7307,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3384⟩,⟨⟨(R u12 Z522 12),Z5426,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1441,Z6438,Z1441,Z1441⟩,⟨(R u113 Z2554 113),(R Z7803 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3719⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5705 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1733 u36 36),Z6714,(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R Z2811 u39 39),(R (R Z4179 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4807 u107 107),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1127,Z6020,Z1127,Z1127⟩,⟨Z2159,Z6994,Z2159,Z2159⟩,Z3176⟩,⟨⟨(R u103 Z346 103),(R Z5264 u96 96),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1330,Z6214,Z1330,Z1330⟩,⟨(R u45 Z2383 45),(R Z7375 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3460⟩,⟨⟨(R u12 Z580 12),(R (R Z5491 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1491 93),(R Z6538 u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R (R Z2653 u36 36) u60 60),Z3797⟩,⟨⟨Z927,(R Z5748 u96 96),Z927,Z927⟩,⟨(R u100 Z1860 100),Z6759,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2846,Z4354⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4886 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1158 24),Z6074,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2210 u35 35),Z7118,(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R Z3261 u128 128)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5318,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1358,Z6274,Z1358,Z1358⟩,⟨(R u80 Z2474 80),(R Z7543 u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3546⟩,⟨⟨(R Z692 u16 16),(R Z5541 u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1509 29),(R Z6604 u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2742,Z3850⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R (R Z5847 u60 60) u124 124),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1936,Z6832,Z1936,Z1936⟩,(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z4538 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4710 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1017,Z5902,Z1017,Z1017⟩,⟨(R u103 Z2019 103),Z6907,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2982⟩,⟨⟨Z286,(R (R Z5135 u60 60) u124 124),Z286,Z286⟩,⟨(R u24 Z1210 24),(R Z6138 u104 104),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u109 Z2319 109),(R Z7219 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3333⟩,⟨⟨Z504,(R (R Z5400 u60 60) u124 124),Z504,Z504⟩,⟨Z1408,Z6410,Z1408,Z1408⟩,⟨(R u49 Z2525 49),(R Z7705 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3677⟩,⟨⟨(R u80 Z805 80),(R (R (R Z5640 u60 60) u107 107) u124 124),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1591 93),Z6664,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2776,Z4034⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4784,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),Z5990,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2116 109),Z6961,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R (R Z3050 u107 107) u115 115) u124 124)⟩,⟨⟨Z314,(R (R Z5205 u60 60) u124 124),Z314,Z314⟩,⟨(R u93 Z1281 93),Z6190,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2338 45),Z7321,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3403⟩,⟨⟨(R (R Z559 u67 67) u76 76),(R (R Z5440 u60 60) u124 124),(R (R Z559 u67 67) u76 76),(R (R Z559 u67 67) u76 76)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),Z6494,(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2558 113),(R Z7810 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3737⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5732 u96 96) u107 107),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,(R Z6723 u104 104),Z1737,Z1737⟩,Z2817,(R Z4211 u96 96)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4815 u96 96),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1139,Z6034,Z1139,Z1139⟩,⟨Z2171,(R Z7013 u104 104),Z2171,Z2171⟩,(R Z3206 u128 128)⟩,⟨⟨(R u24 Z356 24),(R (R Z5295 u60 60) u124 124),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1343,Z6238,Z1343,Z1343⟩,⟨(R u45 Z2395 45),Z7491,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3467⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R (R Z5496 u60 60) u107 107) u124 124),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1495 93),Z6544,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u100 Z2670 100),Z3810⟩,⟨⟨Z932,(R Z5752 u96 96),Z932,Z932⟩,⟨(R u45 Z1879 45),Z6774,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u64 Z2851 64),Z4386⟩⟩,⟨⟨⟨Z244,(R (R Z4898 u60 60) u124 124),Z244,Z244⟩,⟨Z1192,Z6080,Z1192,Z1192⟩,⟨Z2242,(R Z7129 u104 104),Z2242,Z2242⟩,(R u64 Z3268 64)⟩,⟨⟨(R u65 Z440 65),Z5331,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,Z6282,Z1369,Z1369⟩,⟨(R u49 Z2494 49),Z7578,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3574⟩,⟨⟨(R u80 Z708 80),Z5568,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1532 93),(R Z6612 u104 104),(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2750,Z3866⟩,⟨⟨(R u24 Z990 24),(R (R Z5851 u60 60) u124 124),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1943,(R Z6856 u104 104),Z1943,Z1943⟩,(R u113 Z2921 113),(R Z4547 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1024,Z5958,Z1024,Z1024⟩,⟨(R (R u103 Z2027 103) u104 104),Z6912,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R Z2994 u124 124)⟩,⟨⟨Z290,(R Z5147 u96 96),Z290,Z290⟩,⟨(R u24 Z1214 24),Z6148,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u109 Z2323 109),Z7242,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3353⟩,⟨⟨(R Z509 u76 76),(R (R (R Z5405 u60 60) u107 107) u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1414,Z6422,Z1414,Z1414⟩,⟨(R u49 Z2529 49),Z7716,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3691⟩,⟨⟨(R (R u80 (R Z824 u76 76) 80) u96 96),(R (R Z5651 u60 60) u124 124),(R (R u80 (R Z824 u76 76) 80) u96 96),(R (R u80 (R Z824 u76 76) 80) u96 96)⟩,⟨(R u93 Z1595 93),Z6678,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2781,Z4123⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4790,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),Z6002,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2144,Z6969,Z2144,Z2144⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z325 u39 39),(R Z5224 u96 96),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u93 Z1293 93),Z6194,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2358 109),Z7346,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3434⟩,⟨⟨(R (R Z564 u67 67) u107 107),(R Z5459 u96 96),(R (R Z564 u67 67) u107 107),(R (R Z564 u67 67) u107 107)⟩,⟨(R u29 Z1483 29),Z6506,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2586 49),Z7844,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3759⟩,⟨⟨Z908,(R Z5737 u96 96),Z908,Z908⟩,⟨(R u100 (R u99 Z1846 99) 100),Z6732,(R u100 (R u99 Z1846 99) 100),(R u100 (R u99 Z1846 99) 100)⟩,(R u103 Z2827 103),Z4247⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4835 u60 60) u124 124),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1144 u88 88),Z6052,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2179,Z7029,Z2179,Z2179⟩,Z3211⟩,⟨⟨(R u24 Z365 24),(R (R Z5307 u60 60) u124 124),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1348,Z6252,Z1348,Z1348⟩,⟨(R u109 Z2412 109),(R Z7514 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3495⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5506 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1499 93),Z6552,(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2705,Z3817⟩,⟨⟨Z944,(R (R (R Z5804 u60 60) u107 107) u124 124),Z944,Z944⟩,⟨(R u109 Z1906 109),(R Z6798 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u24 Z2856 24),Z4451⟩⟩,⟨⟨⟨Z262,(R (R Z5070 u60 60) u124 124),Z262,Z262⟩,⟨(R Z1197 u88 88),Z6090,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u12 Z2255 12),(R Z7145 u104 104),(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R u64 Z3278 64)⟩,⟨⟨(R u65 Z452 65),Z5345,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1389,Z6352,Z1389,Z1389⟩,⟨(R u49 Z2503 49),(R Z7589 u104 104),(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3591⟩,⟨⟨(R u80 Z712 80),(R (R Z5578 u60 60) u124 124),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1536 93),(R Z6622 u104 104),(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2757,Z3876⟩,⟨⟨(R u24 Z995 24),(R Z5859 u107 107),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1957,Z6884,Z1957,Z1957⟩,(R u113 Z2934 113),(R (R Z4610 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4682 u60 60) u107 107) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z1000 24),(R (R Z5866 u60 60) u124 124),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1972 u104 104),Z6891,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2956⟩,⟨⟨Z275,Z5093,Z275,Z275⟩,⟨(R u24 Z1203 24),Z6108,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u45 Z2312 45),Z7177,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3318⟩,⟨⟨(R u12 Z475 12),(R Z5368 u96 96),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1396,Z6374,Z1396,Z1396⟩,⟨(R u113 Z2515 113),(R Z7605 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3632⟩,⟨⟨(R Z747 u16 16),(R Z5601 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1557 29),Z6636,(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2769,Z3990⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4731,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1035,Z5974,Z1035,Z1035⟩,⟨(R (R Z2051 u36 36) u39 39),Z6926,(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,Z3018⟩,⟨⟨Z295,(R (R Z5175 u60 60) u124 124),Z295,Z295⟩,⟨(R u24 Z1219 24),Z6160,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u45 Z2330 45),(R Z7267 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3373⟩,⟨⟨(R u12 Z515 12),(R (R Z5416 u60 60) u124 124),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u12 Z1427 12),Z6432,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u113 Z2550 113),Z7761,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3715⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5695 u60 60) u107 107) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6692,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2786,Z4171⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4799,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1108 24),Z6014,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2156,Z6987,Z2156,Z2156⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u103 Z336 103),(R (R Z5255 u60 60) u124 124),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1322,Z6207,Z1322,Z1322⟩,⟨(R u109 Z2363 109),(R Z7370 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3455⟩,⟨⟨(R u12 Z574 12),(R Z5475 u107 107),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1488 93),Z6520,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R Z2650 u60 60),Z3793⟩,⟨⟨Z924,(R Z5743 u96 96),Z924,Z924⟩,⟨(R u100 (R u99 Z1854 99) 100),Z6753,(R u100 (R u99 Z1854 99) 100),(R u100 (R u99 Z1854 99) 100)⟩,Z2841,Z4314⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4872,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1149 24),(R Z6070 u104 104),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2186,(R Z7087 u104 104),Z2186,Z2186⟩,(R Z3258 u128 128)⟩,⟨⟨(R u80 Z381 80),Z5312,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1354,Z6268,Z1354,Z1354⟩,⟨(R u64 Z2452 64),(R Z7540 u104 104),(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3505⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5537 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),Z6562,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2720 113),Z3830⟩,⟨⟨Z962,(R (R Z5815 u60 60) u124 124),Z962,Z962⟩,⟨Z1928,Z6812,Z1928,Z1928⟩,Z2867,(R Z4519 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4699 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1006 24),Z5871,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1976 u104 104),Z6901,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R Z2970 u60 60)⟩,⟨⟨Z282,(R Z5116 u96 96),Z282,Z282⟩,⟨(R u24 Z1207 24),Z6128,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u109 Z2316 109),(R Z7207 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3325⟩,⟨⟨Z495,Z5386,Z495,Z495⟩,⟨Z1404,Z6394,Z1404,Z1404⟩,⟨Z2522,(R Z7689 u104 104),Z2522,Z2522⟩,Z3641⟩,⟨⟨(R u80 Z757 80),Z5621,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1567 29),Z6656,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2773,Z4013⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4765 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1040 u88 88),Z5986,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2083,Z6952,Z2083,Z2083⟩,(R (R (R Z3046 u107 107) u115 115) u124 124)⟩,⟨⟨Z299,(R (R Z5190 u60 60) u124 124),Z299,Z299⟩,⟨(R u24 Z1226 24),Z6178,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R u45 Z2334 45),(R Z7312 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3385⟩,⟨⟨Z531,(R Z5432 u96 96),Z531,Z531⟩,⟨(R (R Z1460 u76 76) u96 96),Z6440,(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u113 Z2555 113),(R Z7804 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3724⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5706 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1734 u36 36),Z6715,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R Z2812 u39 39),Z4183⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4809,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1128,Z6022,Z1128,Z1128⟩,⟨Z2165,Z6995,Z2165,Z2165⟩,Z3183⟩,⟨⟨(R Z347 u67 67),(R (R (R Z5265 u60 60) u96 96) u124 124),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1337,Z6216,Z1337,Z1337⟩,⟨(R u45 Z2385 45),Z7386,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3462⟩,⟨⟨(R u12 Z581 12),Z5492,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1492 93),(R Z6540 u104 104),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R (R Z2654 u36 36) u60 60),Z3799⟩,⟨⟨Z928,(R Z5749 u96 96),Z928,Z928⟩,⟨(R u100 Z1864 100),Z6768,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R u24 Z2847 24),(R (R Z4358 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4890 u107 107),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1186,Z6075,Z1186,Z1186⟩,⟨(R Z2211 u35 35),(R Z7120 u104 104),(R Z2211 u35 35),(R Z2211 u35 35)⟩,Z3263⟩,⟨⟨Z406,Z5322,Z406,Z406⟩,⟨Z1360,Z6276,Z1360,Z1360⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z7544 u104 104),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3547⟩,⟨⟨(R Z693 u16 16),Z5552,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1510 29),(R Z6606 u104 104),(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2743,Z3854⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5848,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1937,Z6833,Z1937,Z1937⟩,(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z4539 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4711 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,(R Z5922 u104 104),Z1018,Z1018⟩,⟨(R u103 (R u99 Z2020 99) 103),(R Z6909 u104 104),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,Z2989⟩,⟨⟨Z287,(R Z5141 u96 96),Z287,Z287⟩,⟨(R u24 Z1211 24),(R Z6140 u104 104),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u109 Z2320 109),Z7238,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3337⟩,⟨⟨(R Z506 u76 76),Z5401,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1409,Z6412,Z1409,Z1409⟩,⟨(R u49 Z2526 49),(R Z7706 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3679⟩,⟨⟨(R u80 Z807 80),(R (R Z5644 u60 60) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1592 93),Z6668,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2777,(R (R Z4038 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4785,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),Z5992,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2128 109),(R Z6963 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R Z3051 u107 107) u115 115)⟩,⟨⟨Z321,(R Z5211 u96 96),Z321,Z321⟩,⟨(R u93 Z1286 93),Z6191,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2339 45),Z7322,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3425⟩,⟨⟨(R (R (R Z560 u67 67) u76 76) u107 107),(R (R Z5451 u60 60) u124 124),(R (R (R Z560 u67 67) u76 76) u107 107),(R (R (R Z560 u67 67) u76 76) u107 107)⟩,⟨(R u29 Z1468 29),Z6496,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2576 49),Z7825,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3739⟩,⟨⟨Z883,(R Z5734 u96 96),Z883,Z883⟩,⟨(R u100 Z1749 100),Z6724,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u103 Z2821 103),Z4235⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4821,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1140,Z6038,Z1140,Z1140⟩,⟨Z2175,Z7016,Z2175,Z2175⟩,(R Z3207 u128 128)⟩,⟨⟨(R u24 Z359 24),(R Z5299 u107 107),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1345,Z6242,Z1345,Z1345⟩,⟨(R u45 Z2398 45),(R Z7493 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3488⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z5500 u60 60) u124 124),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1496 93),Z6546,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u100 Z2673 100),Z3811⟩,⟨⟨Z933,Z5797,Z933,Z933⟩,⟨(R u45 Z1880 45),Z6777,(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2852,Z4394⟩⟩,⟨⟨⟨Z247,Z4899,Z247,Z247⟩,⟨Z1193,Z6082,Z1193,Z1193⟩,⟨Z2243,Z7130,Z2243,Z2243⟩,(R u64 Z3272 64)⟩,⟨⟨(R u65 Z441 65),Z5335,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1380,Z6284,Z1380,Z1380⟩,⟨(R u49 Z2495 49),(R Z7580 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3578⟩,⟨⟨(R u80 Z709 80),(R Z5573 u107 107),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1533 93),(R Z6614 u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2754,Z3868⟩,⟨⟨Z992,(R (R (R Z5854 u60 60) u107 107) u124 124),Z992,Z992⟩,⟨Z1946,(R Z6858 u104 104),Z1946,Z1946⟩,(R u113 Z2927 113),(R Z4550 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4722 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,Z5960,Z1025,Z1025⟩,⟨Z2044,Z6919,Z2044,Z2044⟩,(R Z2995 u124 124)⟩,⟨⟨Z291,Z5158,Z291,Z291⟩,⟨(R u24 Z1215 24),Z6150,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 Z2324 109),Z7243,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3357⟩,⟨⟨Z510,Z5408,Z510,Z510⟩,⟨(R u12 Z1416 12),Z6424,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u49 Z2530 49),Z7725,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3694⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R (R Z5657 u96 96) u107 107),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R Z1604 u96 96),Z6680,(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2782,Z4134⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4792,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1091,Z6006,Z1091,Z1091⟩,⟨Z2150,Z6982,Z2150,Z2150⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R Z326 u39 39),(R (R Z5232 u60 60) u124 124),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u93 Z1299 93),Z6196,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2359 109),Z7348,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3437⟩,⟨⟨(R u12 Z567 12),(R Z5460 u96 96),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1484 93),Z6510,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2588 49),Z7846,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3760⟩,⟨⟨Z920,(R (R Z5739 u96 96) u107 107),Z920,Z920⟩,⟨(R u100 (R u99 Z1847 99) 100),Z6737,(R u100 (R u99 Z1847 99) 100),(R u100 (R u99 Z1847 99) 100)⟩,(R u103 Z2829 103),Z4251⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z4846 u60 60) u124 124),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1145 u88 88),Z6058,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2180,Z7042,Z2180,Z2180⟩,(R u64 Z3216 64)⟩,⟨⟨Z366,Z5308,Z366,Z366⟩,⟨Z1349,Z6254,Z1349,Z1349⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7516,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3496⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5507 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1501 29),Z6554,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2708 113),Z3818⟩,⟨⟨Z957,(R (R Z5808 u60 60) u124 124),Z957,Z957⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6800,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u64 Z2857 64),(R (R Z4458 u60 60) u124 124)⟩⟩,⟨⟨⟨Z263,Z5073,Z263,Z263⟩,⟨(R Z1198 u88 88),Z6092,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u100 Z2279 100),(R Z7146 u104 104),(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u64 Z3279 64)⟩,⟨⟨Z455,(R (R Z5349 u60 60) u124 124),Z455,Z455⟩,⟨Z1391,Z6358,Z1391,Z1391⟩,⟨(R u49 Z2505 49),Z7590,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3595⟩,⟨⟨Z715,(R (R Z5581 u60 60) u124 124),Z715,Z715⟩,⟨(R Z1552 u96 96),(R Z6624 u104 104),(R Z1552 u96 96),(R Z1552 u96 96)⟩,Z2762,Z3879⟩,⟨⟨(R u24 Z996 24),(R (R (R Z5860 u60 60) u107 107) u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1967,Z6885,Z1967,Z1967⟩,(R u113 Z2939 113),(R (R Z4611 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4683 u60 60) u107 107) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z1001 24),(R (R Z5867 u60 60) u124 124),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1973 u104 104),(R Z6893 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2965⟩,⟨⟨Z276,(R Z5096 u107 107),Z276,Z276⟩,⟨(R u24 Z1204 24),Z6114,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2313 109),(R Z7180 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3319⟩,⟨⟨Z478,(R Z5369 u96 96),Z478,Z478⟩,⟨Z1400,Z6378,Z1400,Z1400⟩,⟨(R u113 Z2517 113),(R Z7606 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3633⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5605 u60 60) u96 96) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1564 29),Z6638,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2770,Z3994⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4752,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1036 u88 88),Z5976,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z2053 u36 36) u39 39),Z6946,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,(R Z3021 u60 60)⟩,⟨⟨Z296,(R (R (R Z5180 u60 60) u107 107) u124 124),Z296,Z296⟩,⟨(R u24 Z1220 24),Z6162,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R u45 Z2331 45),Z7284,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3375⟩,⟨⟨(R u12 Z518 12),(R Z5420 u96 96),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u12 Z1430 12),Z6434,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u113 Z2552 113),(R Z7797 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3716⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5699 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6694,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2787,Z4175⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4802 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1111 24),Z6016,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2157,Z6990,Z2157,Z2157⟩,Z3158⟩,⟨⟨(R u103 Z341 103),(R Z5261 u96 96),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1327,Z6210,Z1327,Z1327⟩,⟨(R u109 Z2364 109),(R Z7371 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3456⟩,⟨⟨(R u12 Z575 12),Z5477,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1489 93),Z6524,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R Z2651 u36 36),Z3794⟩,⟨⟨Z925,(R (R (R Z5744 u60 60) u96 96) u124 124),Z925,Z925⟩,⟨(R u100 Z1858 100),(R Z6756 u104 104),(R u100 Z1858 100),(R u100 Z1858 100)⟩,Z2843,(R Z4326 u96 96)⟩⟩,⟨⟨⟨Z218,(R (R Z4873 u60 60) u124 124),Z218,Z218⟩,⟨(R u24 Z1154 24),(R Z6072 u104 104),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2188,Z7097,Z2188,Z2188⟩,(R Z3259 u128 128)⟩,⟨⟨(R u80 Z384 80),Z5313,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1355,Z6270,Z1355,Z1355⟩,⟨(R Z2457 u16 16),(R Z7541 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3506⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5538 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),Z6564,(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2731,Z3843⟩,⟨⟨Z967,(R (R (R Z5840 u60 60) u107 107) u124 124),Z967,Z967⟩,⟨Z1930,Z6829,Z1930,Z1930⟩,(R (R Z2888 u88 88) u128 128),(R Z4527 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4703,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1007 24),(R (R Z5872 u60 60) u124 124),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6904,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,Z2978⟩,⟨⟨Z284,Z5118,Z284,Z284⟩,⟨(R u24 Z1208 24),Z6130,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u109 Z2317 109),Z7210,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3326⟩,⟨⟨Z502,Z5388,Z502,Z502⟩,⟨Z1406,Z6406,Z1406,Z1406⟩,⟨(R u49 Z2523 49),Z7691,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3672⟩,⟨⟨Z767,Z5623,Z767,Z767⟩,⟨(R u29 Z1569 29),Z6658,(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2774,Z4030⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4772,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1041 u88 88),Z5988,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z2084 45),Z6953,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z3047 u115 115) u124 124)⟩,⟨⟨Z300,(R (R Z5191 u60 60) u124 124),Z300,Z300⟩,⟨(R u29 Z1255 29),Z6182,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2335 45),Z7313,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3388⟩,⟨⟨Z538,Z5434,Z538,Z538⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),Z6442,(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2556 113),(R Z7806 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3733⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5718 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1735 u36 36),Z6720,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2815,Z4187⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4810 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1131,Z6024,Z1131,Z1131⟩,⟨Z2166,(R Z7009 u104 104),Z2166,Z2166⟩,Z3201⟩,⟨⟨Z353,(R Z5266 u96 96),Z353,Z353⟩,⟨Z1341,Z6218,Z1341,Z1341⟩,⟨(R u45 Z2386 45),Z7390,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3463⟩,⟨⟨(R u12 Z585 12),Z5493,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1493 93),Z6541,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u100 Z2666 100),Z3800⟩,⟨⟨Z930,(R (R (R Z5750 u60 60) u96 96) u124 124),Z930,Z930⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z6771 u104 104),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,(R u64 (R u24 Z2849 24) 64),(R (R Z4359 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z4891 u60 60) u107 107) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1187,Z6076,Z1187,Z1187⟩,⟨Z2212,Z7121,Z2212,Z2212⟩,(R u64 Z3266 64)⟩,⟨⟨Z429,Z5323,Z429,Z429⟩,⟨Z1364,Z6278,Z1364,Z1364⟩,⟨(R u49 Z2490 49),Z7553,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3566⟩,⟨⟨(R Z694 u16 16),Z5555,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1526,(R Z6608 u104 104),Z1526,Z1526⟩,Z2748,Z3855⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5849,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1940,Z6834,Z1940,Z1940⟩,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z4542 u60 60) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z4715,(R (R (R u65 Z34 65) u67 67) u97 97),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨Z1019,Z5954,Z1019,Z1019⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6910,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,Z2990⟩,⟨⟨Z288,(R Z5144 u96 96),Z288,Z288⟩,⟨(R u24 Z1212 24),Z6144,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2321 109),(R Z7240 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3351⟩,⟨⟨(R Z507 u76 76),Z5402,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1412,(R Z6418 u104 104),Z1412,Z1412⟩,⟨(R u49 Z2527 49),(R Z7707 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3689⟩,⟨⟨(R u80 Z812 80),(R (R Z5647 u60 60) u124 124),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1593 93),Z6674,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2778,Z4043⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4786,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),(R Z5998 u104 104),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z2133 u97 97) u107 107),Z6964,(R (R Z2133 u97 97) u107 107),(R (R Z2133 u97 97) u107 107)⟩,Z3105⟩,⟨⟨(R Z322 u39 39),Z5213,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1287 93),Z6192,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2356 109),(R Z7324 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3432⟩,⟨⟨(R (R (R Z562 u67 67) u76 76) u107 107),(R Z5457 u96 96),(R (R (R Z562 u67 67) u76 76) u107 107),(R (R (R Z562 u67 67) u76 76) u107 107)⟩,⟨(R u29 Z1472 29),(R Z6502 u104 104),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2577 49),Z7833,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3756⟩,⟨⟨Z906,(R (R (R Z5735 u60 60) u96 96) u124 124),Z906,Z906⟩,⟨Z1755,Z6726,Z1755,Z1755⟩,Z2822,(R (R Z4242 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4823 u60 60) u124 124),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1142 u88 88),Z6046,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2177,Z7020,Z2177,Z2177⟩,(R Z3208 u128 128)⟩,⟨⟨Z360,(R (R (R Z5300 u60 60) u107 107) u124 124),Z360,Z360⟩,⟨Z1346,Z6244,Z1346,Z1346⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7495,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3489⟩,⟨⟨Z618,(R (R Z5503 u60 60) u124 124),Z618,Z618⟩,⟨(R u93 Z1497 93),Z6548,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R (R Z2676 u115 115) u124 124),Z3813⟩,⟨⟨Z934,Z5798,Z934,Z934⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6793,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u24 Z2853 24),Z4406⟩⟩,⟨⟨⟨Z255,(R (R Z4901 u60 60) u124 124),Z255,Z255⟩,⟨(R Z1195 u88 88),Z6084,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u12 Z2246 12),Z7131,(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u64 Z3273 64)⟩,⟨⟨(R u65 Z446 65),Z5336,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,Z6288,Z1383,Z1383⟩,⟨(R u49 Z2496 49),Z7582,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3585⟩,⟨⟨(R u80 Z710 80),(R (R (R Z5574 u60 60) u107 107) u124 124),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1534 93),(R Z6616 u104 104),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2755,Z3874⟩,⟨⟨Z993,(R (R (R Z5857 u60 60) u107 107) u124 124),Z993,Z993⟩,⟨Z1948,Z6875,Z1948,Z1948⟩,(R u113 Z2928 113),(R Z4551 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4723 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1029,Z5962,Z1029,Z1029⟩,⟨Z2045,Z6921,Z2045,Z2045⟩,(R Z2996 u124 124)⟩,⟨⟨Z292,(R (R Z5162 u60 60) u124 124),Z292,Z292⟩,⟨(R u24 Z1216 24),Z6152,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u109 Z2325 109),Z7245,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3359⟩,⟨⟨(R Z511 u76 76),(R (R Z5409 u60 60) u124 124),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u12 Z1419 12),Z6426,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u49 Z2531 49),(R Z7741 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3707⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R (R Z5660 u60 60) u96 96) u124 124),(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u64 Z1619 64),Z6682,(R u64 Z1619 64),(R u64 Z1619 64)⟩,Z2783,Z4139⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,Z6008,Z1095,Z1095⟩,⟨Z2151,(R Z6984 u104 104),Z2151,Z2151⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u103 Z330 103),(R (R Z5244 u60 60) u124 124),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1304,(R Z6202 u104 104),Z1304,Z1304⟩,⟨(R u109 Z2360 109),Z7349,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3451⟩,⟨⟨(R u12 Z568 12),(R (R (R Z5461 u60 60) u96 96) u124 124),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1485 93),Z6512,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2590 49),Z3763⟩,⟨⟨Z921,(R (R (R (R Z5740 u60 60) u96 96) u107 107) u124 124),Z921,Z921⟩,⟨(R u100 (R u99 Z1848 99) 100),(R Z6740 u104 104),(R u100 (R u99 Z1848 99) 100),(R u100 (R u99 Z1848 99) 100)⟩,(R u103 Z2833 103),Z4254⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4854 u96 96),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1146,Z6061,Z1146,Z1146⟩,⟨Z2182,Z7043,Z2182,Z2182⟩,Z3228⟩,⟨⟨(R u24 Z369 24),Z5309,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1350,Z6256,Z1350,Z1350⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7517,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3498⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5518 u60 60) u124 124),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1502 29),Z6556,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2713 113),Z3821⟩,⟨⟨Z958,(R (R Z5811 u60 60) u124 124),Z958,Z958⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6801,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u64 (R u24 Z2858 24) 64),(R Z4471 u96 96)⟩⟩,⟨⟨⟨Z267,Z5075,Z267,Z267⟩,⟨(R Z1199 u88 88),Z6094,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),(R Z7149 u104 104),(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,(R u64 Z3280 64)⟩,⟨⟨Z459,(R (R Z5360 u60 60) u124 124),Z459,Z459⟩,⟨Z1392,Z6362,Z1392,Z1392⟩,⟨(R u113 Z2507 113),Z7591,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3602⟩,⟨⟨Z722,(R (R Z5584 u60 60) u124 124),Z722,Z722⟩,⟨Z1553,Z6630,Z1553,Z1553⟩,Z2763,Z3880⟩,⟨⟨Z997,(R (R (R Z5861 u60 60) u107 107) u124 124),Z997,Z997⟩,⟨Z1968,Z6887,Z1968,Z1968⟩,Z2942,Z4619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4695,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1002 24),(R (R Z5869 u60 60) u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1974 u104 104),Z6894,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R Z2967 u60 60)⟩,⟨⟨Z277,(R (R Z5099 u60 60) u124 124),Z277,Z277⟩,⟨(R u24 Z1205 24),Z6118,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u109 Z2314 109),Z7181,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3320⟩,⟨⟨Z491,(R (R (R Z5370 u60 60) u96 96) u124 124),Z491,Z491⟩,⟨Z1401,Z6382,Z1401,Z1401⟩,⟨(R u113 Z2519 113),(R Z7610 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3635⟩,⟨⟨(R u80 Z755 80),(R Z5607 u96 96),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1565 29),Z6640,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2771,(R Z4006 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4755,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1037 u88 88),Z5978,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z2055 u36 36) u39 39),Z6948,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,(R Z3023 u60 60)⟩,⟨⟨Z297,(R (R Z5184 u60 60) u124 124),Z297,Z297⟩,⟨(R u24 Z1221 24),Z6164,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u45 Z2332 45),Z7285,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3382⟩,⟨⟨(R u12 Z519 12),Z5422,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R Z1435 u60 60),Z6436,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u113 Z2553 113),(R Z7801 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3718⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5702 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,Z6713,Z1712,Z1712⟩,(R Z2810 u39 39),(R (R Z4178 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4804,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,Z6018,Z1114,Z1114⟩,⟨Z2158,(R Z6993 u104 104),Z2158,Z2158⟩,(R u64 Z3169 64)⟩,⟨⟨(R u103 Z342 103),(R (R Z5262 u96 96) u107 107),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1328,Z6212,Z1328,Z1328⟩,⟨(R u109 Z2365 109),(R Z7372 u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3458⟩,⟨⟨(R u12 Z579 12),(R (R Z5478 u60 60) u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1490 93),(R Z6537 u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2652 u36 36) u60 60),Z3795⟩,⟨⟨Z926,(R (R (R Z5747 u60 60) u96 96) u124 124),Z926,Z926⟩,⟨(R u100 Z1859 100),Z6757,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u24 Z2844 24),Z4334⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4874,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1155 24),Z6073,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2199,(R Z7099 u104 104),Z2199,Z2199⟩,(R Z3260 u128 128)⟩,⟨⟨(R u80 Z390 80),(R Z5316 u96 96),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1356,Z6272,Z1356,Z1356⟩,⟨(R u80 Z2468 80),(R Z7542 u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3545⟩,⟨⟨Z671,(R (R (R Z5539 u60 60) u96 96) u124 124),Z671,Z671⟩,⟨(R u29 Z1508 29),(R Z6602 u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2734,Z3848⟩,⟨⟨(R Z984 u115 115),(R (R Z5844 u60 60) u124 124),(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1931,(R Z6831 u104 104),Z1931,Z1931⟩,(R (R Z2889 u88 88) u104 104),(R Z4535 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4707,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1008 24),Z5879,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6906,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,Z2979⟩,⟨⟨Z285,(R (R Z5124 u60 60) u124 124),Z285,Z285⟩,⟨(R u24 Z1209 24),Z6132,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z2318 109),Z7217,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3328⟩,⟨⟨Z503,Z5389,Z503,Z503⟩,⟨Z1407,Z6408,Z1407,Z1407⟩,⟨(R u49 Z2524 49),Z7692,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3675⟩,⟨⟨Z776,(R (R Z5635 u60 60) u124 124),Z776,Z776⟩,⟨(R u93 Z1590 93),Z6660,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2775,Z4031⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4775,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1044 29),Z5989,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2115 109),Z6960,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R (R Z3049 u107 107) u115 115) u124 124)⟩,⟨⟨Z308,Z5192,Z308,Z308⟩,⟨(R u29 Z1267 29),Z6184,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2336 45),Z7314,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3401⟩,⟨⟨Z550,Z5436,Z550,Z550⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),Z6444,(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2557 113),(R Z7808 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3735⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1736 u36 36),Z6721,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u103 Z2816 103),Z4207⟩⟩,⟨⟨⟨Z141,Z4811,Z141,Z141⟩,⟨Z1138,Z6030,Z1138,Z1138⟩,⟨Z2170,(R Z7010 u104 104),Z2170,Z2170⟩,(R Z3205 u128 128)⟩,⟨⟨Z354,(R Z5267 u96 96),Z354,Z354⟩,⟨Z1342,Z6226,Z1342,Z1342⟩,⟨(R u45 Z2394 45),Z7490,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3465⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z5495 u107 107),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1494 93),Z6542,(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2667,Z3808⟩,⟨⟨Z931,(R (R (R Z5751 u60 60) u96 96) u124 124),Z931,Z931⟩,⟨Z1871,Z6772,Z1871,Z1871⟩,(R u24 Z2850 24),(R Z4379 u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4895 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1191,Z6078,Z1191,Z1191⟩,⟨(R Z2214 u35 35),Z7122,(R Z2214 u35 35),(R Z2214 u35 35)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u65 Z434 65),(R Z5329 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1368,Z6280,Z1368,Z1368⟩,⟨(R u49 Z2491 49),Z7559,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3572⟩,⟨⟨(R Z695 u16 16),(R (R Z5556 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),(R Z6610 u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2749,Z3861⟩,⟨⟨Z989,(R (R Z5850 u60 60) u124 124),Z989,Z989⟩,⟨Z1941,Z6843,Z1941,Z1941⟩,(R u49 Z2895 49),(R (R (R Z4543 u60 60) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4718,Z35,Z35⟩,⟨Z1023,Z5956,Z1023,Z1023⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6911,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,Z2991⟩,⟨⟨Z289,(R (R (R Z5145 u60 60) u96 96) u124 124),Z289,Z289⟩,⟨(R u24 Z1213 24),Z6146,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u109 Z2322 109),Z7241,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3352⟩,⟨⟨(R Z508 u76 76),(R Z5404 u107 107),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1413,(R Z6420 u104 104),Z1413,Z1413⟩,⟨(R u49 Z2528 49),(R Z7710 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3690⟩,⟨⟨(R u80 Z818 80),Z5648,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u93 Z1594 93),Z6676,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2780,Z4047⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4788 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),(R Z6000 u104 104),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2136,Z6965,Z2136,Z2136⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z323 u39 39),(R (R Z5219 u60 60) u124 124),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1292 93),Z6193,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2357 109),(R Z7345 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3433⟩,⟨⟨(R (R (R Z563 u67 67) u76 76) u107 107),(R (R Z5458 u96 96) u107 107),(R (R (R Z563 u67 67) u76 76) u107 107),(R (R (R Z563 u67 67) u76 76) u107 107)⟩,⟨(R u29 Z1476 29),(R Z6504 u104 104),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2579 49),Z7835,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3758⟩,⟨⟨Z907,(R Z5736 u96 96),Z907,Z907⟩,⟨(R Z1763 u97 97),Z6731,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u103 Z2823 103),(R (R Z4243 u60 60) u124 124)⟩⟩,⟨⟨⟨Z179,Z4831,Z179,Z179⟩,⟨(R Z1143 u88 88),Z6050,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2178,Z7025,Z2178,Z2178⟩,Z3209⟩,⟨⟨(R u24 Z363 24),(R (R Z5304 u60 60) u124 124),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1347,Z6251,Z1347,Z1347⟩,⟨(R u109 Z2411 109),Z7512,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3491⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5504,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1498 93),Z6550,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2682 49),Z3816⟩,⟨⟨Z941,(R (R Z5799 u60 60) u124 124),Z941,Z941⟩,⟨(R u109 Z1905 109),Z6795,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u64 (R u24 Z2855 24) 64),(R (R Z4410 u60 60) u124 124)⟩⟩,⟨⟨⟨Z261,(R (R Z4902 u60 60) u124 124),Z261,Z261⟩,⟨(R Z1196 u88 88),Z6086,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u12 Z2249 12),Z7134,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u64 Z3274 64)⟩,⟨⟨(R u65 Z447 65),(R (R Z5337 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1388,Z6350,Z1388,Z1388⟩,⟨(R u49 Z2499 49),Z7584,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3589⟩,⟨⟨(R u80 Z711 80),Z5577,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1535 93),(R Z6620 u104 104),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2756,Z3875⟩,⟨⟨(R u24 Z994 24),(R Z5858 u107 107),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1956,Z6876,Z1956,Z1956⟩,(R u113 Z2933 113),Z4603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4726 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1030,Z5966,Z1030,Z1030⟩,⟨Z2046,(R Z6924 u104 104),Z2046,Z2046⟩,(R Z2998 u124 124)⟩,⟨⟨Z293,Z5173,Z293,Z293⟩,⟨(R u24 Z1217 24),Z6154,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u109 Z2326 109),Z7251,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3361⟩,⟨⟨Z512,(R (R Z5412 u60 60) u124 124),Z512,Z512⟩,⟨(R u12 Z1421 12),Z6428,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u49 Z2532 49),(R Z7742 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3708⟩,⟨⟨(R (R u80 (R Z828 u76 76) 80) u96 96),(R (R Z5690 u60 60) u124 124),(R (R u80 (R Z828 u76 76) 80) u96 96),(R (R u80 (R Z828 u76 76) 80) u96 96)⟩,⟨(R u64 (R u24 Z1624 24) 64),Z6684,(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,Z2784,(R Z4147 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4795,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1096 24),Z6010,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2152,Z6985,Z2152,Z2152⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z334,(R Z5247 u96 96),Z334,Z334⟩,⟨Z1307,(R Z6204 u104 104),Z1307,Z1307⟩,⟨(R u109 Z2361 109),Z7350,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3452⟩,⟨⟨(R u12 Z569 12),(R Z5462 u96 96),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1486 93),Z6516,(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2628,Z3765⟩,⟨⟨Z922,(R (R Z5741 u96 96) u107 107),Z922,Z922⟩,⟨(R u100 (R u99 Z1852 99) 100),Z6741,(R u100 (R u99 Z1852 99) 100),(R u100 (R u99 Z1852 99) 100)⟩,(R Z2835 u115 115),Z4258⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),(R Z4855 u96 96),(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,⟨(R Z1147 u88 88),Z6062,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2183,(R Z7045 u104 104),Z2183,Z2183⟩,Z3229⟩,⟨⟨(R u24 Z372 24),(R (R Z5310 u60 60) u124 124),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1351,(R Z6262 u104 104),Z1351,Z1351⟩,⟨(R u109 Z2424 109),(R Z7523 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3500⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5535 u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),Z6558,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2714 113),Z3823⟩,⟨⟨Z959,Z5812,Z959,Z959⟩,⟨Z1924,Z6807,Z1924,Z1924⟩,(R u24 Z2859 24),(R (R Z4502 u60 60) u124 124)⟩⟩,⟨⟨⟨Z269,Z5081,Z269,Z269⟩,⟨Z1200,Z6102,Z1200,Z1200⟩,⟨(R u45 Z2299 45),Z7156,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u64 Z3284 64)⟩,⟨⟨(R u12 Z471 12),Z5361,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1394,(R Z6370 u104 104),Z1394,Z1394⟩,⟨(R u113 Z2508 113),Z7594,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3613⟩,⟨⟨Z724,(R (R Z5585 u60 60) u124 124),Z724,Z724⟩,⟨(R u29 Z1554 29),Z6632,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2764,Z3881⟩,⟨⟨Z998,(R Z5862 u107 107),Z998,Z998⟩,⟨Z1969,Z6888,Z1969,Z1969⟩,Z2946,(R (R Z4662 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24023 ok24023)
