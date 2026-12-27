import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s39743 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1693418338862694456) (lf 9002749775282748817420) (lf 90117)) (node (lf 57727112224777) (lf 1135014318951071772) (lf 16376004724) (lf 57727112224777)) (node (lf 12685058221) (lf 9372026939125384740892) (lf 12685058221) (lf 12685058221)) (node (lf 2056403) (lf 1130517865612050452) (lf 2056403) (lf 2056403))) (node (node (lf 1140924421) (lf 3391773) (lf 8707908115977032499214) (lf 1140924421)) (node (lf 130304812884133) (lf 900819985864507427) (lf 9003074066341757288518) (lf 130304812884133)) (node (lf 14430052551) (lf 8855337969871575646252) (lf 14430052551) (lf 14430052551)) (node (lf 16577798375) (lf 127555161251944) (lf 16577798375) (lf 16577798375))) (node (node (lf 1204243) (lf 3375433) (lf 1044931880640380950) (lf 1204243)) (node (lf 1482805) (lf 1144046255204073539) (lf 1482805) (lf 1482805)) (node (lf 13758980235) (lf 7527136373262611120182) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091597) (lf 1130537662458789992) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12684861581) (lf 3391869) (lf 9002902910864219226148) (lf 12684861581)) (node (lf 35737953558569) (lf 963880277192015888) (lf 35737953558569) (lf 35737953558569)) (node (lf 12470512451469747699730) (lf 828747552714588168) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986913395) (lf 7674674271766769500168) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1597579) (lf 139105000128748) (lf 101164465455116) (lf 1597579)) (node (lf 101716705222821) (lf 963862685005930536) (lf 7969930289725995352120) (lf 101716705222821)) (node (lf 1040447) (lf 7379508369780556333096) (lf 1040447) (lf 1040447)) (node (lf 1892581) (lf 1130511268676403222) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3162407) (lf 8560027921910960783380) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 918839882200670272) (lf 127557845188696) (lf 11142328850567594819598)) (node (lf 57730333745223) (lf 8855247898978539700270) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584161833) (lf 1130531062167699512) (lf 7584161833) (lf 7584161833))) (node (node (lf 10537312403) (lf 3408215) (lf 8560181045397803286550) (lf 10537312403)) (node (lf 101716973625493) (lf 783718697226534928) (lf 101716973625493) (lf 101716973625493)) (node (lf 130306155323595) (lf 9372026953419035902006) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826572574823) (lf 7231754255613330292744) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1400995) (lf 92369915805712) (lf 1107982276497424422) (lf 1400995)) (node (lf 106115288719541) (lf 6641584557038233780252) (lf 106115288719541) (lf 106115288719541)) (node (lf 16443285653) (lf 1107970729612066824) (lf 16443285653) (lf 16443285653)) (node (lf 8389566517) (lf 9076689871766028861448) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 7231799294908138962958) (lf 10000343173)) (node (lf 1400875) (lf 1080958479508570156) (lf 8560181070686570725444) (lf 1400875)) (node (lf 12953575601) (lf 8855337967672552390696) (lf 12953575601) (lf 12953575601)) (node (lf 7315726437) (lf 828752501791981604) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000834017446539126980612) (lf 3506479) (lf 8560172037099036901396) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 1080973869248479299) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 99135754527527676485861384) (lf 9371864819434403758126) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449976939) (lf 1130538759554515012) (lf 7449976939) (lf 7449976939))) (node (node (lf 118209782145171) (lf 3309923) (lf 7305658340891777351716) (lf 118209782145171)) (node (lf 65424633258007) (lf 963864884028997648) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027382927) (lf 8855355999663247949896) (lf 14027382927) (lf 14027382927)) (node (lf 140203773485231) (lf 7969660047360073564168) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6641602578041397330052) (lf 112155286855696) (lf 936849889374634040) (lf 6641602578041397330052)) (node (lf 11585104751533025017898) (lf 9371720694350722990108) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 103367511432038389123694614) (lf 891797947766325260) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800679) (lf 129751499767816) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 4764852231) (lf 3244301) (lf 792724803412082702) (lf 4764852231)) (node (lf 59926403915789) (lf 1144009973803499566) (lf 9003074065242245660740) (lf 59926403915789)) (node (lf 97926681079912863791333380) (lf 9297942734051098345516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 1130531060959739942) (lf 15906676901) (lf 15906676901))) (node (node (lf 1140973575) (lf 3408193) (lf 792723704437309462) (lf 1140973575)) (node (lf 1080961229026328744) (lf 1135019269370642508) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 128106595131529) (lf 7527172400960118521908) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 1130533262801600592) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5973155849) (lf 3457393) (lf 8560118002699601379364) (lf 5973155849)) (node (lf 135801968418967) (lf 1135006070465789968) (lf 135801968418967) (lf 135801968418967)) (node (lf 1513271052884082760) (lf 9372026971011221946454) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1657386792527921232) (lf 90169080578056) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 100617059360903) (lf 783715955829489692) (lf 972891880533196880) (lf 100617059360903)) (node (lf 9224227824150015983770) (lf 7379562406379015110684) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 5973401673) (lf 936833944174329870) (lf 5973401673) (lf 5973401673)) (node (lf 1144050111280365750) (lf 8559955859918876213260) (lf 1144050111280365750) (lf 1144050111280365750))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1040507) (lf 6789149493632830849036) (lf 77978150488493595035746308)) (node (lf 10920940896786378440712) (lf 774711505823563816) (lf 7969876246530466807864) (lf 10920940896786378440712)) (node (lf 16980091053) (lf 7379472340983537303592) (lf 16980091053) (lf 16980091053)) (node (lf 137453047988378) (lf 1130533258775068692) (lf 137453047988378) (lf 137453047988378))) (node (node (lf 79791760605864921497911300) (lf 3522845) (lf 6051207677487115059220) (lf 79791760605864921497911300)) (node (lf 8707655931444491223180) (lf 918834390481076278) (lf 8560262142076933308496) (lf 8707655931444491223180)) (node (lf 15503909063) (lf 8855355984270085161004) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 138005085290612) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 3539273) (lf 7231952421693516349462) (lf 10134659219)) (node (lf 64324987412501) (lf 756690501989793808) (lf 64324987412501) (lf 64324987412501)) (node (lf 59928820162635) (lf 7896107283534492270646) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127590573) (lf 1130534364192292972) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 157236471185422) (lf 3506557) (lf 8707836070477622345764) (lf 157236471185422)) (node (lf 3825655849) (lf 963882476215304208) (lf 3825655849) (lf 3825655849)) (node (lf 16309215443) (lf 1130512367248523272) (lf 16309215443) (lf 16309215443)) (node (lf 7718199347) (lf 7305793433487435923464) (lf 7718199347) (lf 7718199347)))) (node (node (node (lf 1089541) (lf 2089087) (lf 8707800028486463782924) (lf 1089541)) (node (lf 128105521160357) (lf 1144006675268616232) (lf 9076734934150581715000) (lf 128105521160357)) (node (lf 12819292335) (lf 9371756729744811786280) (lf 12819292335) (lf 12819292335)) (node (lf 1876131) (lf 1130531059885998102) (lf 1876131) (lf 1876131))) (node (node (lf 7453250302387237781643) (lf 3309863) (lf 882802293920530452) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 1080969474624847936) (lf 134154915053656) (lf 97318524477583)) (node (lf 57729796874309) (lf 9371765740242601426990) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404873) (lf 1130537659237564472) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12147990677) (lf 3539287) (lf 9076734915458884042774) (lf 12147990677)) (node (lf 6936804533563976614036) (lf 900812289282998288) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 114912724033677) (lf 9298059838636526469184) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503521126143666995246) (lf 76974940848136) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 24741763391493) (lf 95660598910992) (lf 8707691956389057855526) (lf 24741763391493)) (node (lf 864792845495992488) (lf 7895963154052764991516) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 134154513055892) (lf 698136016963354636) (lf 134154513055892) (lf 134154513055892)) (node (lf 16980549875) (lf 8707800026287440527368) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 11074117765) (lf 3326211) (lf 8559964868217642598414) (lf 11074117765)) (node (lf 7181033515) (lf 810743601377476654) (lf 7969930296323065118788) (lf 7181033515)) (node (lf 869299194305118384) (lf 8855355982071061905448) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852630117) (lf 1130537657895387172) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293049477) (lf 3375413) (lf 108861583835156) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 1135017070347386952) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 110514274869385) (lf 9298239972726016966702) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 972886381565771846) (lf 15906726091) (lf 15906726091))) (node (node (lf 117659959222418) (lf 3309929) (lf 91270471270436) (lf 117659959222418)) (node (lf 93696104703966975552176150) (lf 864786790262095888) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16040681615) (lf 9298122893429356281928) (lf 16040681615) (lf 16040681615)) (node (lf 16040911023) (lf 6789077433839769534472) (lf 16040911023) (lf 16040911023))) (node (node (lf 8412526040113556504708) (lf 117653516083216) (lf 1098979475960266808) (lf 8412526040113556504708)) (node (lf 1548443) (lf 7895990175650529263644) (lf 1548443) (lf 1548443)) (node (lf 119311441649815) (lf 972862741059141644) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975260759) (lf 5534662810227242549260) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 9597689991) (lf 3375377) (lf 1098975075632054286) (lf 9597689991)) (node (lf 11068532865973856059404) (lf 900818886352863267) (lf 135253084520516) (lf 11068532865973856059404)) (node (lf 125907840344261) (lf 8855247897879028072492) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 1130538757541249062) (lf 1892455) (lf 1892455))) (node (node (lf 9961448974183116652550) (lf 3522881) (lf 7969732112650693017622) (lf 9961448974183116652550)) (node (lf 1466419) (lf 1080981565829988387) (lf 1466419) (lf 1466419)) (node (lf 128107668906121) (lf 9371846808334429126708) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792233005) (lf 13959913552) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1261056277933637640) (lf 3277173) (lf 9076626836764408348708) (lf 1261056277933637640)) (node (lf 135801968320663) (lf 918834384642424848) (lf 135801968320663) (lf 135801968320663)) (node (lf 14027432137) (lf 1130480481410842632) (lf 14027432137) (lf 14027432137)) (node (lf 132507192074417) (lf 8560036922513145774088) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8486285992611741450374) (lf 900809546141335580) (lf 1098992670099800144) (lf 8486285992611741450374)) (node (lf 4362575901) (lf 7896107269240841109532) (lf 4362575901) (lf 4362575901)) (node (lf 14564384969) (lf 16845488142) (lf 14564384969) (lf 14564384969)) (node (lf 9372058511608756486326) (lf 7231799293808627335180) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1335429) (lf 2056435) (lf 1098975075497836556) (lf 1335429)) (node (lf 92919941079177) (lf 864783498371137576) (lf 9076680890955053170744) (lf 92919941079177)) (node (lf 4362592303) (lf 7379481348182792060968) (lf 4362592303) (lf 4362592303)) (node (lf 8523604055) (lf 16845537300) (lf 8523604055) (lf 8523604055))) (node (node (lf 109960357789828) (lf 3473695) (lf 7969669061156398088212) (lf 109960357789828)) (node (lf 1433647) (lf 1080963977066709046) (lf 9003056057440805912656) (lf 1433647)) (node (lf 1646665) (lf 9298122878036193493036) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 1130511270958104632) (lf 15503777959) (lf 15503777959))) (node (node (lf 7748434236364146507923) (lf 3457357) (lf 8560117995003019984918) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 864776894657298448) (lf 64324987297813) (lf 64324987297813)) (node (lf 59928551661581) (lf 7896125297933001785398) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167084) (lf 1130538762373087342) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1581213) (lf 3408255) (lf 8707908128071660404772) (lf 1581213)) (node (lf 4362543157) (lf 1080981565829988368) (lf 4362543157) (lf 4362543157)) (node (lf 16443449555) (lf 1130522262853320712) (lf 16443449555) (lf 16443449555)) (node (lf 16577880275) (lf 8707745983091911983112) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4630585349) (lf 140204310388927) (lf 129751768203276) (lf 4630585349)) (node (lf 128104984289417) (lf 810742501865848876) (lf 9076770962947600744504) (lf 128104984289417)) (node (lf 1581121) (lf 7896026211044618059816) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 1107970730551590934) (lf 1892515) (lf 1892515))) (node (node (lf 42332338626565) (lf 3457321) (lf 1044931880506163220) (lf 42332338626565)) (node (lf 131403519221903) (lf 1144019869408149568) (lf 129757942218856) (lf 131403519221903)) (node (lf 57729259970569) (lf 7527172397661583638574) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474212521) (lf 16845832248) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 188435) (lf 3473755) (lf 118757322850326) (lf 188435)) (node (lf 9002857884217955877012) (lf 1134999473395925008) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 936861435992506508) (lf 9371864829330008408128) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507192090799) (lf 792711608869699592) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 88255274378863047984037892) (lf 100066497314832) (lf 8781587019075087368230) (lf 88255274378863047984037892)) (node (lf 105565532881064) (lf 6641602571436743295004) (lf 105565532881064) (lf 105565532881064)) (node (lf 48934106488855) (lf 738675560435449868) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664461493) (lf 8560262102494514708488) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 6789140487533087719438) (lf 13221798021)) (node (lf 15772000427) (lf 900815593925050414) (lf 114362363281476) (lf 15772000427)) (node (lf 680003) (lf 9298122875837170237480) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 138000521805862) (lf 7852564517) (lf 7852564517))) (node (node (lf 774704907278172292) (lf 3359031) (lf 8560262109091584475156) (lf 774704907278172292)) (node (lf 106114751783081) (lf 963882476215304227) (lf 106114751783081) (lf 106114751783081)) (node (lf 128107668906183) (lf 7379517383576880857140) (lf 128107668906183) (lf 128107668906183)) (node (lf 1941613) (lf 1130534361642156102) (lf 1941613) (lf 1941613))) (node (node (lf 3825393685) (lf 3162479) (lf 972874287541846052) (lf 3825393685)) (node (lf 105015777091751) (lf 1080959575597105168) (lf 105015777091751) (lf 105015777091751)) (node (lf 130855844003982) (lf 9372081006510169096264) (lf 130855844003982) (lf 130855844003982)) (node (lf 62129856946281) (lf 7969669054559328321544) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88859811120685952419553314) (lf 138549404860432) (lf 936856486444400708) (lf 88859811120685952419553314)) (node (lf 1564827) (lf 7379508363183486566428) (lf 1564827) (lf 1564827)) (node (lf 135804116066455) (lf 1130533258238197772) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421719) (lf 7231763265011608305676) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 10134610055) (lf 3522833) (lf 9002839848374808018958) (lf 10134610055)) (node (lf 95119232770189) (lf 963869287243235380) (lf 9002947965552190685254) (lf 95119232770189)) (node (lf 13758931077) (lf 7896026213243641315372) (lf 13758931077) (lf 13758931077)) (node (lf 7047274535) (lf 138001058758712) (lf 7047274535) (lf 7047274535))) (node (node (lf 9346855575561) (lf 3227973) (lf 9076536757075279380502) (lf 9346855575561)) (node (lf 92487031301390908245950482) (lf 1135024764781297750) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8560262138234951729288) (lf 9371864822732938641460) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507057873101) (lf 1130533263338471512) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1269899) (lf 3408249) (lf 8560172045895129923620) (lf 1269899)) (node (lf 9076626847213796245654) (lf 1144014369366392848) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16174948553) (lf 1130484879457419272) (lf 16174948553) (lf 16174948553)) (node (lf 132507057660081) (lf 828759097586679816) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 31338833174565) (lf 918820090991370268) (lf 14496956504) (lf 31338833174565)) (node (lf 8389107765) (lf 7896125283639350624284) (lf 8389107765) (lf 8389107765)) (node (lf 761939) (lf 747682760227078164) (lf 761939) (lf 761939)) (node (lf 7986815065) (lf 6125057699778824273932) (lf 7986815065) (lf 7986815065))))) (node (node (node (node (lf 1335431) (lf 14020088513050675347516) (lf 7674674273965792755724) (lf 1335431)) (node (lf 128104984289447) (lf 918826688060915747) (lf 8560181064089500958776) (lf 128104984289447)) (node (lf 516151) (lf 9297942731852075089960) (lf 516151) (lf 516151)) (node (lf 1769680) (lf 96767426347030) (lf 1769680) (lf 1769680))) (node (node (lf 109962438189188) (lf 3195173) (lf 6789140490831622602772) (lf 109962438189188)) (node (lf 11142112669538808283150) (lf 900825489529700416) (lf 9003074071839315427408) (lf 11142112669538808283150)) (node (lf 40136939708425) (lf 9372080991117006307372) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161893) (lf 1130517868027969592) (lf 7584161893) (lf 7584161893))) (node (node (lf 3557007381) (lf 3211601) (lf 7674728322658879438870) (lf 3557007381)) (node (lf 93091568025198314593222676) (lf 1080949679992307728) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100344827939109294114947084) (lf 8855401025763917086774) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007367613317292) (lf 16846323828) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 352291) (lf 3539327) (lf 134151425392676) (lf 352291)) (node (lf 4362543145) (lf 1144046255204073488) (lf 4362543145) (lf 4362543145)) (node (lf 16443400341) (lf 1071941932593037320) (lf 16443400341) (lf 16443400341)) (node (lf 2007157) (lf 7674737322161552801800) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483200005) (lf 140204511707326) (lf 6051207674188580175886) (lf 2483200005)) (node (lf 8560081976655523119240) (lf 918828892922937388) (lf 130854232637496) (lf 8560081976655523119240)) (node (lf 175926223028284) (lf 7896071247040891846696) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990851) (lf 16845553686) (lf 1990851) (lf 1990851))) (node (node (lf 42333143932933) (lf 3391789) (lf 7969822183543728963604) (lf 42333143932933)) (node (lf 131404458746023) (lf 963880277192015907) (lf 134156257230956) (lf 131404458746023)) (node (lf 57730333745161) (lf 9371846805035894243374) (lf 57730333745161) (lf 57730333745161)) (node (lf 8855486620552901755048) (lf 1130522266879852612) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5838921751) (lf 3162467) (lf 135249997512726) (lf 5838921751)) (node (lf 31339772698647) (lf 819749693805658128) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027415751) (lf 9298239982621621616704) (lf 14027415751) (lf 14027415751)) (node (lf 17114734831) (lf 5534689829625983565832) (lf 17114734831) (lf 17114734831))) (node (node (lf 125905692598437) (lf 109955994902544) (lf 127554489745446) (lf 125905692598437)) (node (lf 1007677) (lf 7527046286976412385308) (lf 1007677) (lf 1007677)) (node (lf 103366625961301253300994070) (lf 828747552983023628) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023543) (lf 8707908112678497615880) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617319431) (lf 3211529) (lf 8560027918612425900046) (lf 2617319431)) (node (lf 1417261) (lf 963865983540813870) (lf 118760409858116) (lf 1417261)) (node (lf 1728707) (lf 7379481350381815316524) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 1130512369261789222) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828892453707908) (lf 3391803) (lf 127553281785876) (lf 918828892453707908)) (node (lf 132503030833321) (lf 1080976068271767619) (lf 132503030833321) (lf 132503030833321)) (node (lf 128107132035269) (lf 7379562419573154644020) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792478765) (lf 16845946950) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5973155863) (lf 3309935) (lf 11812503588) (lf 5973155863)) (node (lf 135802102669479) (lf 900818886352863248) (lf 135802102669479) (lf 135802102669479)) (node (lf 62127843418185) (lf 9298239989218691383372) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792662171752) (lf 792723703497785352) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 100617059377319) (lf 139646432993296) (lf 936857585956028486) (lf 100617059377319)) (node (lf 2056371) (lf 7379517370382741323804) (lf 2056371) (lf 2056371)) (node (lf 1108004270018969750) (lf 16845471756) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 140204310323383) (lf 78074720927756) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13355901063) (lf 3408153) (lf 7674737325460087685134) (lf 13355901063)) (node (lf 97318390243469) (lf 1135006073083625524) (lf 9002983994349209714758) (lf 97318390243469)) (node (lf 12027664485213765386246) (lf 7896071249239915102252) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798663) (lf 114361021718608) (lf 7986798663) (lf 7986798663))) (node (node (lf 1224988445433233416) (lf 3211591) (lf 91269531746326) (lf 1224988445433233416)) (node (lf 12282388627) (lf 1144031961552699459) (lf 12282388627) (lf 12282388627)) (node (lf 7181279307) (lf 9298239976024551850036) (lf 7181279307) (lf 7181279307)) (node (lf 130307900154029) (lf 14496784472) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1279072875734867988) (lf 3539321) (lf 7969885242734605287460) (lf 1279072875734867988)) (node (lf 35737953558581) (lf 1080969471201902608) (lf 35737953558581) (lf 35737953558581)) (node (lf 16174948557) (lf 1130493675550572552) (lf 16174948557) (lf 16174948557)) (node (lf 8892402629997261095088) (lf 1044931879700856840) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 57728185999399) (lf 963856087936163868) (lf 1071986465498316908) (lf 57728185999399)) (node (lf 12953559221) (lf 8855401011470265925660) (lf 12953559221) (lf 12953559221)) (node (lf 778315) (lf 828747553519894548) (lf 778315) (lf 778315)) (node (lf 7852597305) (lf 7305649320498383061004) (lf 7852597305) (lf 7852597305)))))) (node (node (node (node (node (lf 155653) (lf 1693418338057388088) (lf 9076536751577721241612) (lf 155653)) (node (lf 57728185999369) (lf 1144003926019784732) (lf 16510222454) (lf 57728185999369)) (node (lf 12685058205) (lf 6420241649148895789096) (lf 12685058205) (lf 12685058205)) (node (lf 1728667) (lf 1130522263658627092) (lf 1728667) (lf 1728667))) (node (node (lf 2751602697) (lf 3440925) (lf 127552879132686) (lf 2751602697)) (node (lf 130303739076749) (lf 900819991971561526) (lf 129755660517446) (lf 130303739076749)) (node (lf 15503794375) (lf 9298059827641410191404) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 138004279984232) (lf 15638257863) (lf 15638257863))) (node (node (lf 1543675923) (lf 3408201) (lf 1098975076168925206) (lf 1543675923)) (node (lf 31339638579237) (lf 1144052854756982908) (lf 31339638579237) (lf 31339638579237)) (node (lf 1925323) (lf 7896071254737473241142) (lf 1925323) (lf 1925323)) (node (lf 139104396091565) (lf 1130538761970434152) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 846763051944411276) (lf 3416479) (lf 108862657576996) (lf 846763051944411276)) (node (lf 4362543159) (lf 1080973869248479248) (lf 4362543159) (lf 4362543159)) (node (lf 1761491) (lf 1130504670667014152) (lf 1761491) (lf 1761491)) (node (lf 7852679219) (lf 7969822176946659196936) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1335443) (lf 139105000128700) (lf 107761535320076) (lf 1335443)) (node (lf 97318121808009) (lf 963877533915988008) (lf 8560226100085774745656) (lf 97318121808009)) (node (lf 12953575607) (lf 7527082322370501181480) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 1130512368188047382) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 3211559) (lf 8707601874500905631764) (lf 13624254603)) (node (lf 97318524510375) (lf 963875879145439267) (lf 9003074076237361938520) (lf 97318524510375)) (node (lf 48933166964745) (lf 7379517380278345973806) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129453998121) (lf 1130533261190987832) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12147925139) (lf 3424599) (lf 108861718052886) (lf 12147925139)) (node (lf 134702591025317) (lf 810740295393411088) (lf 134702591025317) (lf 134702591025317)) (node (lf 130305886871749) (lf 7527172407557188288576) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856897071) (lf 7674476113383164837896) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1466531) (lf 94568939094032) (lf 11812519974) (lf 1466531)) (node (lf 101717107974313) (lf 6715371533333206204444) (lf 101717107974313) (lf 101717107974313)) (node (lf 134154915823812) (lf 1130538755527983112) (lf 134154915823812) (lf 134154915823812)) (node (lf 7852564533) (lf 108860778528776) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 11074084997) (lf 3227907) (lf 7305586271203111387150) (lf 11074084997)) (node (lf 3154485291) (lf 1135001675037114412) (lf 9002902928456405270596) (lf 3154485291)) (node (lf 12953559225) (lf 9298059825442386935848) (lf 12953559225) (lf 12953559225)) (node (lf 7852597349) (lf 1130504672546062372) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049483) (lf 3277107) (lf 107762072190996) (lf 95118293049483)) (node (lf 8781442908838841073806) (lf 1080973874818842696) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912455614661) (lf 8855401021365870575662) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449960491) (lf 13154607172) (lf 7449960491) (lf 7449960491))) (node (node (lf 118209782145159) (lf 3342691) (lf 7969741127546529169444) (lf 118209782145159)) (node (lf 65424633159703) (lf 1080958476085461008) (lf 65424633159703) (lf 65424633159703)) (node (lf 16040730767) (lf 9298077857433082495048) (lf 16040730767) (lf 16040730767)) (node (lf 16040943791) (lf 8559955857719852957704) (lf 16040943791) (lf 16040943791))) (node (node (lf 8412526040113757855906) (lf 112163272884240) (lf 972878686393663544) (lf 8412526040113757855906)) (node (lf 1564861) (lf 7084333436405832597532) (lf 1564861) (lf 1564861)) (node (lf 119311441748167) (lf 1130512367516958732) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800663) (lf 130851011411976) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 2617434119) (lf 3162383) (lf 91268994875406) (lf 2617434119)) (node (lf 11068316684945203691532) (lf 1144009971319988270) (lf 129755526299716) (lf 11068316684945203691532)) (node (lf 11953940559313576148996) (lf 9371729710346070769708) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547845) (lf 1130533259983028262) (lf 16443547845) (lf 16443547845))) (node (node (lf 3154255887) (lf 3440961) (lf 6789140491931134230550) (lf 3154255887)) (node (lf 1080969475564880044) (lf 1144026466477916236) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 128107668971721) (lf 7896107282434980642868) (lf 128107668971721) (lf 128107668971721)) (node (lf 68726792429645) (lf 1130534362313244752) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1261038683465875464) (lf 3482023) (lf 8707691955289546227748) (lf 1261038683465875464)) (node (lf 105015642742935) (lf 1144013269854748688) (lf 105015642742935) (lf 105015642742935)) (node (lf 1513254010118275088) (lf 9372081014206750490710) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 132507192107241) (lf 792724803009429512) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 127005875364007) (lf 783712101566103580) (lf 1044949474571255888) (lf 127005875364007)) (node (lf 1548349) (lf 7896071240443822080028) (lf 1548349) (lf 1548349)) (node (lf 729175) (lf 1130531059349127182) (lf 729175) (lf 729175)) (node (lf 1144050111280234678) (lf 6051207673089068548108) (lf 1144050111280234678) (lf 1144050111280234678))))) (node (node (node (node (lf 1106053) (lf 1007723) (lf 828759097855115276) (lf 1106053)) (node (lf 10920940896786378424328) (lf 783718705078321192) (lf 8560172056890246201400) (lf 10920940896786378424328)) (node (lf 16980091037) (lf 7527046293573482151976) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 1130537656821645332) (lf 8389369933) (lf 8389369933))) (node (node (lf 110512261111943) (lf 3359007) (lf 6789077440436839301140) (lf 110512261111943)) (node (lf 8707709976289488486540) (lf 963870386754863158) (lf 8707836094666878156880) (lf 8707709976289488486540)) (node (lf 14430036103) (lf 9298077842039919706156) (lf 14430036103) (lf 14430036103)) (node (lf 16040911015) (lf 138005219508342) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 3244363) (lf 7305739397988488773654) (lf 12013707411)) (node (lf 31339638464533) (lf 774704900767711248) (lf 31339638464533) (lf 31339638464533)) (node (lf 59928820162629) (lf 8855337975369133785142) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 1130537662727225452) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 157236471513110) (lf 3539325) (lf 8781623046772594769956) (lf 157236471513110)) (node (lf 466999) (lf 1080976068271767568) (lf 466999) (lf 466999)) (node (lf 14430134419) (lf 936833943771676680) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 7674728314962298044424) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 872488965) (lf 14093884496544902529086) (lf 114358605185036) (lf 872488965)) (node (lf 128104447385737) (lf 1144006672785104936) (lf 114361557975096) (lf 128104447385737)) (node (lf 17114325175) (lf 7084369471799921393704) (lf 17114325175) (lf 17114325175)) (node (lf 1925351) (lf 1130533258909286422) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 3326247) (lf 891809493175287828) (lf 1155085)) (node (lf 131403519221927) (lf 1080969471201927232) (lf 135254426697816) (lf 131403519221927)) (node (lf 44535120437257) (lf 7379562416274619760686) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404841) (lf 1130538758749208632) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12147925125) (lf 3359067) (lf 114359276273686) (lf 12147925125)) (node (lf 9002857885867424759972) (lf 918826688060915728) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 130306155323533) (lf 9371846814931498893376) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503584177088541540398) (lf 5534662808028219293704) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 55528894341157) (lf 95668450738192) (lf 101166210285606) (lf 55528894341157)) (node (lf 105565532897460) (lf 8855193845887406506012) (lf 105565532897460) (lf 105565532897460)) (node (lf 134154915709076) (lf 1130481581190922252) (lf 134154915709076) (lf 134154915709076)) (node (lf 139104664576181) (lf 9002947931467330224136) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 82472901722126) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 810743594935025710) (lf 8560226106682844512324) (lf 90068884478223274941366282)) (node (lf 565315) (lf 9298077839840896450600) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 11007123492) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479093893) (lf 3391797) (lf 8560226080294565445652) (lf 112710479093893)) (node (lf 97318524526761) (lf 1144024267454660680) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311039013063) (lf 9372026949020989390894) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906726059) (lf 1130522267014070342) (lf 15906726059) (lf 15906726059))) (node (node (lf 963870385950048390) (lf 3359083) (lf 828759099465728036) (lf 963870385950048390)) (node (lf 93696104730989123407757334) (lf 900815587817930768) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16040648847) (lf 9371909869724328706120) (lf 16040648847) (lf 16040648847)) (node (lf 17114718383) (lf 7231799291609604079624) (lf 17114718383) (lf 17114718383))) (node (node (lf 1368103) (lf 131952334995472) (lf 1107986675215024184) (lf 1368103)) (node (lf 2056381) (lf 8855220867485170778140) (lf 2056381) (lf 2056381)) (node (lf 135804250415255) (lf 1130522263121756172) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975260727) (lf 6051171644292049518604) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 10134560903) (lf 3408145) (lf 1107982274886811662) (lf 10134560903)) (node (lf 11068532865973856010252) (lf 900818892459933748) (lf 7969930297422576746566) (lf 11068532865973856010252)) (node (lf 112713432342661) (lf 9297969755648862617644) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449944167) (lf 11141341222) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745222795) (lf 3547567) (lf 8560027923010472411158) (lf 11745222795)) (node (lf 3691421747) (lf 1080981569252753494) (lf 3691421747) (lf 3691421747)) (node (lf 8560262142083443769540) (lf 7896125296833490157620) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 110016824881924623630630988) (lf 16846028880) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1261056277933621256) (lf 3252619) (lf 101166076067876) (lf 1261056277933621256)) (node (lf 7010591510958326464662) (lf 963870381587218448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1712333) (lf 698136016694919176) (lf 1712333) (lf 1712333)) (node (lf 132507191877809) (lf 8707610875103090622472) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8486322021408760414342) (lf 900805692213452828) (lf 1107999869354557520) (lf 8486322021408760414342)) (node (lf 8389140541) (lf 8855337961075482624028) (lf 8389140541) (lf 8389140541)) (node (lf 14564384969) (lf 1130485979774369812) (lf 14564384969) (lf 14564384969)) (node (lf 7986913385) (lf 7305586270103599759372) (lf 7986913385) (lf 7986913385))))) (node (node (node (node (lf 1597573) (lf 2056427) (lf 1107982274752593932) (lf 1597573)) (node (lf 128104447402149) (lf 900812289282998307) (lf 107764488110136) (lf 128104447402149)) (node (lf 532543) (lf 7527055300772736909352) (lf 532543) (lf 532543)) (node (lf 778327) (lf 738675561106538518) (lf 778327) (lf 778327))) (node (node (lf 900812293645844612) (lf 3490079) (lf 8559964871516177481748) (lf 900812293645844612)) (node (lf 25841409253391) (lf 1135007172595253302) (lf 9076843033735778336848) (lf 25841409253391)) (node (lf 44535120453701) (lf 9371909854331165917228) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 891813891691561016) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1220629) (lf 3490125) (lf 9076626829067826954262) (lf 1220629)) (node (lf 93089501971846011145191444) (lf 900805692213133328) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100344827939109294114947140) (lf 8855355989767643299894) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8855504637150434525356) (lf 16846274670) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1573020) (lf 3441023) (lf 9076843009546522525732) (lf 1573020)) (node (lf 3825639465) (lf 1135024762163740688) (lf 3825639465) (lf 3825639465)) (node (lf 14564352149) (lf 1044920334828765192) (lf 14564352149) (lf 14564352149)) (node (lf 16577880243) (lf 9002893888271801679880) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1409392645) (lf 140204511772910) (lf 135249326424076) (lf 1409392645)) (node (lf 128105521160329) (lf 819749701120606252) (lf 118759604551736) (lf 128105521160329)) (node (lf 1441187619047702584) (lf 8855256902879259574312) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 1130538756467507222) (lf 1990891) (lf 1990891))) (node (node (lf 24740957921293) (lf 3195179) (lf 1098975076034707476) (lf 24740957921293)) (node (lf 131403384971431) (lf 1144019866924638272) (lf 134155988795496) (lf 131403384971431)) (node (lf 57730333810761) (lf 7896107279136445759534) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789159081) (lf 1130512371275055172) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 188423) (lf 3539291) (lf 127553416003606) (lf 188423)) (node (lf 9002857885867424645268) (lf 1144006672784883728) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1062963875027697804) (lf 8855401031261475225664) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 140203907735783) (lf 6789041405042750504968) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 88255274414891845003001860) (lf 100060054863888) (lf 118758396592166) (lf 88255274414891845003001860)) (node (lf 516157) (lf 6715389547731715719196) (lf 516157) (lf 516157)) (node (lf 65426915254295) (lf 1130493675819008012) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980549813) (lf 8707836055084459556872) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1105927) (lf 3547567) (lf 7231862345302922264590) (lf 1105927)) (node (lf 11745452171) (lf 918829992434565166) (lf 8560262135479863541828) (lf 11745452171)) (node (lf 1614019) (lf 9371909852132142661672) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 828753601303609382) (lf 6778560549) (lf 6778560549))) (node (node (lf 918820095354028164) (lf 3408183) (lf 118757188632596) (lf 918820095354028164)) (node (lf 132503030849705) (lf 963882481382768716) (lf 132503030849705) (lf 132503030849705)) (node (lf 119310502125705) (lf 7527091336166825705524) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930667) (lf 1130537660177088582) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5972877333) (lf 3211631) (lf 1044931881579905060) (lf 5972877333)) (node (lf 105015777091735) (lf 1135002771930857488) (lf 105015777091735) (lf 105015777091735)) (node (lf 130855843971214) (lf 8855401037858544992332) (lf 130855843971214) (lf 130855843971214)) (node (lf 62129856946257) (lf 8559964864919107715080) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 88859811084653856798556166) (lf 138546787147792) (lf 972885283463430212) (lf 88859811084653856798556166)) (node (lf 2056383) (lf 7527082315773431414812) (lf 2056383) (lf 2056383)) (node (lf 1108004270019068102) (lf 1130537656284774412) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 140204310421687) (lf 7674485122781442850828) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 11208351879) (lf 3178773) (lf 101164599672846) (lf 11208351879)) (node (lf 130303739125925) (lf 963877534721294388) (lf 9076734941847163109446) (lf 130303739125925)) (node (lf 8412634141899923931268) (lf 8855256905078282829868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986864231) (lf 138001864065092) (lf 7986864231) (lf 7986864231))) (node (node (lf 44531361898509) (lf 3293509) (lf 90170020102166) (lf 44531361898509)) (node (lf 12282405043) (lf 1135024762163740739) (lf 12282405043) (lf 12282405043)) (node (lf 8560262142083443769480) (lf 8855401024664405458996) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507057873069) (lf 1130534362850115672) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1286173) (lf 3424633) (lf 9002893903664964468772) (lf 1286173)) (node (lf 9076653869361651826838) (lf 900825483422728208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1974481) (lf 698140414741495816) (lf 1974481) (lf 1974481)) (node (lf 132506789224625) (lf 882802293115224072) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 22542605918217) (lf 918841536836894748) (lf 1062977067220303976) (lf 22542605918217)) (node (lf 4094009373) (lf 8855355975473992138780) (lf 4094009373) (lf 4094009373)) (node (lf 761931) (lf 1130494775867523092) (lf 761931) (lf 761931)) (node (lf 7986815033) (lf 792723703766220812) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 1597575) (lf 14020088513050675216444) (lf 7969822179145682452492) (lf 1597575)) (node (lf 101716168335497) (lf 918826693899681832) (lf 9002902921859335503928) (lf 101716168335497)) (node (lf 8523341879) (lf 9371729708147047514152) (lf 8523341879) (lf 8523341879)) (node (lf 843877) (lf 138000521674774) (lf 843877) (lf 843877))) (node (node (lf 1006739467) (lf 3227941) (lf 7231862348601457147924) (lf 1006739467)) (node (lf 11142328850567594852390) (lf 900825483422752832) (lf 129756331606096) (lf 11142328850567594852390)) (node (lf 48933703852103) (lf 7379508373079091216430) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047258185) (lf 972878684984377400) (lf 7047258185) (lf 7047258185))) (node (node (lf 29139004465157) (lf 3244369) (lf 8560172038198548529174) (lf 29139004465157)) (node (lf 101716973740197) (lf 1134992876326060048) (lf 101716973740197) (lf 101716973740197)) (node (lf 100344827939107644646129676) (lf 9298122883533751631926) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 16846340214) (lf 1957999) (lf 1957999))) (node (node (lf 417827) (lf 89620666875920) (lf 828759099599945766) (lf 417827)) (node (lf 4362543145) (lf 1144052852273938448) (lf 4362543145) (lf 4362543145)) (node (lf 16443449541) (lf 1130534357481406472) (lf 16443449541) (lf 16443449541)) (node (lf 8389566579) (lf 7969885227341442498568) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 4630683653) (lf 3162371) (lf 6124994650483552600078) (lf 4630683653)) (node (lf 8560118005452542083208) (lf 963864884028997667) (lf 134152767569976) (lf 8560118005452542083208)) (node (lf 175926223028280) (lf 8855301938875533361192) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990819) (lf 747687708499165220) (lf 1990819) (lf 1990819))) (node (node (lf 42334217674757) (lf 3457325) (lf 8560117993903508357140) (lf 42334217674757)) (node (lf 131403384938639) (lf 963880282359513160) (lf 135255768875116) (lf 131403384938639)) (node (lf 99135754527527676485877828) (lf 7896125293534955274286) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1049465172316979368) (lf 1130531062973005892) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5838659603) (lf 3195235) (lf 792724804888477732) (lf 5838659603)) (node (lf 65424767508519) (lf 864785690750451728) (lf 65424767508519) (lf 65424767508519)) (node (lf 16040730827) (lf 9372026958916594040896) (lf 16040730827) (lf 16040730827)) (node (lf 140203907735727) (lf 6789068426640514777096) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 125906229469349) (lf 109955995164688) (lf 129753513033766) (lf 125906229469349)) (node (lf 516147) (lf 7895981168451274506268) (lf 516147) (lf 516147)) (node (lf 103367511432038939215151126) (lf 1130504670935449612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800691) (lf 9003056017858387312648) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 4764803079) (lf 3293449) (lf 9002749776382260445198) (lf 4764803079)) (node (lf 24741897609229) (lf 1080959579020197934) (lf 8707908145663846449220) (lf 24741897609229)) (node (lf 1613893) (lf 7527055302971760164908) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 972868789379727398) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 3522875) (lf 134150351650836) (lf 1171471)) (node (lf 132504104607917) (lf 1080976073842098252) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912455598217) (lf 7896071253637961613364) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722662989) (lf 1130522267685158992) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 3825377289) (lf 3342703) (lf 7231952429390097743908) (lf 3825377289)) (node (lf 135802102669463) (lf 918833285130780688) (lf 135802102669463) (lf 135802102669463)) (node (lf 44535388905489) (lf 9372026965513663807564) (lf 44535388905489) (lf 44535388905489)) (node (lf 13577312605488510992464) (lf 6789140484234552836104) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 96218610196615) (lf 756694358065217564) (lf 972886382975057990) (lf 96218610196615)) (node (lf 1400987) (lf 7527091322972686172188) (lf 1400987) (lf 1400987)) (node (lf 1108003719927611542) (lf 1130494775464869902) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310192311) (lf 6051198665889813790732) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13356032135) (lf 3424537) (lf 8707800029585975410702) (lf 13356032135)) (node (lf 130304007577765) (lf 1144013272338382900) (lf 118760544075846) (lf 130304007577765)) (node (lf 12027736542807803314182) (lf 8855301941074556616748) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798631) (lf 138002669371472) (lf 7986798631) (lf 7986798631))) (node (node (lf 1225023080250851340) (lf 3227975) (lf 828759098526203926) (lf 1225023080250851340)) (node (lf 16308953267) (lf 1135039058432458864) (lf 16308953267) (lf 16308953267)) (node (lf 12175328511995280900106) (lf 9372026952319524274228) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139104396091621) (lf 16846094424) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1279072875734867980) (lf 3187075) (lf 8560181053094384680996) (lf 1279072875734867980)) (node (lf 31339772813353) (lf 1135012667535654928) (lf 31339772813353) (lf 31339772813353)) (node (lf 16174948553) (lf 747682759421771784) (lf 16174948553) (lf 16174948553)) (node (lf 1085498367919390896) (lf 11812274184) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 57727112241161) (lf 1080949679992627228) (lf 15839133804) (lf 57727112241161)) (node (lf 12953559213) (lf 9298122869240100470812) (lf 12953559213) (lf 12953559213)) (node (lf 1007711) (lf 1130504671472320532) (lf 1007711) (lf 1007711)) (node (lf 7852466233) (lf 7969732107153134878732) (lf 7852466233) (lf 7852466233)))))) (node (node (node (node (node (lf 548871) (lf 1693417238545760312) (lf 90169349013516) (lf 548871)) (node (lf 10920724715757726105608) (lf 1144000075715338268) (lf 7305793459875714990136) (lf 10920724715757726105608)) (node (lf 16980091061) (lf 6641602578033813061672) (lf 16980091061) (lf 16980091061)) (node (lf 2056395) (lf 1044920335634071572) (lf 2056395) (lf 2056395))) (node (node (lf 4899086345) (lf 3473693) (lf 129751902421006) (lf 4899086345)) (node (lf 6936768500368374268044) (lf 900819985864613942) (lf 134153707094086) (lf 6936768500368374268044)) (node (lf 13490512007) (lf 9371846803936382615596) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 138004548419692) (lf 15638257831) (lf 15638257831))) (node (node (lf 5570207763) (lf 3424585) (lf 1107982275423682582) (lf 5570207763)) (node (lf 29140480991253) (lf 1144052852273938499) (lf 29140480991253) (lf 29140480991253)) (node (lf 1663115) (lf 8855301946572114755638) (lf 1663115) (lf 1663115)) (node (lf 132507057627309) (lf 15570526312) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 6375530511) (lf 3441021) (lf 114360215797796) (lf 6375530511)) (node (lf 4362543159) (lf 1135017065582231568) (lf 4362543159) (lf 4362543159)) (node (lf 1990867) (lf 1130511267736879112) (lf 1990867) (lf 1990867)) (node (lf 7986896979) (lf 8560117987306438590472) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 1597587) (lf 139105000063164) (lf 108861046964236) (lf 1597587)) (node (lf 128104984289445) (lf 1080956280485314600) (lf 8707800052675719594040) (lf 128104984289445)) (node (lf 12953575599) (lf 8855247895680004816936) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 1130517865746268182) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 3227943) (lf 90169885884436) (lf 11476787339)) (node (lf 131403519221931) (lf 963875884313002048) (lf 129756868477016) (lf 131403519221931)) (node (lf 57729259986953) (lf 7896026214343152943150) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047028777) (lf 1071957876786708536) (lf 7047028777) (lf 7047028777))) (node (node (lf 99516339626117) (lf 3473751) (lf 8560226081394077073430) (lf 99516339626117)) (node (lf 134702591025301) (lf 819747494782369808) (lf 134702591025301) (lf 134702591025301)) (node (lf 112713566560397) (lf 7896107289032050409536) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574767) (lf 8559919828922833928200) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1351717) (lf 94562496643088) (lf 7674674288259443916838) (lf 1351717)) (node (lf 106115288719529) (lf 7379454319987958022172) (lf 106115288719529) (lf 106115288719529)) (node (lf 118761350267028) (lf 10402988040) (lf 118761350267028) (lf 118761350267028)) (node (lf 68727329300533) (lf 7969930263337716285448) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 13221568645) (lf 3260675) (lf 7674521152677973508110) (lf 13221568645)) (node (lf 3020251147) (lf 1144008874291871788) (lf 9076689904751377694788) (lf 3020251147)) (node (lf 12953559217) (lf 9371846801737359360040) (lf 12953559217) (lf 12953559217)) (node (lf 7047258181) (lf 972867689868099620) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093899) (lf 3309875) (lf 7674737328758622568468) (lf 112710479093899)) (node (lf 8781505959783715651726) (lf 1135017065582231587) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119310502125765) (lf 9298122879135705120814) (lf 119310502125765) (lf 119310502125765)) (node (lf 109412288176133265261412394) (lf 16845930564) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 100065692762246) (lf 3178857) (lf 8560036937906308562980) (lf 100065692762246)) (node (lf 93694038668630720082395158) (lf 1135001672419213328) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16040681671) (lf 9371864833728054919240) (lf 16040681671) (lf 16040681671)) (node (lf 17114718439) (lf 81372987424776) (lf 17114718439) (lf 17114718439))) (node (node (lf 8412490009117514285188) (lf 117653515821072) (lf 1044936280431722552) (lf 8412490009117514285188)) (node (lf 1548467) (lf 7379481341585722294300) (lf 1548467) (lf 1548467)) (node (lf 119311441748119) (lf 936833944040112140) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800631) (lf 134149546344456) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4764917767) (lf 3211535) (lf 828759097989333006) (lf 4764917767)) (node (lf 11068532865973856059428) (lf 819754099167117364) (lf 130855037943876) (lf 11068532865973856059428)) (node (lf 11953940561512599404548) (lf 7379508371979579588652) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443547813) (lf 1130534359494672422) (lf 16443547813) (lf 16443547813))) (node (node (lf 3154239499) (lf 3473729) (lf 7231862349700968775702) (lf 3154239499)) (node (lf 1080969475564880040) (lf 1144026463994478659) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 119311039013001) (lf 8855337974269622157364) (lf 119311039013001) (lf 119311039013001)) (node (lf 68726792429613) (lf 1130537660848177232) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1261056275651919880) (lf 3539313) (lf 8781478931584518651940) (lf 1261056275651919880)) (node (lf 135802505322663) (lf 864791188308672528) (lf 135802505322663) (lf 135802505322663)) (node (lf 12396716465226405969936) (lf 9372081028500401651824) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507192107185) (lf 6789149491433807593480) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 127005338427527) (lf 819744752848519196) (lf 1062963873080770640) (lf 127005338427527)) (node (lf 4362575925) (lf 9371810766343270563868) (lf 4362575925) (lf 4362575925)) (node (lf 729161) (lf 1130533258372415502) (lf 729161) (lf 729161)) (node (lf 1112522164304265398) (lf 792716007184711692) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1138821) (lf 2072827) (lf 936845488912203788) (lf 1138821)) (node (lf 97318121824421) (lf 810740302842593320) (lf 8707746009480191049784) (lf 97318121824421)) (node (lf 1564735) (lf 7895981175048344272936) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 1130538756333289492) (lf 6241755165) (lf 6241755165))) (node (node (lf 110512261111941) (lf 3408159) (lf 7305586274501646270484) (lf 110512261111941)) (node (lf 8707709974640019669132) (lf 963870381587324982) (lf 118761215164496) (lf 8707709974640019669132)) (node (lf 15503777927) (lf 9371864818334892130348) (lf 15503777927) (lf 15503777927)) (node (lf 16577781959) (lf 1441947) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013723795) (lf 3391821) (lf 7674674279463350894614) (lf 12013723795)) (node (lf 64325255864357) (lf 783712100156669968) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535388872717) (lf 9298059833138968330294) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 15838961772) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 157236471513102) (lf 3359103) (lf 9076770951952484466724) (lf 157236471513102)) (node (lf 35737953542185) (lf 1135019264605519888) (lf 35737953542185) (lf 35737953542185)) (node (lf 16309182611) (lf 1130517864806744072) (lf 16309182611) (lf 16309182611)) (node (lf 16443662547) (lf 7969876220142187741192) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1409359877) (lf 14093884496544902398014) (lf 118756651761676) (lf 1409359877)) (node (lf 101716705222793) (lf 1144021519011135528) (lf 8560262128882793775160) (lf 101716705222793)) (node (lf 17114325167) (lf 7379517376979811090472) (lf 17114325167) (lf 17114325167)) (node (lf 1990887) (lf 1071941933532561430) (lf 1990887) (lf 1990887))) (node (node (lf 24740152582155) (lf 3375401) (lf 936845489449074708) (lf 24740152582155)) (node (lf 105015240155279) (lf 1135012670153392192) (lf 8781713156148537688168) (lf 105015240155279)) (node (lf 57730333745221) (lf 7896071250339426730030) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108608430249) (lf 12349300792) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 810733704834072708) (lf 3391835) (lf 8560262110191096102934) (lf 810733704834072708)) (node (lf 9002857885867424759956) (lf 963862685005709328) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 130305886822541) (lf 7896125303430559924288) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735787) (lf 6051171642093026263048) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 55528357404677) (lf 98966985670672) (lf 107763280150566) (lf 55528357404677)) (node (lf 101717040857256) (lf 9371702679952213475356) (lf 101717040857256) (lf 101717040857256)) (node (lf 1761367) (lf 1130484879725854732) (lf 1761367) (lf 1761367)) (node (lf 16443662517) (lf 9076734907762302648328) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 6125057700878335901710) (lf 11074183301)) (node (lf 11745468587) (lf 819750800632234030) (lf 8707800059272789360708) (lf 11745468587)) (node (lf 581699) (lf 9371864816135868874792) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 16845668388) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552835717) (lf 3424565) (lf 8707800032884510294036) (lf 112711552835717)) (node (lf 106114751783085) (lf 1144024264971190339) (lf 106114751783085) (lf 106114751783085)) (node (lf 128107132035271) (lf 9372080992216517935150) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943787) (lf 1130531063107223622) (lf 16040943787) (lf 16040943787))) (node (node (lf 117659959222406) (lf 3178861) (lf 882802294994272292) (lf 117659959222406)) (node (lf 101717107957927) (lf 918829986595848208) (lf 101717107957927) (lf 101717107957927)) (node (lf 130855844004038) (lf 9298239987019668127816) (lf 130855844004038) (lf 130855844004038)) (node (lf 9372026984762366017710) (lf 7305586267904576503816) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 30239724216359) (lf 131948912074768) (lf 12349472824) (lf 30239724216359)) (node (lf 1564851) (lf 9297942725255005323292) (lf 1564851) (lf 1564851)) (node (lf 135804116164807) (lf 1044920335097200652) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975031351) (lf 6124958620587021942796) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 11208302727) (lf 3457297) (lf 11812323342) (lf 11208302727)) (node (lf 97318390292645) (lf 900827139937992756) (lf 8560226107782356140102) (lf 97318390292645)) (node (lf 15369576645) (lf 7379517379178834346028) (lf 15369576645) (lf 15369576645)) (node (lf 7986815079) (lf 16845684774) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745222791) (lf 3178821) (lf 8707601875600417259542) (lf 11745222791)) (node (lf 7717953587) (lf 1080981565829988419) (lf 7717953587) (lf 7717953587)) (node (lf 7969930299079227113608) (lf 8855355988668131672116) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 110016382146554406048989228) (lf 1044953871208480856) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1286299) (lf 3277175) (lf 7305793448880598712356) (lf 1286299)) (node (lf 9076653869361651925158) (lf 1080963973643681808) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16174948557) (lf 1130481580922486792) (lf 16174948557) (lf 16174948557)) (node (lf 132507057856721) (lf 8781397851398063046664) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8486322024707295297670) (lf 900827138327379996) (lf 13960085584) (lf 8486322024707295297670)) (node (lf 4094074925) (lf 9298059818845317169180) (lf 4094074925) (lf 4094074925)) (node (lf 1777865) (lf 738675560972320788) (lf 1777865) (lf 1777865)) (node (lf 7986913369) (lf 7674521151578461880332) (lf 7986913369) (lf 7986913369))))) (node (node (node (node (lf 1138823) (lf 2072701) (lf 11812306956) (lf 1138823)) (node (lf 101716705222823) (lf 900812295390167080) (lf 7674737348549831868472) (lf 101716705222823)) (node (lf 8523358271) (lf 7895990182247599030312) (lf 8523358271) (lf 8523358271)) (node (lf 1040479) (lf 747682760361295894) (lf 1040479) (lf 1040479))) (node (node (lf 900812293645844612) (lf 3522847) (lf 82473304375316) (lf 900812293645844612)) (node (lf 61026049810447) (lf 1144014371850010678) (lf 127557308317776) (lf 61026049810447)) (node (lf 48933166964805) (lf 9298239971626505338924) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 1130512370469748792) (lf 1908841) (lf 1908841))) (node (node (lf 1946329107) (lf 3539277) (lf 101165136543766) (lf 1946329107)) (node (lf 93091568025198314593337380) (lf 918820090991050768) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100344237589254090412032012) (lf 9298077847537477845046) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007368015970476) (lf 1130538762775740532) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 303139) (lf 3473791) (lf 127554355527716) (lf 303139)) (node (lf 3825639465) (lf 1144031961552699408) (lf 3825639465) (lf 3825639465)) (node (lf 16443400389) (lf 1130531058946473992) (lf 16443400389) (lf 16443400389)) (node (lf 16309182643) (lf 9076680864566774104072) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 2483134469) (lf 1148555360443678910) (lf 6051198666989325418510) (lf 2483134469)) (node (lf 6789194545579406164104) (lf 864785697394393132) (lf 127555697705016) (lf 6789194545579406164104)) (node (lf 1441187619047702584) (lf 9371765736944066543656) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 10403102742) (lf 1925315) (lf 1925315))) (node (node (lf 42333143965709) (lf 3309867) (lf 11812372500) (lf 42333143965709)) (node (lf 131403384971407) (lf 918844280247222339) (lf 135255500439656) (lf 131403384971407)) (node (lf 48933703852041) (lf 8855337970971087274030) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080992019110461640) (lf 936856485035114564) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 450583) (lf 3318163) (lf 130851950936086) (lf 450583)) (node (lf 1499191) (lf 783720896249823248) (lf 1499191) (lf 1499191)) (node (lf 1062962225558880396) (lf 9298122889031309770816) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194343) (lf 8559928836122088685576) (lf 16175194343) (lf 16175194343))) (node (node (lf 99517413531813) (lf 105564055535632) (lf 8707908129171172032550) (lf 99517413531813)) (node (lf 499763) (lf 7084324429206577840156) (lf 499763) (lf 499763)) (node (lf 65426780905495) (lf 1130494775330652172) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547829) (lf 9002983960264349253640) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 7305649321597894688782) (lf 1006706695)) (node (lf 15772016811) (lf 963865983540641827) (lf 8707836088069808390212) (lf 15772016811)) (node (lf 1630403) (lf 9298239969427482083368) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 1130504672680280102) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828891447050372) (lf 3424567) (lf 8707908119275567382548) (lf 918828891447050372)) (node (lf 132504104607919) (lf 963882476215304259) (lf 132504104607919) (lf 132504104607919)) (node (lf 128106595147913) (lf 7896026217641687826484) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722712141) (lf 1130538759688732742) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 3825393673) (lf 3244399) (lf 1098975077108449316) (lf 3825393673)) (node (lf 135802505339063) (lf 1144009971319816208) (lf 135802505339063) (lf 135802505339063)) (node (lf 130855441318030) (lf 9298122895628379537484) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129856913489) (lf 82472499068936) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88859811120682653817520134) (lf 138551552344080) (lf 1044942877501489220) (lf 88859811120682653817520134)) (node (lf 1466539) (lf 7896017197248293535772) (lf 1466539) (lf 1466539)) (node (lf 972895731106496662) (lf 1130538755796418572) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 135805995245751) (lf 8559928838321111941132) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 13355835527) (lf 3277077) (lf 7674728318260832927758) (lf 13355835527)) (node (lf 130303739125901) (lf 1080962874132037667) (lf 114362497499206) (lf 130303739125901)) (node (lf 1630279) (lf 7379562415175108132908) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 108863463579718) (lf 7449927751) (lf 7449927751))) (node (node (lf 44531361898505) (lf 3342661) (lf 792724803948953622) (lf 44531361898505)) (node (lf 12148170899) (lf 1135024766928781398) (lf 12148170899) (lf 12148170899)) (node (lf 8560262142083443753096) (lf 9298122882434240004148) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104127639757) (lf 1130537661385048152) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1279055281468375052) (lf 3449251) (lf 9076680879959936892964) (lf 1279055281468375052)) (node (lf 9076653868811560468630) (lf 918839882200645648) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14027432137) (lf 1130485978969063432) (lf 14027432137) (lf 14027432137)) (node (lf 1085498367919587536) (lf 936845488643768328) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 57727112241189) (lf 963856087935901724) (lf 1071984266475061352) (lf 57727112241189)) (node (lf 8389107757) (lf 9298077833243826683932) (lf 8389107757) (lf 8389107757)) (node (lf 1007709) (lf 96767426330644) (lf 1007709) (lf 1007709)) (node (lf 7986683961) (lf 6789140486433576091660) (lf 7986683961) (lf 7986683961))))) (node (node (node (node (lf 1204363) (lf 14020088513050138345532) (lf 8707691942095406694412) (lf 1204363)) (node (lf 128105521160359) (lf 918841537642201128) (lf 9076689898154307928120) (lf 128105521160359)) (node (lf 516143) (lf 6715425583125804515368) (lf 516143) (lf 516143)) (node (lf 876645) (lf 828747553654112278) (lf 876645) (lf 876645))) (node (node (lf 2885804043) (lf 3309861) (lf 7305649324896429572116) (lf 2885804043)) (node (lf 11142328842320922066958) (lf 900827140743299136) (lf 135253889826896) (lf 11142328842320922066958)) (node (lf 57729796874311) (lf 7527082325669036064814) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258153) (lf 1130522266074546232) (lf 7047258153) (lf 7047258153))) (node (node (lf 10182836931262867980292) (lf 3277139) (lf 107762206408726) (lf 10182836931262867980292)) (node (lf 134702591025331) (lf 1144000075715018768) (lf 134702591025331) (lf 134702591025331)) (node (lf 100344827939109294114897932) (lf 9371909859828724056118) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826572574827) (lf 5239505895649074839560) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1351843) (lf 85766403489808) (lf 936845490657034278) (lf 1351843)) (node (lf 532537) (lf 6346436651858344083484) (lf 532537) (lf 532537)) (node (lf 14564237461) (lf 1098963530357309448) (lf 14564237461) (lf 14564237461)) (node (lf 7852679221) (lf 8560181037701221892104) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 792716007318929422) (lf 4630814725)) (node (lf 8560118009301034123400) (lf 963864889196724268) (lf 7674737355146901635140) (lf 8560118009301034123400)) (node (lf 175926223011896) (lf 7527172394363048755240) (lf 175926223011896) (lf 175926223011896)) (node (lf 8929278100447367282850) (lf 1130494776941264932) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217805837) (lf 3359023) (lf 101165002326036) (lf 42334217805837)) (node (lf 131404458745999) (lf 963880277192015939) (lf 135255903092846) (lf 131404458745999)) (node (lf 99135164195684672269221896) (lf 8855355985369596788782) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1080992019110232232) (lf 1130533261996294212) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5838659591) (lf 3228003) (lf 6789149506826970382372) (lf 5838659591)) (node (lf 65424767508503) (lf 900814488306286608) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027415695) (lf 9372081002112122585152) (lf 14027415695) (lf 14027415695)) (node (lf 16175194287) (lf 7305577260705321746440) (lf 16175194287) (lf 16175194287))) (node (node (lf 99517413499013) (lf 109964249595920) (lf 882806693846089784) (lf 99517413499013)) (node (lf 516139) (lf 8855211860285916020764) (lf 516139) (lf 516139)) (node (lf 103367511405016791359471638) (lf 882790748511567884) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986896983) (lf 9076842994153359736840) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 1543626759) (lf 3326217) (lf 9076536752677232869390) (lf 1543626759)) (node (lf 59926403964965) (lf 1135002774548742190) (lf 9076843027138708570180) (lf 59926403964965)) (node (lf 11953940561512800755778) (lf 7895990184446622285868) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16443613413) (lf 1130522264866586662) (lf 16443613413) (lf 16443613413))) (node (node (lf 1140973579) (lf 3350935) (lf 135249863294996) (lf 1140973579)) (node (lf 132504104607913) (lf 1135019267223158860) (lf 132504104607913) (lf 132504104607913)) (node (lf 128107668906181) (lf 8855301945472603127860) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930637) (lf 1044949473161969744) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5972860937) (lf 3375473) (lf 7305739405685070168100) (lf 5972860937)) (node (lf 100617327796375) (lf 963869282075574288) (lf 100617327796375) (lf 100617327796375)) (node (lf 62127843418129) (lf 9372081008709192351820) (lf 62127843418129) (lf 62127843418129)) (node (lf 1657386792662171728) (lf 8560027915313891016712) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 127005338443943) (lf 774708756574732316) (lf 1044943977013116998) (lf 127005338443943)) (node (lf 2056363) (lf 7896026204447548293148) (lf 2056363) (lf 2056363)) (node (lf 1777753) (lf 96767426281486) (lf 1777753) (lf 1777753)) (node (lf 135805189939383) (lf 792714907673067532) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1122313) (lf 3490073) (lf 9076734911060837531662) (lf 1122313)) (node (lf 103915728511117) (lf 1144021519816441908) (lf 9003056051943247773766) (lf 103915728511117)) (node (lf 98531217821732469624815622) (lf 7527172396562072010796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 118759068229720) (lf 6912794663) (lf 6912794663))) (node (node (lf 1225023080250851336) (lf 3293511) (lf 882802294054748182) (lf 1225023080250851336)) (node (lf 16308920467) (lf 1135039055815114819) (lf 16308920467) (lf 16308920467)) (node (lf 1679563) (lf 9372080995515052818484) (lf 1679563) (lf 1679563)) (node (lf 132507057823949) (lf 1130533264412213352) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10537312397) (lf 3219847) (lf 8707755005684329529380) (lf 10537312397)) (node (lf 3825655861) (lf 1144019866924613648) (lf 3825655861) (lf 3825655861)) (node (lf 1728595) (lf 1130494775062216712) (lf 1728595) (lf 1728595)) (node (lf 1085498367650955440) (lf 7231952413996934955016) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 31338833158153) (lf 1134996726765027356) (lf 1108016362028974190) (lf 31338833158153)) (node (lf 12953559197) (lf 9371909845535072895004) (lf 12953559197) (lf 12953559197)) (node (lf 12765696389844770111562) (lf 1130511268542185492) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 7047159865) (lf 8560027917512914272268) (lf 7047159865) (lf 7047159865)))))) (node (node (node (node (node (lf 155659) (lf 1024123) (lf 792724803277864972) (lf 155659)) (node (lf 10920940896786378440740) (lf 1144021518205829148) (lf 7674728341350577111096) (lf 10920940896786378440740)) (node (lf 12684992669) (lf 6715389554328785485864) (lf 12684992669) (lf 12684992669)) (node (lf 1663131) (lf 1130531059751780372) (lf 1663131) (lf 1663131))) (node (node (lf 4899282953) (lf 3490077) (lf 135249460641806) (lf 4899282953)) (node (lf 8707709976289488486564) (lf 900827140072210486) (lf 135253218738246) (lf 8707709976289488486564)) (node (lf 127008023060679) (lf 7896125292435443646508) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577847527) (lf 138004682637422) (lf 16577847527) (lf 16577847527))) (node (node (lf 3422740499) (lf 3457353) (lf 11812388886) (lf 3422740499)) (node (lf 64324987412517) (lf 1144052856904466556) (lf 64324987412517) (lf 64324987412517)) (node (lf 1679437) (lf 7527172402059630149686) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 16846225512) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 157234323701774) (lf 3473789) (lf 8560262117887677497380) (lf 157234323701774)) (node (lf 3825655849) (lf 1144024264971190288) (lf 3825655849) (lf 3825655849)) (node (lf 1728659) (lf 891797947497889800) (lf 1728659) (lf 1728659)) (node (lf 7986896947) (lf 101164197019656) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 7158066364012550996100) (lf 1139548161054703804) (lf 8560226075896518934540) (lf 7158066364012550996100)) (node (lf 101716168319113) (lf 1134999476013858856) (lf 8781587028970692018232) (lf 101716168319113)) (node (lf 17114341567) (lf 9297969753449839362088) (lf 17114341567) (lf 17114341567)) (node (lf 1876163) (lf 1044920335768289302) (lf 1876163) (lf 1876163))) (node (node (lf 13624270987) (lf 3260711) (lf 8560036929110215540756) (lf 13624270987)) (node (lf 105015240155303) (lf 963875879145463872) (lf 130856380121176) (lf 105015240155303)) (node (lf 48933703852101) (lf 8855256906177794457646) (lf 48933703852101) (lf 48933703852101)) (node (lf 108807456308923179341512744) (lf 1130534360702631992) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10537312389) (lf 3490135) (lf 8707800033984021921814) (lf 10537312389)) (node (lf 134702322458773) (lf 864783491727163408) (lf 134702322458773) (lf 134702322458773)) (node (lf 130306155323589) (lf 8855337980866691924032) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438324271) (lf 8707493781512778776584) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 29140078370853) (lf 107213926793232) (lf 8560118003799113007142) (lf 29140078370853)) (node (lf 106115288703145) (lf 7527028272577902870556) (lf 106115288703145) (lf 106115288703145)) (node (lf 134154915823764) (lf 16845438984) (lf 134154915823764) (lf 134154915823764)) (node (lf 13724936101522781798452) (lf 8560226073697495678984) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 10000375941) (lf 3293443) (lf 7969669057857863204878) (lf 10000375941)) (node (lf 7181017131) (lf 1144008871808360492) (lf 108864805060676) (lf 7181017131)) (node (lf 12953526449) (lf 7896125290236420390952) (lf 12953526449) (lf 12953526449)) (node (lf 7047258149) (lf 1044925283906158628) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835723) (lf 3326259) (lf 8560181044298291658772) (lf 112711552835723)) (node (lf 8781505959783715618958) (lf 1135017065582231619) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128106595147973) (lf 9371909855430677545006) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 1130517868967493702) (lf 16040960235) (lf 16040960235))) (node (node (lf 117657878806662) (lf 3211625) (lf 8707610890496253411364) (lf 117657878806662)) (node (lf 93696104730989123407855638) (lf 1144008871808172048) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 13624729743) (lf 8855401035659521736776) (lf 13624729743) (lf 13624729743)) (node (lf 140203773452463) (lf 6124994647185017716744) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8412526037914533249156) (lf 117658683621392) (lf 1062950678941237304) (lf 8412526037914533249156)) (node (lf 1548459) (lf 7527055294175667142684) (lf 1548459) (lf 1548459)) (node (lf 135804250415303) (lf 1130517865075179532) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 135249057988616) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4765048839) (lf 3244303) (lf 936845489046421518) (lf 4765048839)) (node (lf 11068532857727317475340) (lf 864790095440904244) (lf 134153572876356) (lf 11068532857727317475340)) (node (lf 13758963909) (lf 7527082324569524437036) (lf 13758963909) (lf 13758963909)) (node (lf 15369543845) (lf 1130537658029604902) (lf 15369543845) (lf 15369543845))) (node (node (lf 3154239495) (lf 3506497) (lf 7305649325995941199894) (lf 3154239495)) (node (lf 1080969475564863656) (lf 1144026468625399884) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 128107132035209) (lf 9298059832039456702516) (lf 128107132035209) (lf 128107132035209)) (node (lf 59930162339885) (lf 1130538760359821392) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1261056277933637652) (lf 3178869) (lf 9002839860469435924516) (lf 1261056277933637652)) (node (lf 135802505322647) (lf 900819985864507408) (lf 135802505322647) (lf 135802505322647)) (node (lf 12396716465226405969936) (lf 698134917183275016) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507192074449) (lf 7305658325498614562824) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6715398561535624495238) (lf 864780749122306076) (lf 1071971072335528016) (lf 6715398561535624495238)) (node (lf 4362575917) (lf 7527172387765978988572) (lf 4362575917) (lf 4362575917)) (node (lf 1777879) (lf 10403037198) (lf 1777879) (lf 1777879)) (node (lf 1144050110474928310) (lf 6789077436038792790028) (lf 1144050110474928310) (lf 1144050110474928310))))) (node (node (node (node (lf 1204357) (lf 2089211) (lf 972874285931233292) (lf 1204357)) (node (lf 101716168335525) (lf 819747502097350696) (lf 9002893914660080746552) (lf 101716168335525)) (node (lf 4362592311) (lf 9371720700947792756776) (lf 4362592311) (lf 4362592311)) (node (lf 8389369885) (lf 10403086356) (lf 8389369885) (lf 8389369885))) (node (node (lf 92368171745412) (lf 3440927) (lf 7674521155976508391444) (lf 92368171745412)) (node (lf 8707709976289488437388) (lf 963877534855512118) (lf 8707908152260916215888) (lf 8707709976289488437388)) (node (lf 8486466154191170060422) (lf 8855401020266358947884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 2056368) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161436819) (lf 3440973) (lf 7969822184643240591382) (lf 14161436819)) (node (lf 64325255864341) (lf 819740897712504848) (lf 64325255864341) (lf 64325255864341)) (node (lf 59928820162573) (lf 9371846809433940754486) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368016167116) (lf 16846258284) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1288081174635397134) (lf 3383707) (lf 118758262374436) (lf 1288081174635397134)) (node (lf 4362543157) (lf 1144026463994478608) (lf 4362543157) (lf 4362543157)) (node (lf 14564352197) (lf 972862740790706184) (lf 14564352197) (lf 14564352197)) (node (lf 16443662515) (lf 8560172030501967134728) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2483101701) (lf 14093884496544365527102) (lf 127552744914956) (lf 2483101701)) (node (lf 128105521225897) (lf 783720904101576748) (lf 9002983986652628320312) (lf 128105521225897)) (node (lf 1144019871287656622) (lf 7527091329569755938856) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1892547) (lf 1130537656955863062) (lf 1892547) (lf 1892547))) (node (node (lf 42332338626571) (lf 3424553) (lf 972874286468104212) (lf 42332338626571)) (node (lf 131404458762415) (lf 1135014321366990912) (lf 9003074085033454960744) (lf 131404458762415)) (node (lf 48933166948361) (lf 8855301942174068244526) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789388457) (lf 12349038648) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1237015) (lf 3440987) (lf 9076770944255903072278) (lf 1237015)) (node (lf 9002839869819446395028) (lf 1080956277062172688) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1062963875027697860) (lf 8855355995265201438784) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175194347) (lf 6124958618387998687240) (lf 16175194347) (lf 16175194347))) (node (node (lf 88255274414894044227608610) (lf 98960543219728) (lf 8707800042780114944038) (lf 88255274414894044227608610)) (node (lf 105565532897448) (lf 6420241642551826022428) (lf 105565532897448) (lf 105565532897448)) (node (lf 65426915254343) (lf 698140415009931276) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980549861) (lf 114358336749576) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 792723703900438542) (lf 13221666949)) (node (lf 11611234443) (lf 864786796906020910) (lf 9076734940747651481668) (lf 11611234443)) (node (lf 614467) (lf 8855401018067335692328) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 96768164585510) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552966797) (lf 3506485) (lf 114359142055956) (lf 112711552966797)) (node (lf 132503030849709) (lf 1144024269602144328) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912455614601) (lf 7084369478396991160372) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224444023324234301610) (lf 1130533262130511942) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1543675913) (lf 3244397) (lf 891809494249029668) (lf 1543675913)) (node (lf 135802102669491) (lf 963865983540641808) (lf 135802102669491) (lf 135802102669491)) (node (lf 114362766901390) (lf 9372026963314640552008) (lf 114362766901390) (lf 114362766901390)) (node (lf 1974385) (lf 7674521149379438624776) (lf 1974385) (lf 1974385))) (node (node (lf 56628540203047) (lf 131954482479120) (lf 891820490170613828) (lf 56628540203047)) (node (lf 1564843) (lf 9371729701549977747484) (lf 1564843) (lf 1564843)) (node (lf 118211661586583) (lf 1130531059214909452) (lf 118211661586583) (lf 118211661586583)) (node (lf 113039213249465437307715638) (lf 792711609138135052) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 13355786375) (lf 3490065) (lf 8560117990604973473806) (lf 13355786375)) (node (lf 97318390292621) (lf 918833290969448500) (lf 8707800060372300988486) (lf 97318390292621)) (node (lf 15369609413) (lf 7527091331768779194412) (lf 15369609413) (lf 15369609413)) (node (lf 7047274567) (lf 101166882185272) (lf 7047274567) (lf 7047274567))) (node (node (lf 95667109314694) (lf 3195205) (lf 8781388851895389683734) (lf 95667109314694)) (node (lf 7717969971) (lf 1135024762163740707) (lf 7717969971) (lf 7717969971)) (node (lf 8560226109437932765320) (lf 9298077846437966217268) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104396091627) (lf 1130531064315183192) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1269907) (lf 3375481) (lf 7969876235535350530084) (lf 1269907)) (node (lf 9076653869361651925142) (lf 1135007169977434128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1712329) (lf 698139315229851656) (lf 1712329) (lf 1712329)) (node (lf 132507057856689) (lf 91268592222216) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1384489) (lf 918823944650850332) (lf 1044953872617767000) (lf 1384489)) (node (lf 4094074909) (lf 9371846795140289593372) (lf 4094074909) (lf 4094074909)) (node (lf 778333) (lf 1130493676355878932) (lf 778333) (lf 778333)) (node (lf 7986913337) (lf 82472767504396) (lf 7986913337) (lf 7986913337))))) (node (node (node (node (lf 1204359) (lf 14020088513050675347548) (lf 7231952416195958210572) (lf 1204359)) (node (lf 97318121824393) (lf 900827139132686376) (lf 7969885253729721565240) (lf 97318121824393)) (node (lf 4228309039) (lf 8855220874082240544808) (lf 4228309039) (lf 4228309039)) (node (lf 1777873) (lf 1130494776001740822) (lf 1777873) (lf 1777873))) (node (node (lf 109962438189190) (lf 3178789) (lf 6125057704176870785044) (lf 109962438189190)) (node (lf 61026049777679) (lf 1144021519950659638) (lf 8781713142954398154832) (lf 61026049777679)) (node (lf 57729259987013) (lf 9372026947921477763116) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161895) (lf 936849887965347896) (lf 7584161895) (lf 7584161895))) (node (node (lf 29139004465171) (lf 3178833) (lf 7305793441184017317910) (lf 29139004465171)) (node (lf 93091568025198314593337364) (lf 963856087935844368) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100344827885064449117683724) (lf 9371864823832450269238) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298226494919463764140) (lf 16375832692) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 319523) (lf 3506559) (lf 129753378816036) (lf 319523)) (node (lf 466997) (lf 1135039055815114768) (lf 466997) (lf 466997)) (node (lf 14161584277) (lf 1130533257969762312) (lf 14161584277) (lf 14161584277)) (node (lf 9224480056519836713138) (lf 107761266884616) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630618117) (lf 140204511772862) (lf 792714907807285262) (lf 4630618117)) (node (lf 8560118009301034123428) (lf 900827139401121836) (lf 129754720993336) (lf 8560118009301034123428)) (node (lf 1441187619047702584) (lf 7379562412976084877352) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 10067337238) (lf 1925283) (lf 1925283))) (node (node (lf 42334217707533) (lf 3375405) (lf 7674674278363839266836) (lf 42334217707533)) (node (lf 105015105872015) (lf 918844288233209928) (lf 130857722298476) (lf 105015105872015)) (node (lf 57729796874249) (lf 9298059828740921819182) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110461608) (lf 1130517868833275972) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 712727) (lf 3514795) (lf 134150485868566) (lf 712727)) (node (lf 31339772796967) (lf 810742494416699408) (lf 31339772796967) (lf 31339772796967)) (node (lf 1062963875027648652) (lf 9371909865326282195008) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507192058031) (lf 78074452492296) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95119098552453) (lf 105557613084688) (lf 8781695105466144456742) (lf 95119098552453)) (node (lf 499755) (lf 7379472334386467536924) (lf 499755) (lf 499755)) (node (lf 103367511432038939215151174) (lf 138000521592844) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513980596) (lf 118756383326216) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1543577607) (lf 3178761) (lf 7969732108252646506510) (lf 1543577607)) (node (lf 8633859947400709554314) (lf 963865988708352046) (lf 9002983993249698086980) (lf 8633859947400709554314)) (node (lf 1663171) (lf 6641611587432091074604) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 1130511269750145062) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828892453707914) (lf 3359035) (lf 9003056024455457079316) (lf 918828892453707914)) (node (lf 106114751766697) (lf 1080976071694614604) (lf 106114751766697) (lf 106114751766697)) (node (lf 119311039013061) (lf 8855256909476329340980) (lf 119311039013061) (lf 119311039013061)) (node (lf 68726792478797) (lf 13288824902) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5972877321) (lf 3285391) (lf 1107982276363206692) (lf 5972877321)) (node (lf 101717107859607) (lf 864790088797028368) (lf 101717107859607) (lf 101717107859607)) (node (lf 1712209) (lf 9371909871923351961676) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 6125057697579801018376) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88859811120685952352403462) (lf 139648916504592) (lf 13154779204) (lf 88859811120685952352403462)) (node (lf 1466523) (lf 8855247889082935050268) (lf 1466523) (lf 1466523)) (node (lf 1108004270019068054) (lf 10403020812) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 140204310323415) (lf 8781289767206029213708) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 11208417415) (lf 3375385) (lf 107761669537806) (lf 11208417415)) (node (lf 103915728511141) (lf 1080962877555081268) (lf 8560262136579375169606) (lf 103915728511141)) (node (lf 12027736550504451858498) (lf 7527136367765052981292) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449927719) (lf 138001998282822) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361882121) (lf 3162439) (lf 7305658333195195957270) (lf 44531361882121)) (node (lf 16308936883) (lf 1144031964036055126) (lf 16308936883) (lf 16308936883)) (node (lf 1663051) (lf 9371909858729212428340) (lf 1663051) (lf 1663051)) (node (lf 139104127639725) (lf 1130538760896692312) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1279072873654419468) (lf 3473785) (lf 107763145932836) (lf 1279072873654419468)) (node (lf 1515577) (lf 963875879145439248) (lf 1515577) (lf 1515577)) (node (lf 132505178579145) (lf 738675560167014408) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367919587504) (lf 972874285662797832) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 31338833174537) (lf 963859940924637212) (lf 15570698344) (lf 31338833174537)) (node (lf 8389107741) (lf 9371864809538799108124) (lf 8389107741) (lf 8389107741)) (node (lf 778323) (lf 138000521658388) (lf 778323) (lf 778323)) (node (lf 7852597337) (lf 7231862344203410636812) (lf 7852597337) (lf 7852597337))))) (node (node (node (node (lf 1335435) (lf 114852565098911132447113276) (lf 9076626823570268815372) (lf 1335435)) (node (lf 128104447402121) (lf 963862690173468712) (lf 108863999754296) (lf 128104447402121)) (node (lf 8523341871) (lf 7084360464600666636328) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 1130504671606538262) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597722763) (lf 3326245) (lf 7969732111551181389844) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 918839888039215168) (lf 8707908156658962727000) (lf 11142328850567594852366)) (node (lf 44535120453641) (lf 7896017207143898185774) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584161865) (lf 1044936279022436408) (lf 7584161865) (lf 7584161865))) (node (node (lf 99516339626131) (lf 3359063) (lf 7674737329858134196246) (lf 99516339626131)) (node (lf 103916265447589) (lf 774711497837576208) (lf 103916265447589) (lf 103916265447589)) (node (lf 114912724082885) (lf 9298239977124063477814) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856929839) (lf 792710509358055432) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1368227) (lf 107212852920336) (lf 1044931881714122790) (lf 1368227)) (node (lf 466985) (lf 6420223628153316507676) (lf 466985) (lf 466985)) (node (lf 16443449493) (lf 1130537656016338952) (lf 16443449493) (lf 16443449493)) (node (lf 68727329415221) (lf 9002902895471056437256) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 9463472261) (lf 3195139) (lf 6789077437138304417806) (lf 9463472261)) (node (lf 8560118009301034107016) (lf 963864884029186092) (lf 7969885260326791331908) (lf 8560118009301034107016)) (node (lf 12953575609) (lf 7896107275837910876200) (lf 12953575609) (lf 12953575609)) (node (lf 1876069) (lf 138000521789476) (lf 1876069) (lf 1876069))) (node (node (lf 81000833945388945089052676) (lf 3457327) (lf 7305793440084505690132) (lf 81000833945388945089052676)) (node (lf 7010555477762724118670) (lf 963880284506996808) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 99135754527527676485877768) (lf 9298077843139431333934) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1080992018976014504) (lf 1130537660042870852) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 5838921751) (lf 3260771) (lf 7231871364596804927524) (lf 5838921751)) (node (lf 30239992635415) (lf 918828887084204048) (lf 30239992635415) (lf 30239992635415)) (node (lf 16040730823) (lf 7896125307828606435400) (lf 16040730823) (lf 16040730823)) (node (lf 17114718443) (lf 7674512142180183867400) (lf 17114718443) (lf 17114718443))) (node (node (lf 125906229502117) (lf 112161125400592) (lf 891813893100847160) (lf 125906229502117)) (node (lf 417835) (lf 9297933718055750565916) (lf 417835) (lf 417835)) (node (lf 103367511432038939215052822) (lf 1130511268005314572) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986896951) (lf 127552476479496) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 2617368583) (lf 3178765) (lf 90169483231246) (lf 2617368583)) (node (lf 59926403964941) (lf 1135002771931029550) (lf 127556503011396) (lf 59926403964941)) (node (lf 11953832472922519257092) (lf 8855220876281263800364) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906676933) (lf 1044926383417786406) (lf 15906676933) (lf 15906676933))) (node (node (lf 25839664226315) (lf 3375425) (lf 6125057705276382412822) (lf 25839664226315)) (node (lf 864788446912544936) (lf 1135019264605519939) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 119310502109321) (lf 9371810779537410097204) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930605) (lf 1130531063778312272) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5973155861) (lf 3408241) (lf 7969822192339821985828) (lf 5973155861)) (node (lf 135801968418983) (lf 1080962874132037648) (lf 135801968418983) (lf 135801968418983)) (node (lf 62127843385361) (lf 9298239994716249522262) (lf 62127843385361) (lf 62127843385361)) (node (lf 1657386792662138960) (lf 8707601867903835865096) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 127005875314855) (lf 878296495806578716) (lf 13288996934) (lf 127005875314855)) (node (lf 2056347) (lf 8855256896282189807644) (lf 2056347) (lf 2056347)) (node (lf 5973401673) (lf 96766553710606) (lf 5973401673) (lf 5973401673)) (node (lf 1144050111280365782) (lf 6789068428839538032652) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1140924423) (lf 3375389) (lf 118756785979406) (lf 1140924423)) (node (lf 130304007577741) (lf 864791194952532022) (lf 127556637229126) (lf 130304007577741)) (node (lf 12027736550504384708614) (lf 7896107278036934131756) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040927463) (lf 138003206242392) (lf 16040927463) (lf 16040927463))) (node (node (lf 1225023080250834952) (lf 3342663) (lf 936845489583292438) (lf 1225023080250834952)) (node (lf 8929043885775664726162) (lf 1144046257687216240) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15772262603) (lf 7379562420672666271798) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823917) (lf 1130534363923857512) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12684861589) (lf 3375485) (lf 8781541981979301953572) (lf 12684861589)) (node (lf 3825655861) (lf 918844280247222288) (lf 3825655861) (lf 3825655861)) (node (lf 5839151123) (lf 138000521560072) (lf 5839151123) (lf 5839151123)) (node (lf 1085497268139327664) (lf 7305739390291907379208) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 57728185999397) (lf 1134992876326379548) (lf 15973351534) (lf 57728185999397)) (node (lf 16980123837) (lf 9298239962830412316700) (lf 16980123837) (lf 16980123837)) (node (lf 1728715) (lf 1130512368053829652) (lf 1728715) (lf 1728715)) (node (lf 1693418338862825560) (lf 8781388846397831544844) (lf 1693418338862825560) (lf 1693418338862825560)))))))
set_option maxRecDepth 524288 in
private def p39743 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50bc0e95439889a19e42d7847ca86f0aac9b45435845a025a13ec335075d09be13e826f07c150ce99c88f8a8631f8c3f2868726f550be49a88a891ef23dc476542d8c661d32a15c27f0a5a0352a14c5c50c11509e9e29425a7322512a11c44b0c9e118a23cc44d08f150862c185d6a83f1e2c331863ca83b011c0be93d0a8370d0ca045419888e064aa0bc6790b6a11f242dc93510b55056035809486e71a34037848e86e30dc41e68372a827195c35d5389832a4e22a04c19728115046021806f0129219e4b58866a81f1724247540d801e002c0a2540b8016051aa04c67100c60752a03c233066713a404b432f86660f141975405a59a062aa01c4810ba54cde03d9336a8031ce4419533f885a4cfa9ffc4d90cb21ad29fec3eb07ca0f9c635414d807e023c00a80d48293053400b8148a7f7067402481c0a7f313f42a74719821204b238ac7190c461c529fbc8070c1602dc41286e904d24fd64c388bb92c622ea053c5530a9a029c07753f384860a7a9f8c66703914fbe2cb8608a7db1b1c3a653eb813e03429f4c78b0f6d4f9e3c586630f6d0d3e1aa834f07c14f96214836aa7c704240a353e18c42188c3a65227a446489c3a89224a5bf0a7c40492dea7bf197c99248f792f623dc9e241b1832a00d413081b0a7bb04a419653db813e03ba3f3c09f01a91f8e3f1862d0fcd478e8f291e70ea2478a0f6c68f03d91476212851ca7b3266446dc3c111d6236a46ac97511a94f5e2c681210b4d4f563f087df06d217529e9c35b0ba94f4604f80d2a79f05c40b680d2a79b16143cb424f8342093c0134d9d9b3a1fb46c753b180b64ec29e5c33b03a94f2600c863ca78f19f49e2c44d08f54f0e226806708f925a64ab8968a7830bcc1f053bf833e1a2c31e53bd9142215a9ddc3c90c114ee610d868b00da07a29dbc97d10b14ed64508944a7674e6448b53b1889a11ec04488f712f6215a9d7c7eb1d154eb625b849d1b114eae754830b1c154ea63a580ef0a9d4e9e31e88110f2218229d2c4dd0d694e8e33f86b6a7430e2c1ce8cfea73f104421a4973930a2004426c84d12e54e761f5881888c3112c2304477889a11da9cdc897273325ec47b53978c0e14c29cac33b18594e4e0ca81b09033201c40c539180d6024240bc807102d4e3e40383f110314e2e408938aa71b112c32284a908c14e2e3c68608a7130c2c323803903654e1e12680a501dd03663d9882281af035c00680d8a70b119c2985383901e1f6c41b5381883204d40c5537f88224d7a9bec7af0f5218f2412c3f50dd220722f9c80f084e20dc34383ff104a1b1c003451d849a0b3416245178a2e17cc28e52d78c161b7496b537b901e109c41c53798c2604dc0c493778b7602fe999888e800f203441188250f16197431e4003800e000c28680be8133067402186650646089c0e340978132002c04b484180d6025a41fc009108220fa43dc97510f54dd62168834a6e7196c10986b8a6e3067c1ab821d03d54dbe32381b0a66b115499a536d885620d29b5c5c7091d16562ca8608a6d3067c342821903d14d9e1b49354a6cb0bec1f0536388aa1334341848ea6c30bcc1b6535da6ba03ba9afc3eb08714d7600e8146a6b7160c304495192f625422e7c5390b9e18229acc66700a211ca479c93511e54d5e0a2801d01dd22664be8898a6ab1e2c3f253358b92132c247489f82160f82425c84b113d02a60b880a885470a9c15183e091174cd444553538d121a44160535189fa15ac298534f836e009a9a6c71b05894d2e34781eaa693067c0f65347821a05129a2c10902894d0e0938121004d4d0631987b6a67f203c3a58838a67b15d4298486192d6218243ac95710e9253e4b5894ea6772034412533992fa23ba99bc69103d5247e4c7891e9173260c45c5335931e25fa493c937124d4cce4268922a6630b44224532f91e624d444e532d87f64c32995c8cd12ea220a41ac80f10694ca6477897d128d4c9e3d083f110354c963638710931b26343ae5323919a25d44c25321849a0b0298fc6810d691afe126870b03720a1a35ec6bd0c421afa98ec88713114c6e05586d126194c6634387e0931b26344c7895c92c31d74427c84f12c14be61f992f8a62f4b2c4bf530987de4c2298ac3b5068d4c4e1ba931187aa0b22987c1a103460f82986c24d05154c2e40684090e1a209a971c80725c54c26403860f0f42206a972c40f25c94c1e427886d01f54c16470888193062202437d2ed08692146428886ea60706d42008284a6030fac1f38c829197260c46552ff88ae116430441bd819a06f414652fd92be1d8297dc6df04d14be630786df10394bde17992f2a5eb0fac1f48beca5e7093420083e0a5e3183c0bc52ef900e0e443d0843510324bb64c088e0a5d715f4304485590aa247c2dd52e98822103c65152e7853e0efc1a352e585d60d1a971c60f10354b8644b88a192f6228249cd2c7087523a64cc843510a7214c474483d907a24e430f52df905e265445fc963117d4b7614f895d117b263c45e52db8212009a96cc5830b4d4b5e3ae881d12bf257c4c0c98313014b56209843925a70634968c8df259f263c44552cd932e224e49b8892a597263c4c652c988020a1a963c98d131e237a443c851110d4b16059817b258703ec21ec881130621aa21dc43d076610ea960c383081e10ea95fc5030a99) (ReplayFast.packedGroup 6 0x123aa7bd161093a4572a7ad059093a4152a61d14f093a454aa57d0590952414aa4ad145095244faa37d15309524532a2dd3c7285f50bca1f543b8a1a4e32a0fc49d092645c2a0bc0330a1a117a9b7d36f278d4fde32f8472a3271fd43fe9192a7ab17fc2a753a588520db297cd2f922f212748c3536f91fe22ac0e9535d85564d5e34581e8a64f4c9c8bc849322dd4c9e253849b22d94bee850849d21394be6259849b22f54b96348848ea5af1a0c24752c58d1e4f52151c2150545263e40392d693070fcc962497d8d0e530a4bdc675287525d61fa93f692db01c49ab496b80e24d724b1c3f525f514a6229852892af01a4a6a494b8cfe52ba4a1c65528b52506229941e927f019ca37493d889a505a49bc067292924d60ca936e904b201c41240d9901a03622f9c5f326f524ce32c93a4903f201c40f41af832a06ba0d9c19503651176225845c88bf112c22f446588961192498c37925c9075e0cb81d688fb113423e41d3832e074a0e8c19703a120ae404882a905b202441646bf85961afa496c80725f1244e40393269037201c40d447f889a11fa40ec807103920be404882e91d712b4231489591d62252444c8eb111121c6475887091bb24dc489487d926e21f245ac8dd1169212646e884890bb237442e4847926a211a47ec93511f924464b18910920f258c48348b192c622c2436c96310d924164ba8904919b25d446648af92ea22ba461c98311850f064c183c0921b260c48646c5931e1b12462c98f118923464c788d08b03255c2c048b392ae22ca495c95712d913ee4b584fa923725ac48d484592fa211241dc97b10751b164a586c48c3f250c30f491d9282187a485c93f0c3d236649e861e8bfb24cc2fe48c7926217f2462c92b0bf9230e49685fc8b0324742c044fb921613ea1e0c8d907810bc646282f0916b231c17848b391860bc2125c8b504952116459824a8013211400448439086002241dc83b0011211e42380089093212400454f38c661c42a32c06128c953c60359482a87f019ca1f437388aa0dcaa2ec4a328b94fc60ce93f0a79b20449e641b18c9a06c2a00c80f28014f1e03393c6a71307fc9c4533580f24cd29b9c68526e504460b781108f2f20443cb42578342095a419c80f106520de40788369073203c41c41e9833e07a20c1c16d030507260ce81c8838f06740e341c3833a070a0e2c19d0389079e0cf81e68d9f204c3674823901a208a410c80d1041123e22a848e85ff068c17f41c1833a0702413c80d104d4b8e1fb92e288e7114c239534b80ee4d2aa58c68d29614dc603b9370a6d301cc9b4538388564e0a9acc45326b114a62948472a9df0f541e7836ca9db53a404754eb8b06174aa74c00f028d218e43188ec8c3b18743944841845a2102a5cc21b29714d56346835b26a90a3e036819f042e0aa40f4428985120f1c14754e78e7a1de2a72c09b01d1538e39e877c88c700ec23154e1803a0342a6fc4d308aa171c1b954dd8d8e1c3aa6bc06d29ad51b61b38144a773197ca3652f785ca0b9c159c42925ed07ae10d806d033e4ee434582b3057207aaa6dc06d04365132455c8dd115551fe0fc947e83d707aca6cc34d07c1535e10b808ea9ab08b404754d389fa14caa68c06901214ed69da86a6a99f011426f9414a99b1b1c95f54cb8d0e1b1c31e534b833e0da49a55425a84a1a9aa64c5ff0bb5531e27e854c8547067c0f581e9069a0a8aa26c19f2899118e225864508c553169828432a98750b43ef54c1832e0a5c0e9544788961914a2341d5832e0752a3fc1970ce251fa23dc44d066a11eca1f54bf842a0d5c1d7543b832e519414b943a88f722ac46e88ff08f507b603b819f06d207b2a5ec66f278952ee30e86a6a973067ca5c533781d6009a497c19f06d24cda491c5b70bfa248c4ba892ea9730d5c99b54278cde509aa26c68f289952de3648608a96b1d2c9ba540f80f2503aa59c5930c1152c622a80790ba2123aa57c2310ed21ae2a56c173295710c40c954a989fa1822431c97b10c525564b58954a94f124404854a580820252a51c729115623744ad54a1808a024246bc98f11ae0f02a4fc44705cd513e341944ea93b18ac35b549b88020cc2a4cc78b0fbd525e0f780968c37186c9e25495867250faa49c19f266d52460208090a873026ca1c548f87f60a12a46c233012d5226020808ea8735224a1c548ba78a5226074948790ce23eaa42c6810d6d514e2ff85d291df23bc4be806728a5520e01f808ea90300fc048547f86720752a36c453009651b2a3ec5cb06b60522a3dc325076151e61488728a8ef13f42a853cb832e4f2aa3ac6c10dd951ce0be80d2a83305f4a0c547182fa064aa07c68308aa1344a07536985524da2a37c44d0686505ca1f942fa85e23f2a36c52d08e551ae2928608a89f1964a2754698b9a1822a33c44b08c54dae22a868109a24daaa32c6752789518e0be804701a551860ec87e2a8bf0c941d6545d80b650e23c7c78f07c1516e10c83658ede1ada1afc35f06ca0f8249dc97d1276187aa2cc19f03d5515e34184c728ab196435d545391f24f1aa28c19700b24f2e33d93caa89f131c35a544d86b207aaa25c3350295512622594478062118aa22c8811119510e12a83e0a76f4edc4775441832e19ec1a181d4a87f065c33e81d4a6e31a149b8543d866a16b43f2543b91fa)) (q (ReplayFast.packedGroup 6 0xdce225805f032e0dca8b9c06b011d22be5968b77041622bc471843aa2db018ca3f509f82a63f6a47bc8eb11ed426e19285a2a0af415c7fe504d8896026c8778037209a23b282bc0370896026c82b505b84fe458a82ac44b020620ec82a50578a1a413482ac8ed08bd413641d8101028d40e6872903582a6426a4d9c15921d523de8778fda80074bec001411589be45b2001c00322b10236872917526aa45ca001c21b03de12441168003011a45148b0953b22f608b48b084d302b2461a046c003045a07bc10d8491022a4134828833928b6023482a41158006086c08a914890c34f143aa9424822b08b48b5805d092251fc45488fd278e05648c784d32305000e116821b03de12440019039209a4164828808d10c24152046c4d30ffa415a001d0f3045a086c045808d03de124400188f7206a13ac4d9914903de4614a37811522ba456c9e3864528b623e49cc8335267225140a594fb003a04243ab909922c600ec13f905a822b017c0f7811502960cd40ea88a908c623f49e387f920bb167c8c0411580be07bc0848463022a075282dc4610a0e0352231c8a311524ce447e93c722da118c84e503591ee000c10d81ef092226cc116808b011a07bc2489185206a457489e866f278e516c9cc8335128a052c00e942b20a6458a81ac4df206a137c045808d03de12448c2946f0ffa45e49e3945b27320cd44a2814b003a50ac8c490538c821d5c35348f7845a086c04581ef09a6132447b913d00be4f8c8b0867122be456c84c953911d61a3447687f71142459c0ea878b066a1f9247bc8f7230e057c9f190a0a06b1ff48a148f78ffa463a001c22d0436022c0f78491230a000c4d99053206a401447b91412a4244fa47bc19710c223dc225916c91ef026c02f946f10c245b401b88f6a06b12440f789b309be1ff481a5053a2ba218489e5035a2f221848a149b3a2f64514430d45b022b0cd40a44003845a086c0458491230a134c26489b327c6000c81a91611fea542407990ef11e2246c2b140038896450c84f8ffb230e065c02f803301e6026c87788ed11e220ec4308115000540d60af87fd214126ce8ad916f02be4f8c84d48f7a1de23b4450883b03aa0404a254373813600dca88421ba30a53a44d9837300da4b9410d903920aa0194a8780950052011401f804120a63f2c81a850d11ee416434281512826414482d94db0c9e41742329433127923de03288f684370dcca0f821a90c703a4431845ea5f3439c8728fe300c2026c286914daa2e03a210dc21b012d43868b08ff511ee456a10dd18529d226cc1b990e100ba01b4972821b042e453c8a581592299048e0918110a29b454c8a591510cde52049e28ff311f24ce4877914d0b361fe48aa50ef806e50ea870c06d25ca438404a8045007e548a870c21721c1413e2118449078a0daa1b9c373136653a4827809703de08cc87790e1229254ec8a550efaa3a453a827d54106e5229609b81351a110dce4528373209d438e09c847c86e7229482c94e91366025c81c904d06e641540f7822d2a7641421b9c37320ba1fcca1a9050914b025c8ac88a5136653a4871822d1366461487794af007e024400a90ef026e038c97c8cb2a95f03cc0f7950d1ff254ec7fa52f985964fe406a50e3845a07bc87390df21c60e2ca2d48a5914a025a878c86501d12296037848f0cd253e44d994e9230a07bc45290f100de53e4247866903de22941b9837129024be40798ffd20061fcc7fa52f9970204e45b350f1845a01bc048803f2a2643be09b8b80914b43ac86f90ef00be0a5c3aa81d3114a22844aa894529761ca24d9c09729d226cc81c918525f243c4a8e95150b3a40d4119815120a143c6a7a9059295e0dcc2cd905d0fd6416a4d9c9b321e2507e10f8096a1e326cc03692e525f253a48c2941f2a32011404a821b21e126ce4d98096aa0f0f0c1ba54f7aa5e03a2a61c045292b196423949b393664bee11891589367025c4d9918525f608b4a61546f8ce219f48bd52fba30a26cc97c94e92a3243c6a0f859d29ee054497d49b3812e4614a74806f25ae53e424789b30c4208b4a37804528ee11ca4d9c09706e601bc96b848f0cd243c41b881ef29020244a488029008a5254a8380f3013626cc08190a10952426a993c6810d754be68c2932725f254dcaa0c231012d4c9e993953f808a01bc048553d8076508aa9dc33928b5028e05180d2aa7345a48af5537a2a2126c8a75535843e54ce0368092aa631a04a4c5511aa2250eaa97c867108554b6a19847caa571694a94c5ff0a61549e27e853091ef00dca1d866f11ed549610b806d26b9548e7f190eb21ce4394a90c66f00c200dc47b943aaa0b246c47850f1a1d6438c3f990f0a64f4c9c03792d72a0a45bc2549186aa3f3f8c2d88ffaa327197ca695169a32645a43f89160aa3b01bc96b551b8a0202a2a8cd0eb093a439a989c429262526ce02f95191366438c1a19168aa33017c4d98339067643c24d9c1971366075442388a8aa2f2194433933911f6186e30d8460aa2b41542499052aa2703cc7f95511907623b2a87c217209d54360798ff3042e3fc2a74c06b29d24e42a85d32929f554268ad850d1fe9507ea0f917b095245b2a83cffd09523fdaa82c4b3094e45c2a81c8df086d5406a7d86450076251ca7fd33928cd53f6967818aa9f7191435354f98d12) (q (ReplayFast.packedGroup 6 0x101c1434fff80d252027fdc04301213fe63299393265e519a7fbc667038d3fc61e7828a90574f644154fe3842e025a7edc4e5012d36ce02284db012536c633381c4936709e40e24919913206ca47dc06f09aa024a433c8ef28cd1876021808e8ac300f4a33445f8ce207ec0e9421b85764d5a0f5d50b21dd04562c6879302210006000905e80071a3c9b34001800601b410d8491230a045426a821f0d0a13840f48291290600040799513011e3fe47fb8fff005219d4a3288f911f64ce44aa845f28ce157430e40018006045410f806d29061a140f482910436138426a84e90922461482680610ac23fc448c80011ff6026c286803722990006036821f0d0a07a41489483123201844d9951f1fc636c46d9847911f223ec99c886701d2054c0008fdb284640040ac8ff5064a07ac22183b09367018404d803701d24be443385b111f611e248cc061123226cca4384788ac3413403091850006045410f806d29061a140f4829104361384274849126e24d2c2b08ffb231a026c33c948a8ac341549f185611fea057c7ed456180c2158282ac0611fee50e48ba504d8006045410d84d500da154ca1b914e9fe3086c08a84d50aa524668b785b121c9045608a9158922f09d43658ff090c7108c224461b806e14342b28919122e4ce49cc861a8ac3026c01b850d10c5045608a8475000601b410b935d0aa50dce179832884fb1a3c0f4411584360dcc26985dd0ac204540018491230a453c036821726ba520c8bf8ff90eaa03cc13e4ffd85f64f324d9d0e51fee0174a72492f84aa18f2231c5ff0aa10dce001837322a2118c8a948af87f20caa395c4fd0a0a51ca1b9c00300da085ca448373088e520c0c9818308060ec21b9c00300da085c8c2837301e64134001806d042e52249ae821b230a4604264869103d20a443958ffc86e7000c036821729124d7410d918506e6000c036821b230a46048b484c90d2224bc0f4829113661cae3fe87f722ca456c84c88af0cd61d5439588eaa09b520c7fd4ffda9063ff21b9c1150ac20dcc8bc49b39366458281cc6070a9d40d6315870e9fff01b49ae94831ffd40163668ff18142095a47bc255049a1c5a457d1692932459a2b0c56122f613a48bc456189a613548c3437380da12442699151042e4d74a41918b06e63fea231c7fd0fe2452ca6d915686e71d5413ed0ef0a1a44fa001c00322b1037e33f86550ec61ada046c6550d6d000e82f8003043612448c2808d09d213542708ff1043602342748003231e086c27084d50922461406f867d278e23e447f9339115609f4079837308c61584020808f002a50ac9e388f9267222bc0be947301a2141c13f845d0c9643b4a0c815922c522be6d98db11fc6056447b8ff48ac319f49e388f9267223fc45580f308c623ec48d88af0e9e1dbc2b0850b2146054c87648af8cfa4f1c47c933911fe22ac0798463115e42240ac8153213237bc6f688f7888e0ebc97b83b0915f03cc9e388f92672427a231c05f00d653c48b9800f0052052ca1183352002075c32b829728de3ffa1b9cff729e243940ac915b283240d213ec0df230a086c24893c711f6246c274869500fa512c97d943b212e141ca0b803f290609f400a947284fb086c27084d509d24f542d240df843613548c1408d800602348a49185043612449e388f911f64ce448d80df04fa461c26f9171295e3ff401f9483002a4d548c8827f029a0344283817d214200ec22f427d892246149e388ff115619f4030827d088e0ebc19a945b03ae1a7414882df06e6118c13f9177115e142c8cb48af91f24ce422e4463a78e23ec48d900522ed0dce26f918e84fb1244a1d93c711fe22ac47c933900c243cca3f915f09be43848ad864508ba141c285905b0299037e10d918508ea01f42ee84eb008a45cc06f90eb0b6205648b08447115e03cc0a98ffd2832428206fc7f72286111c1d890f302a642941929198811b45248c2821b0006023447b80df22f6134c8c340df822a116c248903909a6439c231915d088e09f406f909d283246247fc40df8ce2112c02f8197020600ec1b98ff922fa4e3447688f1114220ec48d81d503ae1a8406f856488c7017ca3f87f920ba118a81cd0e922f201bca4191891ff523dea7890de811b017c0cb821b09224614046917b00de1324a41808f22e23ff482b80290082026c28690eb20aa4282046d185043602348c1849100de1324a41808f008240e447b88f112364016a579004a00701bc047408d8fe2017c0cb806b29e245cc046800f0296450c1ad904d200546068bd87fd22b9450e3fe916aa283142c9c6513faa0a159286fd0df2282134c8a150df822a01ac0cb805f21be134c8c0917aa1bf017c0cb9187209a3fea08ad0df09a6045286fd179099245ba395c82911da2544395408d825e460c26491710ffa1fc43fb808d22b5425e9e393b30ac53fc68a09143227e0184a1d90df0b6211e447d891b295e3fc40ac8153227a506484b54af81e64beaa0bcfe32a3e056445784471fe94226844803b08be141c285814d04fe43b284fd09f282d51be3b493a2a82f3f8ca0b9088a897086c27084e922de1a5403e943b21ca16c40ac915b088e22baa1dc06b29d950ae3b48552a84b13f4297541f88560f829aac50b0c96117297dc50d0ac546260988372a30341347fc517d8a0e142c0a6827f22f9) (ReplayFast.packedGroup 6 0x396ab0fc073055256d28b1c66522c527864f080b3145d58769709392a13f1dcc117909eac3705bc0b8819f00f6009ab0cd35d0aa1585e303817101de0ac42a656158c0e05b40b880d701a2012c297561381b6153ab08c4472bf95816154807326ba5812605cc0b2bd9583e8b181c70642169a605cc0b01662e9ab06c61503195416a828460ac1707eca0456098d1a123ab03c64103f61a9ab02c60703d21532b01c607012e5806269854cabff183c1fb881c9c6304fc3e68e309bc34b4421b41e980f607a26b5cd6b1bc203c40798d8a9bc3359c07a8dc49ad735ac6d480f71bc157f60b68192abf701bc2a755f98c2a50649669380a1d3127c87455f782a635ba35cc6550d7157d633e847e9be3054c6f84e6f9c9e38641e883d71cde0dac19c80e3194936be09a80b31b5d574632f804509b65742af9c56f012d57c622a854cabdf2dfc58980bd167957b65848b2b017a2c7aaf5c73d058157a630380df0a99579e34286b6a8ff1854a3f5341a6821c42a32c65528ca1c4aaf2c04d0b515636026958cabc7046464e55e1817a2cd2aefc6330e2d577630b86070a99576e0278718abb3016c23e509b82de05b4301909b0259575e32f95d0abab05bc2e48146aba7197c26b95d18a4e11caae7c62b0e2d5736425861eab9722a447e847eab93137435d55c78cca16a2ae2cb3d176e02d463e55c3808a01042d255c18c061692adfc511096211828b8c67f22e156f626c854cab770d5ca0655b98b8e0dbaadbd4a303a556d60b880eeab67104c21b4eb59d6a143c2858dbc9d6b37142888eb4898f13242638238934f02d44d355b1826e062206cc40501b156be05e817a8de31bc437e863cab5b197c32e85a2ab5710dc46a88e2ab1b0c9cac655a988a6115c29746fb8df61bbc31e47b18f561ec431e55a7810603faad2c6a9090e13aaad1c0cb030509ae2ff85d684cf09ac1db8266ab270b4cac955a1a5964b3c210956b031a1c6c06d8554a99353242aa559f8ada51daacec3f3016605eaacdd24b1f4e12649365599892612ac7bf5597895612a47df5595a4a23e5c25b925eab27076416155918b86153aac7c40b1045451e1f3954e9ebf3d7c8c881fb228d563633281c8858f122c2aa42c3858e0f3c161558b80ea123aac4c7010a5d56060ec83708e771cecac0558787220e14668558583b253bea7782c0ab07214c2fe5581885a20e2963d2c7105955fe1628215059155f61218974aaf7162c0885579816e40c2abbc3ff267555d63508c42aae701cc0f35571a926154aab7d4b125ca0db2ab6c7252ad7108430a882eaa3b0dfca8e556987da069c1ca8318aacf141405455658cc20712a72c11329c950b6316942caac7182c40e5561901e4d6a085c7930215557e3e1955d92e64b8aaadc801132620b29a6c0db26995566460829eaaaf01dc0f341c38cc2070aaaac809100e3542460c89311810c561df8314aaa3025c3509550aaa7070c3328661104d55460418fbeaa9f090c134554d88164cea412c60b1049552e45c88cb04d20efc18b5549908e2472aa3c6ff0de618f2a87c6112a1d551620a882caa2f1024215933b106e20e437b9516a9171024a455543836a0ca2a9cc2f3065954de437881aaa5f1ee40978370a8331854a0c55238dba10d4a90d2ed1039237646e8512aa3f1a84401551d85d64c8e1f893231035063e20c8613027e1f1c0c783472a33235444755178d0e001aa8ac2f90b0e0442a89c1f3233d25e64298978aa23260440d550f8f8620b2a86c2850cc2071aa85c6a10ec154261fb860f0da22072a7ac1b5065553c62c185d4a9db122431e54e58f320cb2a5dc073004d4bee31292faa95f15744c7548b8e064ceaa43c079268926364c6882ea8ff108441692cd031951ce34387dea8df04640bc54658c561ad2991d323062d512e1e78286a87717e428c52bd8f8a4af24c9c84d132550e621282c4a86f1644304542b8f9a20b2a11c139068d506620d87c51059505e17588d6a7ff455c28953e38a2a24444424927924e265a46ec8dd13114f6633281c2a77b197c142936784a21c3a9aac04f27ed4ca632e87b725f718cc38752f9809a070297bc12f0f720dba96dc1d9057d49861d286bca1ef1ba48184f678cb6070a7a3c86d1121015e02b8f6700ce01947a34f6780ae3d9c0318f4c80af015c02c805b21ed463632d918b808607128c4c4d52a39461e32b865924c1460603892daa2ff19f40e9410b82160bfa8bac55d22e945f63b386b8a2f7199c26b8528843701cc10d5179809207128bac8ef08c145c63b393fe84530134114516f8ca615828b4c04d0cca0c9c0e351678d9a095a8b2c42b106d458e1108323038d457e29c85c38b86182222fc29708bd21863358860a2bb196426c8529809614a28adc51922af244446351518a8e18228a7c17d27d508a6114865b229b0c840e3513f861a44fa8a1c65308c144fe32881b2a1db0c2c61050eb89324f12874c675005603dc9d850e78ee61af2872c4ff0d9d438634186b8a1bf0bcc1b750a58d06131ca0942a380f60a8a851c67700b203d414b8089277a074a84fc4e30d794276341885f89a21aea0f4c69103d1030641d885f0181426623093290d4d425e01d830b03654226031833903a9417633281c6a0b71674197505788024c3282ac65b0389219e327803b10cd41361198094a003)))) (q (q (ReplayFast.packedGroup 6 0xf0c09a8187111a2244465886d0bce41f2881cb731a4e44062ae80faa0fb4cec6948cab16e6038c30c85570ad6064c69180fb01fa02ac05b8083030631d461b8113051a06940da8cd906fa0bac1f88312a0f304d40c3507582f61d6e444898b1039063e2b9861880ff063c03f84272202348c2168cab16e6038c2158cff081a0f0c09a81871122223c43688d501f602ac05a8be1030620cc3dc93a10eb5393e2ee949c831f063c439c5570aff179c30c418f80fe109c8808d23085a32ac5b980e3085633fc2068d250c2604fc0c6888f10f623549998e4f20ea157469394010c321ee42ee85bb0b7e15fc0c993a102e6063c0b3816906920bac016811d278e4e644395075884e4404691807f1c9e10342168cab16e6038c6928613031a2244436842b19fe04fc1e181490326348c07e80fb21fe00ac04180ab016e060c63a935504f644647fc91849c9f109c206842d19562dcc0718d250c26063444788d5112221b42158cff027e0f441e1880f0aae03f407d80ab016a2f840c18617029220cc3dc8e4f208e4de429e92ea9c9f05843adc34702520bac66c407f884e440469186d1085a32ac5b980e3085633fc20683d10786203c38d87391062349c2ae8e4f1a4a184c09f818d1122223c43688bf109e21ec07d80fd05421d6c05580b500fe2f840c1814902264d5483a85430a7e185c82090430696411a83ac6192252177419d81669c9f2dcc6918d270aba32ac07185ad0b06182429d85450a9241e42ed906720fa19e423b82e305ca09eca0688f904b207bc8c293f71132393c83a5101884e10b4655842b19fe2a7454c840d07a2203c27e856b0c125704a9394d70e361cfc39c88310e8a1864aea8d250b1250a40c9863d026a033c32a865d05c6440488187eb220957565b980e30c26063444888bf053e090c63a80cf0325535ea6b8550ab830f4440786090b1e1862adec70d267554d62b694d2a9ff02d40bd54d7a7b601d42a6549da742059aa42c3bf081e10cc19b8298a8bf01b410b8092a793012414181c8918f148c304434b8cde00c432285e32a5a519a1a4c34b07760d221dcc3b9118d45be99c916ea76b462426a94c3272f13f49ad536f8b8e1f8a997c311036542960338860a13708841965097807a53fa740c0792ba939f69da81d29ceb15a49fc4e6f82de05c450b8a15004d39063298e409cbf01a42a74e1580ce3852720c03d1c8125ee033897a9c9f00f432993929c8f1c140694e4580364f22720c461265e4e4a71dc4d92bad38662a582be9c2b19f49b74e138ca6425a6eec64508c1368626195d69b3b130c4a5c52726b10cce1998e8c86cb01244a543339e1a37741998d9d1c2607bc32a827b2c42389c024876f06ca18ac38993970ad21af21b2c65506c936760f786550ede579a199c76f0caa07bcaf383331c2a363c70c8d732bee0ccc70c876f0caa07bc1e883d71c8235dca428375066607bc3b78655290a368470a945f1b39386619981ef1c3238ec6bb8e41809a588271dce150ede19540f7816f0c06521471d909b0016051c2e986830d6d38ee19981ef0caa52146d08e3b1b39386670a876f0c0638642d38e3b83de181c85286bd01be56f2713c0512c41386670a95c09bbb3c34b088ddc9bdb09fc29580d69bbb0ccc7138ded1bba38626f6cd811bda364a713c3331c2a07bcb10804d1c4e36046b7815f1b1d389e7138eed02c23a7a713c2031bf2057474d4e15866607bc30386172c223854330962104f6012402885311c7637c4b028e269c771dbca4e96269be337c46c98d7b03f23602713c6070c2e38540f796210016586270ad6110c2e0ccc0f786071aee58147138d811bda38546c94e278c2e07bc19996111aee58143038e271c2a3862713c61703de0cccb088d772c0a181c6ee8e158d7213442a74d779c4e35dc6bd81f11b01384e72581f31cd5381670a8e051b2537c66f88e129c4f389c0fe81f71c75389e72981f31c81386674f82011c8137761018ddc9c2b385472f81f31c8d38560fd82011c75384e74f81fb1ca538166bd81f51aed37c610181f71cbd37b60ff82031aed37766c981fd1c8d1ae63b786850d71252e330828303890cce746894b066601acb1281ef02de3a340a39629012e17ac30c962b26963812199d62503de0ccc0208e8103de025c0f784e709aa57a24a5d54107b7139c2748618866737b40f7833307b61384ae043db83de58946f894d70caa181ca9a809300d201bc1ed894b1c9d0f6e70986030baa58941eb83d106d60f6c19c8e15057e39f473a8ddd0b6239bc5b54e158caa181c4a5c94b0aa9384e0f78e1503e23864b148e129be358940f78e271c8a37c4a6bce1d1bf2054c74d4e459d1a250e34289429be3010c6f88e4502b2384a6f8c1f11be23852713ce8d0ede13a435e4dedac4a535c0218ded1c0b381474f8e4703e2397a702ce0503fe07e471d4e059c8207d47294ded9d1a07bca928e051bda38746fc81532c063a6a6f6ce8d2a4a010c0f781ff1bda580c0af8e449c0b389c70281511d3d580e30b9602a9af58940f78e81ac5a3a7c74096291c8e07c4a6b8e5eac5b3a34b1281ef2c5258b40ff81f529ae394ab16ce4103f2535c71d562b8c06025c26784e50ba558a60219620ac4f1dbc32a8712a1c31dbc32a90e0ac4b57f4b11c4471d1957ee03495faac4309ecab24df19be2) (q (ReplayFast.packedGroup 6 0x12042a656e9add23dba79acf2d1e6607fc79a572d9d623c1c0ff8e4cadbb5b74810571381065c4ab95c0692e4e023ab94c6810fc15c9e00680eeadaf1c6cb6b57258d3e1d7ab91ce4f087a03e2b90c613084250ac09f9404ae3f1074b81571d8c4a1adab8dc55f01f95c66468887e9057105c19d829310555c5e8d58f6f03fa4522b8ac8871c9d5c4e1cf8f86ae2348cc89881551f6d5c3e38d8838ae1b03f43af970b90e22592b84c24d057e4c8406d871b259b4b34b065707884a1122b82c06d28b15c0e3929679259b4b34ab5570181063deab7fc15d24655bf6a069172adf7032414256f9826a0d1ab7bc71b053d58ce39c9632adeb02acb33564fac9e262ab79c3a3080206d4b4fc2f32d3d5bc63dc812f06e95bbe30a9380addb182c287881cadd74f542ea56e99ec207d47df5653881e594ab73c3eb10355b963ed8834aab31c94aac56e391be10eab61c71b2d855b86a628174adbf0edc21956dd81e23e1ab6dc1b505b20a223a3c74726e95af68a383e711725af2b6cc66106615b5e3dc88348d9f140c39f86ceadab038c83656d3890213b2b68d69b29fd5b3e97f8006ad9b0f3c14656cb8f725002b64c73910715b1e380933aad8b0fa4a7f56c381b6567ab60c73929ad5afea029618a5ef586497b818aad7b238421c534daad64d34b0656bb8a22481a82bc9811102183c727881d01561b4482b56b9879a0ca219fd2cf117a0cfc46b56798c2a59e227fc4ff01f9024e0348092ad6f0f5419656b5ad364bc2983d30711215ace307881cad630ba446b56af883a0632b56c98110394cde0769336ad4f183c1fb96a702f15aae11b806d047d5aa6071841d2cbd5a9e98e92e2ad4b451cb51c8bb11095a869ed800b0fcd5a7e0948328824b22f443f411f823e0494013568582da13f4b42854cad3b4b440c3569ba60a10e2b4cd2d108715a5e209839d1bc24baa9eec40327b95a560718186ad2704e40b3569187aa0f1c195568f85ee1e5ab46c0db01f95a2e28186cead130bd401352f388024bcc98782f70c795a1e23396450b450cfe14c833f030d1d6e1fa860f0eb658fab31c3650661239e43d816890a31f64b3144ff90a2239a12bc4ff0a02095ab42c80f26ea182434687910b9a1f92b0ac6072c2a14ca497d30f125e0f82b41c04920a95a060399458acff4c1421d567d82520cc2b3dc2f707c159e6071818cacef189431087e4ac7358e4198489b929e226aaf8c4572be159a62009668aceb37849c056738f2218f2b38c06d03cd59be10580ab034a0a32b36c0f3202959ae233852eacd30a1c18dc31b07c1599e0948182accb1d1c31e56638fa618f2b30c5850b45597e309818cacbb104c0c6565b8ad24e12b2cc407019e0a2ab2bc0cf29a559560719078aca70e1421b565187d620944ba898b077a593e4298438a2070b640da9103065126ce02489b2ac9b04fcb25c6130315592620081b505b2440c19852fd8dba157497e9562ac8f262c42995c0ac8b17fc2975643880204a4b20c0cf0305558e36e9562ac7f183cace477785a61cc43bb563d925a183c98e959cac770e6421d563987aa0a32b1bc289051a093417256358e5e1cd431e56338ae21df2b18c0b72b4d1cde24085d88e631cc439b863ca2eb157c8ba562f8926509a30dc4930c350d2e24b834aa14b127485256078ce2581a151c6910545218624e886083d712a40f5519389fa464a997c651265d43ae02d90eaab63184cad855c98cb25722a37c3ef28dd53d620094f48e57011c3954ff980e2051a22fc05908bd202e01e8ff88d8b202c362458188a21602178c19b05e122d60cd88b49167066c459424b8332092a422c199108913ee22784faac370fccad756198c2a5862a15c41b2855393e1fb8e4ea28700f48a146b984321ae28bfc06722fd461e32a91868007172c001493d80ca24f2977c3eb25dd4f2633093c8a9971154b0d4db180a236c28c6c22b2319530e27094c2a5cb01ec97253f180a24fc29ddc42726f6532c41b4527901a149c28f93bb267558b621092cf25961854b0c818b0f7204bc2eb4315862a098aad7c60d2b5d58ae3068437260a56bab14d35927720a12b13c127030558964c5885326fd5866210882ca9cb0fdc3078881130205e4a7292e2ac2307649f2542b8c2250aab02c611082a1f0c96395c0ac0713f42b58550abef15e430c55e987ce10caaebc615259e4b2c0c5833d105953fe30694feabab1a342e6848ea327464c29855c1873a10ea6e5cdcb1b921822973c419071604d40c38891111e22fc46a92e6a97715ac30c5377a6ee062aa4ec18d1e8e03f2975c613026e062a96dc0db031944a621492daa2070f541e281b5050d41f616082c5013e52ea727c60f02f501fe7278427081a10b46558b7301c644a46928613031a223c999842b19fe04fc03f83d1101e41f439c857328021dd43bd86190f721a042ee85bb0b7e1f942be84750c4a1824053855302924c9c27e800b27420b6411787e71fcd41f66558b7301c6184c0c6889110da4bac881871b1a4657549aa4e4f884e10342168cab16e6038c8948d250c260634447887b112221b444688cb085633fc09f807f079e0f0c05593551a4602d45f081830226393c83e535589fa15ac29952eb99562dcc071910301f6348c2ab84fd29ae14ca894c07f084e10b46558b7301c610ac67f840d079e) (ReplayFast.packedGroup 6 0x61962c48608b0c75f6ca4053a78d1a4e9ac30c55b01fd617e44788d530a161762f2816aa62b22e446a931504d1616eb77888f11aa1f14c28585984860fb41e058578c16244ac2ac7a11031614e3829658b0a30bac1be96f8b00f601c18b578d88425e32c27c37d062d61360648182ad7f2604ab156118852076421086152c225afc1b6584b8f424802183c8b907820c1c132581da64a1b1cc0e5787911a22441e088bf05d25e1c14c55bd881256f2c24c38f2cfe51bac23c40907c124c61bc8930b08b0a1436398438cc21c3ac20c01f003203bac1fc42b306e1cfc41a47238e461a5c3af583d8e9660cac1dc37d068d60e63688288ad27178cb49532ba65651bac1bc63d10a21d1441a57fb87ee5fea150c2cd084a0fec15057cd88425f32c1ac2cb03b210a4b845833859607642149320af6b1054bda5831899e0242c17cf7b202a03dc8f6582d90220bf41f0582b803a003c069534da59e4b2c9a6582987ca606ac13c3e908715b461f496d0b04b0fc4ab15823871e5314a375821833a067c11b581f807e034ac0ec6210e99600ec0188deb03710541c88436b0331c044105817a59e4b2cb06956b01b61c6c16458158f161f82c09c6d12aed5b9621596e4b023108c3d1c3a508911e763ce87a30c3d603e341863cad471c04a9a55afaa9e5a8cad7580d860a098ac05c1d9262560263a582c0a9df10a40ec82d1074a602444989972c3255ac3dc871b29dd60261d282d108421854b06818b01b604bcc049128ad5b4dfc96a88e10bde5ab215fc41911a24b3c1a281870396036c15f580987aa5842bced79d11055e0e0559782856b103caf440a5856a0292c03c87d119d212608b811b1091236e46d898b10314d0632e9340b00b0d7415f5803a59e583298dd2cf25964bdc1ea934c8543093498d8991111a4d3214ec2a1077a0a72c00c65b051141660fe9058afff22244c59308ab57183c4439308926356ac49857fd8c1e51ba98dc3f70c1e22044c0931aa69b10849a657fbaea24c74ab1564d88325932bfcc6210f6d5fde4bf8912a637393c98d881cafeb1ee4aa24ff780a23fdaa8cc13f0c260d1ca8c818aafe70b54b8357f18cae1edabbad7750865221e4c4888728dd5fbe0078017011d207e30783f7103e393abf6c04920b95fae00f801101a55fa622c84530b455f9e024804706515f96a5a87b9068d5e2ebc588deaebf0f9c132509ba1360cc2b32d00b2ebe41923a0c7412cc95f8e1f38268afc31b242aa57df826a441abeec32d009a0caabedc01500160352becc02100260342bebc6150842062abeac4050f66209aaebc4212bad5f4e01f945eac1b1084b06570bae1603f2be8c2d3075d5eb6bd680430651450e2489142af9f4b2ca0c56858e965a12be6c43725a25bba8a9d15305915f2e39e959eaf931b7c78757c78be216eabe2c253018a546abdfc0ab2f7d5f0e32d8657065d5f0624096eaaf7f044c0c157bd8e36036c1614f479e8e061aab8d571058518ce319862b0fc95eee43d888eaf73119c2d257b78cba1c42bdac8e9105d5ece0d0819f05815ec6281935aa7eb0fd436f896327ea20628e3d1c72296098480557af8806599cbcdc1292f355eb6194979903895eae3308710a887204ca2147438e861d2431e573787b24e5ab3dc62b0e210d0620d86152c320d040c5516f902259ea8b3c4a929f645bc4a340a5814a459a798d7371e6203c407a900caf531e6c41e57a7a912520c0c154238f8e508abd2c5830b52169c2f493b8af47162c30457a187ce10e2bcfc88f2f3b21ec0b354ed8aa2154c28194ecaf375e648bc8328a5ef185421092cf25964bdabccc3290cca0cb2bcbc73909fa15b4a6b57958f72176abb2c8b50c3d1cbe27e856d0aa21cbcbb257938486556620e80e32ab259e2bc8c25707c15bd620196f4af1f3d1c07c578daa1e265c44992eaaf174b2cb0c5789ad4609a2bc3c1cb06d95e163309324af071b44a9a5781882a10e2ae6d5cd035d5dfe0388144aefb0e7c041816aaef701a4047577980964faabbbd3db00164faabbad2ed25c55dce2af80feaee31a7c3b0576f873e05a2bb6c68d0fc15dae20e88bd2e1e0a7abb4c68f0fc1207e444881eaecf109cb644f579eca3d5c0ff8f68aecb15b42a887350c7a1bc4331852eaec718042d256ab818609fcb558026905719fc41553778c264ddabb0c24d05960a1abaac73f2ea95d6e9ed800b27a1544e02c81d4a2a7524c2aa513ba276454ca898f78a2775d6c0fd820122752596041820890e321c44b2876083cb559c3a4802703ca0b224b0c96111c95d7e0788f70a897512c224575d9ef6468c0f99158aeb73d640fa8f62ae8b1094ba257598d161d32babc839106e1cfc42857558e8a1ec2b5fc7b9025e5afab8ec6812e3a1f82ba9c0b502ed5d461fb94feae9f1c6cab548e791ce223aba6c7c328fd4bc61fb92f0ae97044c0b15749826a412ab45d5472d1618f2a02c4210c2a5014ab55747892e3e62ba2c2cd08915c262109708a0af0fdc82b574385e60daaba0c0850bca05a2b9fc17d2c915c560559714ae7b38e40a78e10ae773dec85a814f220d41d61fb860f20e93f3e0a98f44903f262c40f4e479c8e0a12798cf311f9e03dc83357399afe39c41018e82ae6f3cc478f80f31ee95cd627e8554ae6718142aa573180d60512415c68110690cde19b882aae5f))) (q (ReplayFast.packedGroup 6 0xdac3f98e551c3e3a546fd83430b6a335408c8bdc92d325a4453596b82a237facb3d96732a23b2acb4ceb10fe63c6a75bc53f1d6d659602199653261659e250994db29a3a72cb2c4912721658e294828ab2b708ac1118e829ff701bcc9884911ff564c6111822b1d06656c1138223042207bcc9859619d2a019c72a595f8fe61fc474e5931b2623942caece710fe63a2ac98c8a11ce245b470d880f0fe63a2c3fe8e7f29be172c73b99310fc5656e1138223045623b47418e710ff23a243fe8e7f0b3639cc32294670b3e00ec6fb59598d123a1acabc8131022067422986670c79652e3fc87fd3295653e755994f32ab1fac74e99538b363aa2ca8c7fd329f1fc4755594bb29665363f98ef6b297166c3f98f14b2933a8cae88e98aa0b3b3475d84991b29159e285864b2a0a159aca3c3ff1045651633192d8b2872454444961ab28365045cb86e91715650637086df171964fe33f868b047111fe03285b508fd64f63a986c104c21bb2a94d5290b5164ee19093fa9cfb19c473e593988260f9417584330526237ac02c3d5300964de09a938106fa5e7ac95c0310c96519abf6c3232fd9649ec93992b1f4564d60209390b2670f5c1e8836ab2630cd4a1f592fb25e3edc0af8f44b25f05840ad90d2ae2f5c5c0fb81f11ec164b6185830d21b564ae92384af24f564a60ac8f54b24f649c7db849924b1649e24a84a31f2d64965078a1106f22832c91c2253239648613c8db0b23f057485e591d84f25a0a9e1c67d2785646e2af85591655646601e913ead6b0facb5a52c7882a18449639780b22f01b4a5248e991d25512c8ac51104c2319ac89c5ff0b45644609685aab1c30fe4c708448b21f021458f544b87f6512ac86c3ff104d4b662f392d8ac7310040da9638a96f56b43878813296d511697894450315600ec01843ab2171a841c4880492e725ccb73590987d61b7ca9097a0b20f0ffcb6350e58dea4392c82c7070f5e209a828c4212a1d3cd679a9050b207214c21d57538c1a5d4a1a5c05b06954cbe01c932eaf6700bc8c2507daf6641f218ac3ed0629568630a95a0aa970fb4aa5556f80f255ba135c35304d553161f494c4b05b05bcc1659018b9263c27c6cf8d09523ec2c7fc3f5103563f61f9817aa98b53140bd58fb9eea07cc8ce58f98b3a14bac7bc59b06594c7698e8824b1eb104c97556af81c65abac79c6050aa163c603c848eb1df005400580d0b1db1a4431e58eb8b4e16943da98e9809611cac73c39d164d63969a585d2ad1718f4128968ab1a763447c698d31f61630ec6185a8b1c717fc2d358e1879a0f0c195401d803a003c06a58d5833a635289dce711d061fe4744431ba2760c6c7418d7f03f63942c6fc6050a995f9ebf393eaaccf100cb3341238b0e048ac6ec08502d14f3617b93ccb1b712c492458d9850e012406958d787d205eac68d8d124a6126493b58d583420a1ac69c4971f35634625284b1247d5e061f59780b19f0f9cbc058cd8cae196c19558cb882a593ab15c3f32c55632620287b1104d577e31295deb18f16942d387b508e563160ce819f047562ce0ce98b2b1874d6419742f588e6004431e412385ea048ac60c6290c6e1c5a8c5c6612315573e31095ceb17f104c21c58bd808a11cac5cd359317162ee3da832aa79b1eb49e658b98b4a0c9c2d158b78cb2168a006c00d001603ba605cc0b016a02dc5ce58b591c22604b7356bbad764892c59c19f046962c6440961aa83f49ac94484a51f494b4e75a8f0ca34f144463e516187d20f9c1f58bbea28b104c969431f8086024a18dc31f06353d6e40782f3283d3d5e8a291611eb607d41008f56a2c3451410181f91ead3d6e7ad81fb227945168a2916103e207f47ab5161a34e07cc7c25145a2c245140fb8f5ca38b19ac353519fa38a466c8cf82031ec547168e28f7903f23dc28e2c1fb03ee4712b71d2cf2dc562be1f383eb148562b6b268b64b157160c9ad85390ba962a69679380b14f100c0b69689a61e5a241f058a58e0a15b4b2b58a38f32593e1f5964f2dcd62864c08824b13f0f9c1f58b4489ff13fc21d589d87162d92149c41d05255dc62ac9770b137586c98297a0ab5f02f437095aeb133107497557c7af8e244ac4bc44722d5070e6d881c327f614dac09d813066562560d39158b0734df441156b387ee22044c08e4f2d6602acc1c48d3b0a20bacc2c88d2b0b7178c09b979f25d50d16306946e85274b3c46888d7030e0a4c1a2441b8836616ac49c5832c5962460b696ce8f470ff43d1585f8832617a992c6552649623e1c58168b11b0fac96a588b884e20dac44c6650f6d621e2158838b10b0e941d382fea0b3610482c863cae4f01a4b938090adf706dcb7d5883894a516ac3dc36130f55b76b6e90729263103c4985881807e4f42b39c01d002e03ba837d2ff2ce6182282cce45004203ba79acf3504064162828d05120de080479a587f8346008c00c814706e961f629f937aa7b34f640e18820b0f70434c3cc79305fd546620c95189327264c4015641880e590215fc135057d589e20380c92c4d4d1e03b9346b0ef038ca4e5679883e59e298dc6b72275236e214931a8607464c388425b87da096c186830311b561d696792eab0e71b7cc2a5871852e468ac37c3e5062d02b612280ad04d161b636f92eeb0d709fc171586987ca10e2c33c3eb1039) (q (ReplayFast.packedGroup 6 0x2044407917a9cd3114c0ce8667102618141ef93a71cd208843f58e66aba72044407976cab1b125ca9e53f18442367a8bdc68d0b8e1f7a76ac7eb257511ee3218e88839301441ee83cb03910886408880d08f5015e02b82211d1d2a5e408880d1daa1fac769847b864662220e4d17b2ba60a2a02bca9708f63ac402b88131022203c0ce958d0392115431e86651e024fc42e887dea7e31fbc78141c9952e11ecac699571cc207240f78ecd2a0a4fc4bd5c811101e1f7c3f085ad066a50baac6d58d08f62a5c73081c9047a3ac402b81ef101e18849f8868d0d0e3b3477f97ab0fc60cd4c078dcf21d23b7ca2d84a33263185c777580f9dfe3b340e481ef301e378c4bd8491093e54142948edeb01f09e4024809f01aa15acc6f57ab8b96058477753f188f62a5cac68eb11e06204440687ef1e026224193815b1c0d2a5eac68eb103920f2c1e983d9044a2a5c34086ad06da4fc422493a0ae531f0c78d53f1833a196ca8995bf1cee128c24f805107ba0f2c1ec8efb1dd616742cd8e3b22ba0cb414593f0ab7f2a3c76c4a97833a196ca8982252b1a3ac402b88131022655c31e8e771d8a1264adf8e8b07b20f4c1b681ef101e39b419d8a970f8650baadfcec5093207bc408880f0fbe1f842d685cb066a2afca17d42f2785563623d81c91b2a08946bf55139026204422a980e88f711eca135449809209e43f354278392369a705c4a500b6509a349c7710d2511ee7058eb100ae07bc408880d101e06743f987f91e321994c4483272ec63fec23d94470962512447688a12b1a172c3f187df066a19a434695131cb156360ad8e0ca88f204c30283df1d823acc98cc455274d3fee3228ec488f7015c7058eb10ff23c64408880d31120c9c23d815b1be511ee252805b2ec607bc337880f32d2172c23d87e29c173ac47fd8e0b26321ff4a0dc7f91de94c662d090e382c2056c7014e0b9ff63ac42cd859d1c15414e015802d1b59382e3fc815b1c153fee7588ffb0b3607243fc8d9e9ff707243fe8d909d6f057c6b84e658fe64aea55fc1611cb911fe3f5995332bd015e0e481ef10220f4c40783d906d611fc11280571b0639547508e1f0ce22afc7558e651d6e3a447fd90531d2a1a340ab87e90b8e3a727fdc811101e53ec3a7869326323fec75150538ce201644a288a12732438ca1f4eb78392360c1128ea11cca0164409860507be06742298667274e3a54a1399570d0e3a9c0ce8453102618141ef8667274e3a5402881c91b0608947508e6503de414c75b8ea8a0a719c432187f7214a1a9c74e8e990ea2574c7514eb782ae166c74e4e65896212947488e950d1a655a55fc1c900ae360c70f847f044a3a8455f87eb1d5256340a78dfa957f11fc11280571d4239540f78e1f283622844a286710392360c13d8abf1d4612dc8294abf88fe089402b8ea11caa07bc70f941b11464ce40e48d8304f609e47518dbb1cca3a4455f84b932a92afe3208e551c3e506c45089450f7219c455f86a71d6e3fee3a88ea69ccb00ac32095be9c471444230405788fe089402b8e651c461fcc02b4693902620343494eb78d12655c75b4e65844a07243f98d949c67204c406874f0ea2365c349c27b2f55015e23f822507b20f4c1b581c91022203c02b86932eda368a349ce330d1a1a4a719c45510262044407819d0c7a19947118e650fd2171c7194e658ff23c52719c811101e18043f085d69c4705547144e178b8e1fa202bc3d907a60dac0e480571c2d388625284b11d65385e408880f1c2e1f846d14e1782aa204440787e11c65015e0e480571afa055470b40578392015c3438da30d27055471940578392015c23f822507b20f4c1b5880f0d26399419c8d751c521f8c71184a50cd218042d685d508fa23e499c87f91c5e166ca238e209ccb19a411281c903de18040ea88a911fa39942d685d51ff6388c0aa8d889ff7072423e8ffb094a38a4a8281510b3a381a7fdc1c91b2a35d424b81511b0a16746b84e65901e1f8a654c1551b292a1e77784a51b2111fe1ec83d306d607240f78601047a335454386690d5619fc34185db1e36015c1e983d906d639c473b83dd07a60b04407847f1c2e399419e85b5195234743928d1888ff4f2c45488fd08fe386a654cca50f8632a2547cec50932369a543c19d07b20f4c1b581c9047a196c66a88131022655c31e860108aa176c1ec83d306d63fec5439729151e368c76a84991d812a3e4078a8f06760d0c70f57299afa396424c8e569ff711541ec83d306d607bc2488abf1cda180422a85db101e3c6c19d8a8f952e1f0c5474abf9caa387c74a893f1d552a1e30084550bb60f641e9836b101e2a1c55f8acf0f9a3aac73483391c653356408880f2e51072640883d3101e0f641088223044e64c4cad996506d63354bb681c907b20f4c1b5880f0c0217543f141c980860f2c1ec94df1ff6199c2cd859d065a0724ca48e9532d6388aca4d4df1ff616742cd849107ba0f2c24e996732923a643689962b2cf1fe470581511c5d3fee7fd84971c423a443fc8ebf02a237f62cf8dfc9ff73a5471181511bfe1fe42cf8ed299ab6594cad99310922089c1088ffb32ce3354cb6996f0fe63a52cb7c4970fe63a42cb6ced5092e3b0266ac6010bb6010c1e583d90cce11cc2cd859d065a0724b208cd51d5638cc0a88e0c99ab0f2c1ec832d07a6) (ReplayFast.packedGroup 6 0x3bf2654c0571e160d946e943ad8c8a193c780404d809a32a432d8057075a0d944d98e849953196c002805710262044407819d0a1630f450e8c4d0bd218f462386812e5125ee0018eea829b09e40a64037806e388a1d6c0571ba258846db431f800638044bd9411000a015c30085a92ec619941d6831f1c0d25ee02b850b0a1a38241b28dac875b203c61e8c4d0bd2311ca9887c31c190c7e409880d0cde0c7c6d681eb0e9e1d5c3878e08863f015c4d98df68007000c18f85dd22f90c7e00185dd28a1000e18f8003075a652218fd91d063e3c0c77783ad00ae20441e9880f07b225ec31087df0fc2172c714836b195254cc6ca4ca982aa3a824bdd91d063e3c0c1d68ea11dde000c02b881310223fec026897b0d1e37ac7228e292e6632a24bdcea1000a015c730897b1fb636524bdc1f72f561a1c77f897b1bc6055471485cb02123fe27fdc79932cd000eca78ffb0005256e02b86050c021a4c4ad4003b2b60eb400280571e3245a40018ec51d62384401d946711da22840ad8da732c638e449b95331cd9000e02b91690cde0eb4c8e800510ce3aac7488dfb0076519c476939927a6000cc078e1f0b5a019423e53d38cde11d4002805707a6203c1ec99611caa11f40fd85ad1b061f8ccb1836a90cf015c10181f910ce3f6c6be486780ae45a44338da31ae2000c0a88d7490cf015ca9943adb23a3c6c1d688669def2044407868f06b21f821d6c2210c020eb42d44eb991f24ce4ac643ad863e001402b8811101e453419092f90c7e188433083ad0fbe0d642d68fdb1d723aec6ca8efd1cc200c49e188f91d064ce413c84610a22373a75ccda71cda07ecbd54e03b2be1a9a433d91d08ea001402b8811101e180475c8ef704423bd44338e03229a18843ef93d30fc1219e23a88110c02203c96288671cb9659e30085a89de3003c00583570295256e77889b312b5659673087b907a60f64750836d03ee0cec61957599026203c1559758b2c7010c2729414b2bf369c0fd8e6cb29709e46ec591db29e652cc8e558d9e323b14ac68e10a29b01348a6595ba2fa3bd2ca9cea30406365aa99c04309ca54caca7c31f1e0d652e11087b932d1647618f9682ae67139404a56839e0e39fe3f58f1889c7058473f431f863e138cadfd17d28a318042d1537383ee51428bec05722d25d8a4eac9d50dba270a4adc5111b950c7e18f800500ae2034407895b1d1e1a4c3b995bf26e645f46228c43188230f439286dd1c2a398a8bec80d01062e145c18b7f0dba3c3a543cc4518821c94608495b80ae196c8be8e8700ae439a18fc0571b4e139c18f847500ae196c8be9732800b12444ad8a8726b200128bec67f22f956fea0880570c0a1a4cc8e8534a823015c302917b8a620d942974a87950e196c24880570d7a1aec33f917b06ca5a0c13c941122ba1deaa08c95b000b0014adf517b80ae18148bd8db10a621db429a517b87ba18141e587050a661dcc1454a87a2f6256c0028d951d9a128c24f8a87275b185c76f517b800a256c8bd93ad1b12128430b8d90a75b129425c86171d9538867108d89092e36128bdd3ad1b1a12947634e179c2e4d624adc49100ae025a002c49112b650440024e33a2763a0a70bc0570c0a389cc90853292b7256c6ced13b1e0d256e4ad84b908ff28ac6ce87f30fd611fc1108f189b3b11540ce88130c0a0f7c33393a71e3528ae408880f1d721bb48bd8ec08ddb1fcc3f58e9104423afa34dc6c10ea21bb2002d13b1b2a1a6c4ad8d8508aa0674409860507be199c9d38da3227636540028e331b1900166ce895b1b0a655c22a819d102618141ef8667274e368ca138d7d092219a402b913b1b2a203c70b894d11421a9400281d50f8a28aa6cec19d12b6361433394271afa065ccab86891b361154409860507be4e9c6d1866900ae12446d88051227636541ee83cb1c6636346ce85291c2e0a2c6cb894f0d8223643c08d9f22d2458c6c1859b1ae2057c6c84e33896636442cd87eb1b3d385ecab86891b364d6428380571b620964333913b1b2a0f741e58d9d0a520a2c6cb8e3328e9256e0ce881110261154ca5863d0d1219a430283df274e509c70b84a9096219142258491282236346be8da31b3615046b6829700be35fc0cb8e330d26365c360872912a6256c49d88ab0f02074c6cf81f90442360aa08c0572821652e70b84a9095a12c424880572bca50446c655e58cca1984322844b0a825794029807900f601bc6ba8d7d1b22365c6cf8d6d0ce214fc6cd86c1052e64c4bb68da2b263065c3c083430c3e22ac0eb55e58cca116c30095e51b4e56e602b80949c2f015c89d8e171b2a1244a08513b833a196ca894e17895e12acc988ede864f2044407868d1c2d0836a4995b925c9015e193819d00ae509c332820f041a084c89d58f79d423aa43fb8e9c864f0c9c02b820d1ced63b60189140a84f204c408845531d90c9e19394269bfb1674c7b4327864e015c10682131d050c9e02b832732ae1a3cca58dfc9c5f1d547434dfd80ae0c9ccab868f041e653a193c057041e0834738995300ae37f41a583271dea055471787f31e2a37ae2e5980e864f015ccad83270696056c0aa8e031bd6000c3f98e0cb2b7204440698889bfb654c75f816102b637f475c59558ff23a42ca9c057041e6522c07c811101e603aca4c7f91d61603e34787deaedb))))) (q (q (q (ReplayFast.packedGroup 6 0x24c0a6853f1e250eb677981611d4d0c7e3fb87fd1d51024e0a6831f0c821a5400280570d8219ac04984cf08ba0eb47398d7f1ce25ce4225861b02aa386c271880f099617246228a13296230fc49d87c91d150eb60a6845d099e024c335831f0ea219040028057101a155430d93390c3a1a4c2ee84cb075a080c621847f006200dc6ee86e932963022349c31f0c82000c002819d0d26080c353894511421bb475f8665284e511c9b98e568ddb00140188ddd02c23bd4332895a8d27015c7488e9d1d5223ac8b48dfa8c3b053422e9948875b0c7c320800500ae0f2c1ec8e91006200dc6ee83ad1b75186e33587510d8219040028057128e254c353960704061a4c72a4555863e19040028d830aaa251c35387f90fe61ff46cf88671b2115566c2831f0c82001402b8601267200dc6b489b30cca186c2ee85a288bb133c049866b063e1d443608641000a015c2aa8947128a4ce445089511d1e0884376845d1b0a367c01b953d1ad218746b846ed80ae1a4ea3c81e888bb088499c831f0c82001402b845d08be395c73380372a7a36d46f9861d84f264ea22ec66b08ba07ec02c81d5066a4ce418f800509ca574cc958ec08aab088422a831f000a204c30283df033a13942aa87f71e364e9cbb68ef71cba581c30d8a2a8aab367c78a96071dee399a272c2211cfd133e049831f0ea2190400180051d6639dc6c484cf09ca4ce44a396071cb23bdc54b44e5800a015c01b8dc304f25fb49fd8ed3064254f46ff44cf806219ac3a88641000a015c1e583d91d2a080ca7d8947267200dc6ee8dc3075b141c13c80d72f364fea049c003099e024c2728ecb075a1ff474a409380861c6c02b860501261552267c04300de133cadc461b9b22132caf2445d8a82376a1d6c0570c0202647ed85a2863f3a3c3498f0e84371bb4a23414d80063b1c89d8edf029a000c763913b1dbe1154409860507be067433293a704423b9c3f98e98829b3b943f587f71dce5db476d403b80da023a001c97b1d8a000ca08847500ae204c3028811101e067450e803b0cb619fc31e801320aa053418f874d0a9e086c1588e8507a6203c285970915cd0c7e3b48e8e829b204c40687630e1d00ee7628057029a142c286803b1dfa0d946e7403b8c362874762814d0a16143401d8003282211d400280570c0a1f2c18f8efd1ba2398c13c89b3289207e49fd86651bca3a8c1908eb90759053650e8ec5000650440a6845d1d0628b477e864b000a5d647308957289223bc6e7445d829a000ca088475000a015c22e8d4109de010cbbd8a1888bb28740a6861b2eb2000ca088a2d007611d430287571cc607ec0fc8d971d4611742a7461b8006363450e414d943a000ca0880570c3605341b287cb1b9e36b430e8daa9b1b11d4302854f0c3b015c10d8e510076015c0fd861c829b186c50e803b0006504423a80570c0a1dfc18f8d8d1b5a0534a248db503f607e46b4845d1b75053602b8ddb1b5607ec0a68d6c9b5b11d430296129b1b11d43028dcf009209e43f3854e8c371d3c50e8ec5000611d400280570c0a36343bf831f0c363bf4730864b11df23bc01b461b8c0a015c23a8003143a0c7c762861b21de23b499c9399128e0014408880f1cda4f0c2d68dad28e665a26d6cec50c8a19bc0028de908ba380a6c6c00328221f2c747461d8c3a35fa30dc06101e6186a516c813101a610a511c67f0e9a0ac42a74a1d88ea000cc6f4a198006255e23a86050a9d159628780f30ac91f2e409880d0cc209ec38b461d80d2187222ec04312ad0eb603094bc863f086c2a741c58dda3b02026c67f31bd00ee762800328221134002805710262044406880f033a013401d831f0c96071432d83ad0a1630f46258a1d14323134230863d11da19a433f86810d5231243a986d31e221eec41e43ad838a196c18f864b009a00ec0898003000a015c1d6976328ce08844768e992732056c6c6804309d250549938e25127a3b9a1d6c11332cd071602681130c02571c18f864b009a00ec0019411089a001402b881310222034407819d038a0eb476f850b1896287450c8c4d08c23124369863d11da1d4c33488a11dfe20f49df86871cc23c0c3e5943e875b071418f80032822015c1d6850b0eae31221d6c66f063e192c026803b00065044226800500ae204c408880d101e06741d689b308ba371c3a88511006e3b8c6258a1d1432313447686d30c7a20f434387bb1dcd0eb60018e7a838b0134002874f075a1d3c18f864b009a00ec001941108ea001402b8811033a3b7c2858c3d143a118427788f10086253c0e2825928ea58d477f445d8c9619bc35389472672450401b8dc6875b19bca80431f809a044cbb1804d0226000ca0880050c0216a4332831f0bce0884332847500ae204c302881107a6203c1ec83ad0f7211745118c530f8a30c41b693bf0a9911763dc881310220f4c40783d90f861f1c5168c3506da4efcc6f43ad8cca204c40683ad0e2e09ec745880f2a623a0a1d6c80f1dfa54c495d431f9026203433795010e9e1c3c787404d8006504400280570c020c7c8b485a312f6013428685ed187901364bd8057063e45a430085a300065044002804d075a36b4285845d2672251c783866f0eae53ea6d6c0571b5a4534190866125f2374413c8e849b5b015c8b48ca9009a36b41b28dbb0ff2373a6d6cea30ff2) (q (ReplayFast.packedGroup 6 0x135c02b8005101a310c0fd80971b4d02662838ed91e323c3c22686430d821a6cbd4894c812b00dc775404d800600dc02b8db1039239ea01bc00300ae01443028557009a00dc26f95fb012900de0019957006e1a342ab868731bd024e1fb886f2bfd00de01b809332a200dcca68093809a000c33380570c0202640e24037809a000c04984e100ae00dc77e8e271d05024e2ab8003009a11fc02b80510c0a397c04a404d806e000c02b814d009a024c89d8e331c4e3bf2049c00300ae024a026c0570006053401b804d01273b3c7138e76809b086c2ab8003009a385c2628202809b06740018667284e086c734800332ae1a2471780571fee08840ce8667284e1a540e0809308a6204c30283df274e086c19180370cd2001402c804d0112216c4a4847b0d4d088602b80031fee086c191814d1b12367c89d84cf1b29086e10d814d044238cc73b42218436053473b80030cce114c409860507be06749d3995c8437053401b80030cce114c02b88130c0a0f7c0ce8e271d9e3a8c89d93a70435053601b800332ae015c74799211c4e365c6e8814d1d46088478490e932a607dc77e86851cc50886751867f0d0e086e7328efc829b00dc00180573242389c6e880f70056155c70b99570cd2001410184dd1dfa0534784868b1cc607ec9d8414d80ae000c71380370aae385c10184dd1dfa199c8a68e0900a2458c0a681fb029e398c7158447297d053602d803721d221843218ca8812700dc02b80f71d0a0d946db404d8d2a000c3338057005a01341b292bb1c121fcc8a68ea2809b000c33380570056414c8a6831a806f024c01b8d7f0aae11fc001805700a21814bbd854e806f155c0019957006e44ec02640378006155c0498e170442080c0a69957006e1a1c10d422189be369a10dd9691e0d053600185571c2e024c3338453102618141ef819d274e13142648d91040665446ca40938da2155c001995700fa024c0a6821b1c2e1aa4110431b9b9e37543f98dba8437155c0019957043644ec34487788437000c2ab9957009a000c2ab866708a620440ce96350ef10536049807d0da2155c0019957063605347198321064e13cc10d43218ea63a0c33f8e86829b024c03e85570006655c70b820306421d4c1d684f30d1205321d6c67f07590c8604980030aae080c02b8e170636655c3338453033a0c8489d83278cfe00da190c07d102618141ef84f3284e4e9ccb28f028637024c03e86d10aae000ccab86950eae086c110c48309e5086e0018667000a015c302860126b2385c62085332e725fb40e242038006199c02880570c02583a0e2d14d0b4d070603e83dd07be0f4c18d9738812717b4049414d8eae1d4c77f409380fa1b442ab800332ae015c7fb8667000a0f7430283df07960f4c1ec819d26b2385cc7c859b065a024c89d8e33284e1a243bc875706363102049c0030b36155c70b9957006e19fc34396831d1500de2ab98de8007015c0498557029a07040f4807b0aca053489d8e83033a05340e094270cca015ca498003227600dc03e80930aae504400281c50a163a24101973906b24eba101cc3d0fd613d4bb68e8a838b06740a681c1284e199475f9955029a070402b949306b207120e0c14d22763c1c7628005006e000c049875731da4ce44a396071cd9000e0a6913b08aa00dc04985572822001402b88131022067410180031d7a3bf4018850d1ba2012410d8f090d1218f43328f0b0442398c0fd80591d0a512413c8de5038203d40448859267254f43fc8e0906423a8a110c003029a086c784805700f64d74742421b80063a140018093029a086c731805703d21c6c2ab85548437000c04982031d7a14346e8814d22763bf401b80310aae504400281fb21463794a248e848007080c04985572822015c1b287cb000614346db4003833a0534330913b0006086c75d42038126155ca0882031d7a1f2c7394203829a44ec04985572822132c01b803100fa053489d80930aae138c27a9411000a015c4078645271a23b499c88a1128e080c6268221145a186c3a791c48443080c0a680370442398c338805903aa0cd43e28327257508860a6819d284e199430e4203829a00dc04985572822117410187cb1d46088430ed76d1daa3c2a271c14d227600dc04985572822001402b8605187a11743e58efd03f6398c0f4807b26ba0aa42a8445d829a44ec01b819d1d063a140fd8661284e394201bc00308ba44ec73b845d000644ec6c4918d04b23acc32d80930aae5044002805710261814407819d0f9626cc7678dc30c96142c01b88f1129e138c3a7875314463b42271c813102251d4768867f0ed22b6c31e445d8006015c22e8d890086023c04985570c0a397a22ec0930aae504422e84e31b2e1f2c6bf44e389c656fa30dc4550126155ca0888131022067433087cb32b218f2271c06f0086015c27144cb9dfa1f2c741445d80ae11742654565a6ba155615498f289c7134c04a44cb899611544098811033a36546cd86890c7a19946cf84cf8fd61fdc6d1976d1b21132e049800500ae1b043a9847f1b2a3614320866b0a1635fc2658d6903d643bc47688f1129e246c37584cf1ada138c6be82a903d1138e6c2844b032e07e441e8d830f364fc2267c7530ac9132e049871b0aae5044a2498f288ff015c22ec0432005024e0a68d9d012605360018ed88127) (ReplayFast.packedGroup 6 0x5e8215ec22106950aee208843883930d4431786350e9a25ec313845508ae56a42a782bd05760ac474692ff101a1c444a69709039123b6965956a86a325ec1a589b3142617b44de835115b6273c2ad89f286a318d4313870f06a2270c4ea85590d3e4a3a1a8c35111d926f65618ab7137a157411048ed91da156c2af8ada9427189c31785ed0d69281e001828693e71154229925124ea125c94a49edab2e56524d9c62f0c6a1d344bd845708aa153c40682b11d1a4bfa4bdc6170695256e710950492af0fccad749538d4240ba4a8c0e320fd07260e48b06929f000c1ee83cb059a0a1a4a6c45708a6033c298494ba60e06324a3c413304d25160ad9090927b0facab1491bb1ea4b44ad948f581063d52478c55708aa006c22b802127521532476c45508a623b4acd849711df12947c548ed88aa114c91e847b24d923aec7a8af490df0e8ca7a48678e025532431c6b3012121860fa908290b704640b34859883a61da425d2cf2d5d1fceb5c84488f97167c0c147c9ac921aea376c16b10f6238c21b46ebb1ea04dcbcf46a98e0655da353d2ed2b651a6e20581828d270e84431468b87d65a5a325c3f90c95199e175837f0f8e5462332c3eb2a6d192e17983a1065919161f596528c730bcc1d0856588460daa012c02525fe0f2441197e902da116626785ed0ac90096bf484531d8a000c726803d0c9e115476c83cb101e0f643178025003618e422c85a90c8a0c0419581290c9612442f485610fbe23b447a8f1b2732212c49e81b31c725a0c0a5835709d239b40f98da68c9720342b284551db2114c762801b0026125c547904d1e0d191632586650bd219145364665901e29f431786390fbe5ca4539464b800639342298ec50c9e115476c880f0c5e009400d8639061a3ac432584910bd215843ef88ed1e364e6449e8e3902960d5c9e38e6c8c97203432287a11591191622a8ed908a6006c0098091151d11fe22b84591e2e3c64304434b88fe0d2c320c57b0c31132e22b84532b110d2e23f834b0996004c22b8459004218643b9876d0af23a344de8ab70c1220341e583dd00062b241438a3701aa1ba405b8dd08c3708ac0e3447f88fe15562b7861883930724503447f88fe0d2a101c16d040514a6166932c86971154229834b0ade13aa1a5c34b0996186c54e819113da155497f8203101a2b3c564960d07ee183c44688810a5115561a580130036132c30d8a9d012206442aa8641142d15561e483d1099627b44de801b0042155422482d105ae03bc51b97d9016636a2320c9bd0c3b020c6d2434b8996186c54e819113da004c00d8091137a115422b845308b2008406d854f0ad62adc06980b51b96187497f8d671b8236f41a58dcc8c3b11542298d691b8636fc1a58dce8c37132c22a801b0026186c30e92ff029a3b6477d8f0701220d2c6d3461d802600840b689ed137a15ac55b80d3016a375a30dc4cb08aa115caf8854f0e36036ca55816d04062b3c20992cc8a5305e408985288acb2b240e489ec8aab009400983a7025a14a622984590b491396c6884a3097212bc92044e3892a12847c744db839227ca26bc4ad1f3907260e484cf829a115422b8459099608842498ed71db21822265c14d08aa132c97f8ef9092a3b5a265c14d08aa3bec24a8ed889074b8489f447f8c5e189c35a447b89625d1a22ec2f30802550a1efd31d2c350eb618f975086a3006c0098090864f183c46e95fe8443185c7748eeb25fd072611081c886470bcc1d094e486430bacc1d431f816a4f8a110c5ed04410c6e20a843683930724110c45308b25fa42d2821b8f32044cb5341c987ee05cc009802103922adc4de80d3016a53fc444898b2bfe114c811850b0c2e40aa101c80f25fd07de40793968393185c22b84532b5214c40e2c6d1032f02ac83a414d88a63b0c76292fe812b12dc322803108c24edc01b405789ce439a02ac35129b10136310862b0e2500de02a80f5096e0222002c6470d4d000e0268037000a3b6c001995700ae3fdc0a68e9906463b943fb87ed012905363fa87fd012b3b9c3408ede800b065c0a6809500ae00148b4804d21c63ada0e0c5b11c71053604a805700063fdc002832322d237ec0a6819780ae000c26d8096829b05746c140999d621ff47834095809a3bea002c057000601340028667229a18042d34005809a000c00284d931ee000c00284d909b6013404c804d012902663fc831f1de9001602b804d012e001404c8eb100ae025c0268da702c2506a002c05700060f2c6d8894b07ba199c294828b012e0134cab8669000a44ec33f86810d0a1dcc0a68d831d2a3a8c74e8ea71d56395422686c128ba065c47c8ea90c921e0449d414d87b20f4c340868506da203c0e083ad029a30b45438383059a30da0e0c6010ba635f46d18d891b220cec2d78d08829b1a140fb8abe81333a8404aceef02c23652026c04d00ae000c7fb83cb07b237f2026c00332ae01343478f1b09ca000ccab804d0d0a0252026c0370006655c02b8db1013207240268edf0cfe13749ac86bd0e0a1dea026c04d006e015c0018db1013207247738ff706461fac7724099809a026404a84e51e35026600184dd213e385a04ac0372759013600199570d023c1c02b8003009a389ccab86870d1a02547368f13032e000c26b935900ae3fdc19199570cd236c412c80990006))) (q (ReplayFast.packedGroup 6 0x1fc478342f58026177440988110cb252ec17a430b82965db434694b11df638e41858f0706d21a4ca2b43699df6052c1b486938466055c6d343698c02504c2d1430ba96238e40a5976d1df6000c726830b1b4e536c73681f50ce2018c1b484b3095a3bac762853f2ba215047898f0f1bd21b043a882972b6d0da60018e4d02960c2c6d394db1cda07d432394b11c725db477d87f72ba63c6419a940902a6228c70893390b421584762430ba96238e4bb681571df5052e0a580999d62026466a8f1b0fde1fd478c86931df50266758800310220f2c406880f07b23c1c04c87f932d23bec78c86b90fc1052e18583691db21a440a58da71d6205540b08e3932023bea1b4c0130616067c409881106d23c1c342863d11f6086474743699d62052c6d387fd06160da4cb4430b866a3ac40018e4d0296369c0fe802f07a6203c1ec8e6d06da0daca588ed9287e228c44c913f02c23c6477d830b0b9606cca9886471e0d23ee75880031c9a052c6d381fd07960f6432b8659319a3c64547830d18411ff60aa8e388297052c7474693800620441e5880d07b21a4cbf846b98c421a4c9f4430b80063934186830b1e32167c708420d8026067c4098811094212547838ec50d0a196431e41eb8006393424d84a1092a3bac7838ec522ba57446ec81b11e1d052e106809704623c1c0f5814b1df612b4a508ec4829707ac04b82311e0e3f8c736820d1d62000c72683d307b252447089389112e22848b68e392722003c0228ec5092e3b64a6f85c906da052a0f5c09704623c1c7f18e6d03d6083475880031c9a01bc0358ed91c72125c25089371d8a3bec451889927120f762ce8e1083d707ac75880031c9a0f7430283cb07b207bc50b972d03e238441948e6d06165f4c03686b91bb236cc787828d0a6a6454762420d83d63ac40018e4d041a07bcb9681f11cda5f4c03686b91b66281a106ceb1000639341e583d9041a39b410b945f0082384419490ec841b07ac1068f070462439a106ceb10ffa000c7268eb110220f2c406880f07b2083470883292712225c450916d0ff238e478c99690b964fa4335c6210fbd0836758804129224e440378e392a763b620f5ceb10006083447d972d1e0e65a40098eeb102620445118e6d033e5f4ca92868f0c7a37645008f130cbe19ac3aa81eb1d89288e51187fd8ffa3bea511c0031c9a191ca6f8ed9214a3c4c50ec6872f5523ee009820d1d62000c7268813102218041188a1d1cda07c450a8a2311f63c6c340863d0cae62da47dce6d1d6223ec76c8a231e361a04bd54a2387a60f643dc836d27292876be986b9140123ee75883d307b2503ca6f8e3906de3c6c19e8c2c841b3bac75880031c9a18141e983d9041a39b40f88a1d046223ec76284a709263bec76c940f29be438471c836f1e363c3c297833d0a1630ba47dceeb041a28741188eb10006393473681f1008a288c77d849b11f63b62511c6591d62000c72683cb07a60f642ce859b299e4c9c194992d1c720dbc78d833d18392876783849d09663b6477d94df32d1083677583d307b2549410b8a1d1e0e127425984a91db23bec76294cf0419287630293690aa1285e0f780031c9a287475881fd03e2285a50ec01303de000c72688131022180474780971b4e08040f98f071cda4da40cf86850d7237a431e94130cb2286484f85a294333b1478786051dd614bc07a84ab0a162dfa50bcda7322e39b2509c1ef0006393484f80971e0e08046d34a079d8a3c3c0018e4d07ba18141e58dd9051a14d413091a694033c3c77580031c9a0f7430283cb0a663764146850f04c231f24f9c56b09fa1d2c9ba96852c0615343ec87db01da123a4efd69b02f527561c7891a939f160c2f385a28a4b060c2d285a70096198c292847293874fbca9349bda6fe269e9689678933f004c1458287013e4d3a4bdc4892991256e1ea83c7065125360d3826691e30e5c1ce8c1e91db003ca0548eb832a194c01e95488ecf0fa4b29463591be56ca313ce390b6a3c6a18dc3e90635133e2cf958e88a7108c22944cb87424d8223fd06d30e247fa22cc425059a4c8222ac11302f1114e1d090de869710849754221add207cc10091b8840709848f241c9884a4cc20a6c3dd140d009624e84b71f11004e009897b2be10086c7d9184802700840c8801280374c5c41240138026006c010816d25fe0d2c22a84531d8a3b6477584931385004e00d802102da4bfc0e4857b00262a7200dc01b0042080c1a584cf0bda2b3a00dc45906961c6c30b84cf044205340128799003623b44bf401b87d60d2c40c86d10a1656a42f68ab68027072422a801b0026114c3b3809112b5116601082030696133c4a68aaf160e2b2420a85eb15ea543c4cb889311d50096012847e804307240108579099611641a544db888e3d5a010c94d139e008426d8ae08043267c4a68193039218d4313801308a6008406989bd0e2e4b4c97f88f1017a269a478c45311e237442858dbe933f25340c981c9002600844e780d3133e27544dec2db1379275650086350c4e114c38b89df25a61ba405b8dd125fd273e2b981c8938717b454e49bd9d1a4bfc4d9c3cb07ba000c142494d8392203497f83c91d1a1d9499d48f18696185c6e28dc725fd1a4e2cf83288c5f494493a84991f5d115e1fc8692857b038c81e41c9839223c415e43518826) (q (ReplayFast.packedGroup 6 0x204440686010f6e198c2d2430fa7ce1692185c1ff03ea395217ac2f50616319c36e8c6886171ba436f8cec85eb33bc63586e119f10a3e409880d0caa1c3a106c3832f9907ae00181eb1c8639241878dee83d74eac18683111bf5074e342821f2e09070604880410305052e1d281e8812b000c7288e3f03e635fa032c0650296285c04a97628297025403281c11e0e052c0018e4d0ff2369c0f98e6d1d1e250c9b4909f143237a204ac06503de070478380031c9a0254ae486851cda07cc6d395411d1d025600980951db20704783806503de19649938f1b142e38440018e4d102620443008efb0ba616bc0e98abb0c7a1a1473681f31b4e0114a0a81531c71074e77d81c11e0e01940f780951db2128c24d8da71dd6015c747406580ca070478380951db2052c0e981eb041a3bec251849b1b4e3bac11994c30af21af2106c14b03823c1c34981c11e0e052c04a8ed900ca07ac32c880f0c024c9c78d820d1c72176c2da8c5283d73b1424984951dd61ae477d41d380ca070478380951db2052c30081eb0d023354185835b0baa074c17a41eb80ca070478380951db2052c30081eb0ba6176c0e98369041b533c6d3849f0fe907ae78d828f00ca070478380951db2052c0f58e39041a3bec23e82331b4e2a3c0a783dc88fb052c04a8ed903823c1c032828f1e3607ac1068efb07a60f643e28c3106ea1a1417ad5c906d1083671c8f1b07a60f64251820d1b4e39b41ba8233068630c20f5c06503823c1c04a8ed902964dc473687c5287e228c44c82f51df6128c0f58da685eb01940e08f07012a3b640a582f506d3501c54742f580060da4726428f80ca070478380951db2052c0018e4d0b5a0a3c736830b1e3616bc3e682f51df650fc11988a3151e22641b4c59b0b3a3c649978e108617204440786810fbd0bd60e08f070d7a025476c80650b5e3bec2b98eeb31be124c33f95c91d890a3e2d69371301e189a032c1c11e0e052c40780650b5a0a3c736821d301e5ca4622428f82960704783869300260704783828f1e2619fc03285ad012a3b640018e4d102620444078a15188a18f431f86591d8a425c451943f066a1f343f48f1a851f070478380951db21c6c0e98e8f06d238520e9c1c11e0e1a4c0a5406583823c1c04a8ed902960a3c1858f130cea019447f88ab05ea39b403381d31d1e08bc1b4c2910c0a203c54387730a990bd630082f480cb4f0c23e8e6d00ca4dc471c430b80260a3c0e08f07012a3b640a580031c9a204c40886010cfe1a4c50a863d0c7e1964762909711f24f0c73682f5a6e23bdc2ed428f83823c1c0a58693187d07061478efb06d2052c0018e4d038207d41008e6d29b6369a0e0c0951db20a3c77d84a10296203c77b8e6d2f56188417a87e3066a0d6c0e0942e85eb025476c82f51e260a3c77d84a100063934747866f029618042d685d527862104185802f1b4d0bd604a8ed9051e3bec408880f0c020bd473692c5051e0da477d42f585ea0da63f88f1a85eb000c72681f509422872147c28f0ff2369a147c14b05ea3bdc736828f012a3b640018e4d0c8e1294bd586871e26429430b8eea8617000c7268813101a23e447e8899129224d400282590e9e1d443888f0e85eb0a3c04a8ed90296180478d87f91b4e129417a8e390bb616d449f8c3f061639b217ac0951db21fe46d384a5000639340178f1b051e19bc3238695089a0654406880f05ea39b470580052d0619b43a7833506d250fca178f0f114622ac3e187bd1132187c6a886d9126919b604a8ed9094a000c726802f0cde191c407866d0ffa1f1c3df95d927364e4a3fed42f0f86343a3dfc2590d2a5a0c25280031c9a00bc3378647089a065440687c70f7e576447c88fd113224ec4a481b30db200141808f0f0e9e4d02336c80d101e35443e28d0c86d3000c7268813101a5edc12c859b10163b1217ac0951db2052c407835705ea0c2e10a8e8e85eb129462287c518590a3e0a580031c9a08043fe40958296000c72686050c020c2c04a82f51e0e07d41008e8f1cda369ca9292e529721a4414785d71426154217ac095142e07bc3008683282616a430095c90b4d02560a582f51df602541b48f070d06503c2ce95c91c723844119814f1b4d0da617a8efb012a0c2c78d859b1cfd025617a8efb0c2e3a3c77587f91b4e0da4762830b1e36204c40688fb1bb202543368c3d0a163c3c13f871721c22802336ceeb06d21fe46d388fb1bb202540018e4d1d8a194c01e830b1e36204c302880d0a0e14bc13f90e11e0e19b484c87eb0e9e5edc78c40958ff2369c1b480031c9a3b14329803d06163c6c0a58215045e39b4783867b126e141c04a90991bd21d542a58f12926f0c2c78d814b042a39b433d822f1e0e0da47628813101a24dc2858f0f04fe1c5c500c65d2d0524de0018e4d0ca600f44068e411a86426412c874f0dbe1c5478748fb9dd63b1430280ab01ee14342988b7e8ff31fe40a543699d8a052c1b48f0709621ff66d387f9a86a3a3a1b4cec505ea3bec0a583691b4e12ac3faceeb0d73427c74743698d06052c300806f04665294a0985a885eb0bd4762830b1e36052c3f88f0706d212bca468da686d3004c1858f1b05ea1fc478386830296204c40883690c7a2854349c22f1d1d0da62ee86010cae168a17ac30b05ea1a0c1b48f1a85eb0c2c78d82f506d3) (ReplayFast.packedGroup 6 0x3922010c0210342068c2218e488043207c01083f9148618a431d87b71ba20fe451883fd13ba0674b53923b2332044cc9640218042207a443c88715f61b8456e48878dd21b7c56b402187fa00844438e5495232a4c36f8a909cab40540ce826122b136de808826122a9221e008801f01a1207e0d081a31c910086746930f0042207a431d14b1ee207cc8cd481f87fa0fe44cd89d1135a183c44395fe80433a3498786370c5247ec38898c10ada47ec1fe8011003e03441fc819f033a218c22198b300423fcc803900b03e2276c5068a27061a207a010d8b3033e06746db802101ee3dc47ac81f11ec5218e2218aaf0c6e18a438880110032218cc104e518342068c1fd8e499d1a0f8253bca770f422bea723c9d10f4226b2722c70d08126352721c6370c5206840ce97eb0e1e0a3271fc3fb002206840ce801f05b6391cc6a4e3d8032008c0a34e33a6be38ca706ce0d1c1538ce5338aa9304a2a7a717c70f31a938ae5498a332ca22a22714c19f03464e92520ca41104a2b5a713c379087538960088023032204b2711c8e11c4322044c08a1c9c3b272c0718a5a9c3705cc0c94565833e068c2b24e17a9762a7a708d7b902fa4e12706c0230032051c0cf83e5071e104c21b88df259e4b2c4ea8af72ad65834be696190e36036c54587b915e24c4c4e389bd14ad27561f289d49c17008c00c8147033e068c4d68a6714f229c453d83eb123626f4b908a4914ca0ddc9f24e098f320c5a703d6a713c9380e30a8413071e0f940cf81a130d25f3456d88df15262974700c429302d37fe47095b29bf7004400f948b2d8e03526f9c5750c3137be008801f01a256f4bf5437b86f60e3453f4deb9d624c3a6f2c3ef3045378e0cf819d1eae08ec4ed4ddd86fa0e0c5334ddb826a38726dfc16d101a102c9874dbd82da20342058dbd1b7e4c3a6eac8df0bde53f243ac08530b9047643a811c9ba7185456d4dd194621e845214dcf946204644ee4dbd82da36f26e6ca0d0f42289a6e5d81711bd371e8a2843a9b8b067c0d092cf31ea28f46e198171489370e3ed94b49b8310ac2148a45145e038cc014dbf88520b8a6dec42307fa4c3a6ddc429059136de50480b313b536d6377883907864cea6d9c7d7106536b605b80b5178136aeca08b3f16861b745a24da99b523d3c886815b211d36a66d48f3f02aa42da6d4c151029e3e026cec4e31f11366e1fc97069b23005400580d29b07120473a4d21af3a4bc268fcde103153356233933d0bda17fc2d24ca78c1a02d4a624c738e1a5962583c41131352b6e20996992d5d2b3e12a90e494fb360c5b681911a0a2a442098acf1a3e102c53e8619158610b465380e315b621b4472839d19aa10ca56dc55701fa02142b78d0a94fb360c6908a7d1a32052409b8ada94fb2b3c68f8b0719ae04a453e9666960f064468283e51b06160c570d81b2c5a237a567c1911a0a104c6c183eb1b22335c5678d2113aa61a468c989311bd2b3e6c18ae1159e3462570c80f1b22335c5b681911a0a05b45708c732ca22c1a6c8c1911a0a0fac2098d8302da0e7421b969711be238468c85830252260496c962d0f323484b73880f272e182c6894d8d81c604bc0c34d85add6154c097871b2809360e0c88d051b0a347c6c18cd587ca33526c2c1911a0a0fac6c1c1911a0a179cb4b8d189adb1d2c28e4d698fae1f4430d4cd581b2335a654c5ef031931ae1f5952108712b86353860b1a2659040678ae118cf16849a846a787220fac353891295c34c2c68f83eb0862104c0c9839d2d2e033c68c8ae126a9310620581272b452c1e9cb8d1295eb12042ea40eb849a030c075956695cf169caed85a295c30fac21b88e113021b44049881d17be182c0b68d13139e160c2338065118d2b6e69085ad0fc6178c3e1912e959f16b40a481370c3215bc99f8d0b16da329c04285e101c63d44b939046959310144114ac3906e001c41c49738f420e444b94abf8e8a1cfc30d4281805e07cc02c961d03a909ce139828107c10cf619e833923412ade882833b21e92abe0088019011d2a76b0b9038952f0abc17284270e992a3e9ea9402950f027c023801294fb1eccbd297d48a6f36c48c58536800f1a1c99d86c7000d29ce08c838f2cfe05d2536c6c70d12186a51bc0f9087a05ea516c3eb317d28ae30a8a14944721fc4bf8a1c9433183ca628a19012511ae23580cb0a61287672795ff143302ac50bc6d126a9285621092cf259658344178a1381b6281e38d96029403140c39f855092931f947ad87de8027004c8c0493f80265a2a49bc013319124d60099688925f004cc5348fb802660e208fc013023d214600998369083004cc1f474380261d0a3a0c0130e81202e00997548e5f004c39741e5802607923fec01329d91fe600996348feb004cb5547f380265d5a3f4c013266d1f3600992f28f7f004c49747bd802621423d8c01320f91dde00995468e63004c398477380261dda37dc01327751bc600986fa8d73004c378469380261ec2337c013268519b60099516849f004c127463d80264efa313c01326f917ce00985f2800f004c003461b802618f2013c013004d11f61fc87f287bb011403784c9091e4e5c239436f81ea4ec2185c0430c35001633e806722ea58bc002427d808e453a0f3c27d06de079a0fcc00303f20c2c72141f9800607fc0fc8e3c86d3)))) (q (q (ReplayFast.packedGroup 6 0x11543d9826a88ab0ad4010826b0ac218a431d8455114e1edc1d58dbf081610ac1aa83530306275c2cf85992f1a175c4e348a78022007c06a89b513460f9c1bb86290c761edc1d58dbf085610344eb8433098f28ac46f44558042064a135cdc1056a15840108455098e0eac495841306ee09ac48d89c684d726b44d1819d25b2273c2f3817d02fe09ac45389d084d705b40d0880d1b7e4fbc1a7826a898f11542018a9088ab158400c802314e20e8c0a280d91b8215841bb9161123656cc46f88e111c64b3c440887b08aa131c4f28a8b25e227a608992d8898f3704209856106ee04d42638a3d13ee58ac50c8ad2898f067c0ce92d9139e179c08994f102ce4bc426385e513d1115654989fd15e24e0496c85ef08a91bae2f186ea94e337044958023002204b42b0837725b22aec538891b13ed2aee6e78d8d0dd628f2538d2d9082629c408c8dff0bba178c55d85ab08ce58ac5694a71923629c26ffc19f033a1bac703816b00fa08e471488811bfd38a696c86310c52586c978817515a62bc40558cd530321ad2703c87b11c656ca6e0c2b5004226d2548c1a3033a59f2495c3e507ce28c215ac02112560ad44eec129032525e60598174856b24ac0d1819d056a10143d983308cf720044bc843a856b370433d8631002218ec00f89dd14862a4c15a80d113fa02cc80785e70fca2bc43e39012856b15841bb82bd0cf627745498a43056a238c426892b1b82067c00880190346067400f84032cce0cc406a8799100220143e3869515e208e42c180910bda5ee24eec2bd07d63704495867b0ac20ddc0d1819d13ba28ccb28843b15122384471888113022134b1f89e508060cc43cc8819100a1b4454886950af21dfa4eec2bd07d6594c470898111be4b3c49581a3033a277420183310f325b9c4f7c5ef2701277615e83eb2ca6238c43d88e1130222042078dc10ac20ddc0cf80110032067400f80d113ba2094b1f89ef19aa02444f48239010a637434a8e071ec52776008801f01a227740498ca70da24d5451c4e258c6218a40cf80110032067404886b50471371620181829b8317747468629002237046e285830b4a11cc6efc065272d37162f18abb8bca2aea6e0c92b0bba0084008801f1b6e37cc06a4db7acce064a6c6c5e314790af6495867b004229fc00881a10032008c00f8193028a04d4afc8ab1101e24bc2168a4f01de0af2495c67b0ac200841d5467b8ac20e8c33d892b0042006400f8d8d085203bcb6a8a4e9b1b008453386290c7636fc55687b7309524ae0108a67146a0044011801f01a2279c09680b302323f7233dc561074607bc010819306ee18a400c863b003e19ec6df93fd0f6e104c21988df125637446e280ef145e29260719068925700840c98dbf27fa3a34314863b0f6e104c21988df259e24ac0c08e8f261d24ae4958a7931ea59445388a6f0ad613f49cb938500c924ae209819f0346067445398f51c062bc458187db1b860dd46c68a5c914f1e846db92ee8cf70ddc00c801f081a0d4c1aa842b08523704af480ef11be238496792cb0cf641ac3e7c0e32c32298233dc019003e10a4077842b002219ec53096052ad6295c38d9603299203545298481016e024452880851e3d19ee00c801f085203bc215840d066a067cb3c8a7b31ea038c5248ddf20c204ccc2c867b03aa1e1c453892b0f9d381e1a18afa9bbb10b40cf81a12bd51586c5998210042067c0d08023034637747038a990d6613a426a84e70ac20e5c1c58a6714fe38943dc8e2922524f9406d8ff90fb651fc5584e2980422aa47468a35149e090c4da81a10326100caac8f5b156138960cf8019003e0dc47148e3d01de2a3a703c39d1bba1586c599821033e004400c819d012213a427084d5237a46fc8a5919b2386194c33e80670bc654b42b04dddb166004400c94a695f710dc4bc8802956f5e2c18d4a6b953229ac4ea8aba8bb337742ec48d3946a0e0c51945d994ca0e3c53f40218bb2234c01084250846109c3188019004618ec3f08ab714c205140cf833d074e2bec5144ab78c76008421384230c621f842ec80190046051455b4afb839a04d487a4ab78f8a04d4882433d95f60cf455b90fa867b0d0c19e919a95f7472c19e910495bb1ecc19545d991a6008421183c3034606742ec8a0f074e0cac19487b302261e6454981291c0d17661e181a3033a2b742ec843f06552b760ce91588bb3108c31d84270c621f840f78a95033e0064011819d15ba07d4bae920323ee1f0ca0981451516135427485d895bb067c8d148d391a60084213842508462a5400c8023028a04d4524ca610032007c07782bd13ad234e0108a49004600842118019028a109400f80ef084e1034318863b0fc2234c53289b101c60e5c21f906491a7067c46980e320c241ac1a1903c91a720244d689a30f8a234a524c423084a293452480190046051409a8423084a29341be843f21f5207e3d08a648aef163ca3545658f4229ba221c5ed0aa90ff62bb966a812b04bc2b24021812a008403286290c7620343db86010bda38942d3409580420f2c04a83a70891025601083cb101a0ff404a844287fb008440f83fc955f1f14549481f804202560cf8aaf01290ff61d083fc8887289c0d1819d06560ca43cc811302525a9c4ed43fd941e18ec40786310fc228a43e28f1a804300840d081a307fe) (q (ReplayFast.packedGroup 6 0x105c19f4e5f901a5b3a72cc80d3121079631881e49caf0ed4a424e5188225af249fc7f9127d39161f6987292630f94498485188562142712c38b284538761c596928f47108c3d14e17883261423f9c42b0fe538066b488369b83160c2f48af49b7b102c985870d019e59048b496369b1b0934c294af1833e61fa182c30511ad1c0e2048702959706840d1880f084e0f8255dc0cf29552a3e4069846951702d483a4a898156033c83a89e6950756ac5334a71810a156c7d74a6f885a0f82535c1a3033a2064c3387990c160cac2b248a7914e56ca532c3a31b19295e30694c494a339440104a4d873a57e44d88429135624e649c956c8e071c0cc6a4a339b822aea3b8c011003e0344bf582d91c890e062ff85450ba50dee2068a7f085210ac55d436787de53fa15ec44130264c3a15ac37b14ce0e0453240ef803203bc6df840b06ce522c6fd81832b1e553415e842930821dc415a94890ae63cc215ec0ef08160d9cb63948b2a9a563c6fd8183057a10c46df839d14661cecc208a4d0ee31dc42cf8618949b006415a94891c0128ce0118019028a0e74218842f14662a545228ae3026a02dc7f297d11fcd28ceafc839d08622a2451980b7202a5f448104367857a03bc6df8367085a10a439b8a7d2bf22bfa39bc023003210a40a2863b085a18c43f0839d081a10ec46f88e3259e21ec5268a510e6e10ec472890711be4b2c967956b30065bbc38d80db150653242af869f0bca021425fc475097d2946bc695f915151cde2f58736949b18ec31887e1152a04d4b26818715ee036cba08acb0bd615bc2408a8e86cf008c00c80ef1b7e0d9c21581453082293453e81351c3a412a526c0ef06ce553436882bd1b7e10ac1ce98410862385c205843b11be2394967884f149a1c6c3ae85570aba157c30c8a5101c641b4c3587ca94a3294c52898f51b06295a526c023003205141ce98410862067c52683ab064a060cc35910708fe1f3a526c19f235648e48399115052e1f3e09a8a4c86cf0af42188e170f3203bc6df842f073a10ec46f92cb14d61ee41aa83670cf6177488a81570c32155c3e784fe94d70af421880ef1b7e10341ce842f033e29ac1b8812f0876237c9678a6f2d2a2982537c43b11be4b3c09797d694d703bc6df82bd086210bc31b86310e9a610470b840b003229ac57883250746060ca41819f033a11fcbae8a0a94d703bc6df82bd086210bc70b840b076229ac2cf85ed030638946de827f2a9929ae0778dbf057a10c4217835328420af421880ef1b7e10341bb843b11be4b3c53888e5109e0ec42178dbd1cae1b443868a6f2ee2110c5354e57aa9a03ba6dec0ef1b7a0ad270bd58f01dd2a661ce9802857b03bc2058dbf033e00640ce958f2a9a0af454c8e170e9e522c6fd96c70eca1dbc3b88a3503062a7c2d080b71cae0b4c2148a1129120ebc7ab4e57833e067452782df3082038c0f78fd71f963f547e68fd11fa619dc8b34e17953203bc6df8e17057a2a6455480ef2a9a563c2058dbf0032293c171984101c65c7c13f8ab1030610ac53f9345071604d481f8e3d864a0eaa54cc19101dd0af6077819101de102cac78a991bf60af270bc42d08522ac46c6d5f914fd0af655480190046363415e8e25019e15bc2aa85eb153e2a940a3855d026e43fa6c6c6310c52067c00c819d1422520c98d4a9981de102c00881a1003206740c18191050a0af40478a1101060e7ca3d8f7081df37bca558e5901de279c70b8d8d155240ac2af844315313636a5580ef13ce385c6f78d8d2029385e05980b5146a56f454f4d8d8c2e52ac07789e71cb22aa46f78d8d2676102451a80b320621b8470b4d8d8c2e36326e0c41d149d36366c694ab01de279c72c8def297618dc3148713153e0b2c05a8a4f308238f26c6d4ab01de279c72c8aa91bde18c431486b714220b9c35095bd153e02d481740ef9cb237bc4068011034200640d183ff1b1a395c22083e1302603bc6e0808f1b4a02142b78e6e9b8318c43148011003237042ba8e5d8d6a0244c6240ef834220341ff81a31bde363422083e13026181cca395771cb218640778dc10b3614c2077c6370c52004400c801f011e36946b580852c2e03bc73782cd098a4d443894e599bde203400881a10032068c72c819307fe55dc6c697f330820b743b88441011e35ac1f04e599bde064c72bc4471b1939562cd88209c7b038c7ec4e29811e5d72703c41508222982700c3af2cc937fe00880190122134c2a94a7387d229ca56bc4132da129be0cf81a114de2a7c5718ad707ca606c209970311be38045294dcf9552293c3928ab09b8318dc314957705ae1c4a6ddc19f034236ea6c6c1a1033a0ffc142802095e310bc1d182e495d72bfc3e28a7c95a7214c9604abb949e26d4554970315612abe07193069523038c6e3417987d218340bc4a71a5d62baa51ed4ab14cd1e960cf83fb088239b4735930e89b7067c0ce84da8f3f1e943cf861e9433068c0ce8401065127a63cc89e893fb2c0c557961893ef294c07189be93df068c0ce949a93cb068c0ce821b8656086c194492b8f864b1a453c8df259e4b2c2b046b38d6658ca322c6290c760e8c3db45998bc61f1c4004561ac1a5ef4ab544559f6e44c40a790d284d70ad42b08455074626c44d18021136a09ac3cc859913a2191446f88e1259e26044f798fe8b33) (ReplayFast.packedGroup 6 0x294a19bc0cf0e0a335212dc09505b20af44d589d126fe237c96592cf0c6e18c431480190c7615cc82c960d2fae55ac51589f7026e1c6c30589c708c6029c635962d213a1b443ba4095857a18dc3188629033e18ec82c83dd088e1104222893513c227444d189ab100e0fd420e825b1596283498789d71cda0cdc14b89b1012a501212dc807134600440ce801f02da392c75680d11336375c4f2825b135927861ee84450882111c15e8011003e28e4517930f02da03444f08dd6945f28bc52e86370c52067c73683ed1d6207c450582dd0e225f2452d4a398c7618a431b863120b20f74220844501c624d66f38de9261d0f76171863b0c5218dc3189059057a0f744e889a3136a26ac9bf88df11c2260441289bf0ed628ac4eb43dd857a24d451a8a4307ba29ac522493585c60af456e8935149e038c20e863b0c5218dc3189059156258344608a3895bb0af417198af14d6104c21c88df259e22f456e80e314ba2984b288a2b14a52b7631d86290c6e18c482c8a392c1a298251cc5730c6e18a4008801f04860a7c38d96030e2e035451c4a6b857a0b8c49ac63b0c5218dc318905900321dac38b8934947328e45568b03315e374a51cd57d147226f4a9a8ae2947351dc54f4a079b4e535475849358e7215cc0c780a728024dac3ba476b8e72567a1eec9bd145d09763d0964e8133026412e840d07860af43b583dd13a2268c4da89ab13ae201c1f582430872381421588df135a505c4d8476b857a0b4c216842915622c0c57f8a45152a10be09a8dd487bb103415e82e330820f74c57843911be22f42178a6116062914b28824301c62b8c503829e885f62bc206843911c2260446f984107a610ac39c96031c5610bc52e8a4304862b6c07185fb067d10be2178a2f2ca2294a217d8af02da10bc51c860b126a3744b73442f900e594412189f7067d0f765568a351562293c39c957d2c062a7a12ec09904ba0af45568a3507ea0f7416982ad055e2aa41bd96ef2c062234b5f8a9e87bb28d415e8aad136a0f4c0b682e3149e6104abe8a9f07ba580a12ec25d01310f7631886290eca1dac3b4942507ba631212ec25d057a62bc206843911be20a40cf8a41085d0f761ee93f894834b2c967861515ba062a12ec2bd315e103421c88df25964b3c40486370c52067c0ce82d308521c445208a4315261854aeb818b2c320d041a188d7227a09748d44a41855e0ab416982bd315e103421c88e113020f0cb018a4114d6558c36f8a38813305b415e89a1144e282404c8a0d14220b7c1739651143637ac15697ca9bd73aa439d8a28941b11042228dea813305b40cf8ea3013228342228e6d261d283675182bd0022068400c801f14220b7c7548a29101e24bc1c88a0c9d53289c0cf81a11d4f372cbc04ea3857a289c50483f5081a110450882df087210b421488df1452575c507409982da00440d08019003e0264987892f088a28341c78a1081330194248880f0c62067c31d81a301320db41b587df0ba25eac76c49358022068400c81a3033a007c201893506561034c514ea188023d6a72ec12f2f29391e2b785509c0b068c0ce832913ca04a44cd4dfb811e35da6dfc9d1135a391c1c8866499ab06840ce840705192b76a979618857b03bc15e8441136a0f0c0c98add0856275c52689cb2b1e37ec3e5818e95bb0af422080ef136a0e7421d88df03264b3c20683c3033e006401189b1028a5bbc09a89d7030e563c216933b222a43e44d583ab052e0c9489a869b0eca61aa3b8c583071b179c2eb42bd857a111c6df8192857b1dc4077838d1b7e266c15e8011003e2b742228409080a26d44d180d108762384440961b137e18c431480110032008c0968cd51cb92b76406930f1d5a1dc60778771136a0ffc41187b3072e26b23b8c37701de068c0ce843115b90e366df82bd01de0b4c16e82d90ee2268c1c68377057a0b4c16e8dbf0ee203bc16c89a3071a068c0ce8add9c0a101456e4e05936a0e3c4d6438d81de26d44d584111b7e266cb158ea0857b03bc4d0838d1d46067c0088019033a0af499d876f011e3d5a15ec0ef13420e3415e89b50736004400c808f1c090af640682bc871b3a8c07789a10022067400f84450812101420589b505ce268c06889ad13360e340d38ff5017a3a82751c3770022006422394d51d4636fc702948b075e10a416f4ea381de266c22389b500320044a6a8377003e3814a4589a301a203bc21d88e11102586c750d6a3137d381607789b5134220343188629033e067417382e50d6e1024702930f087610a421688df13625f3c4eb41b983725d8274ec1db01da0b0a74ad49331c9264e3e1950f0bc6264a1b1c36306ba0f82748c05d013653da745c2f92af53a1e31084729d0b4e5c972436f893e0dba741c585295139fe167930c9cef185c93a4e738816209a738c6570caa2082320c6bb0d6e0d5e2f68640869b0d5c1a681109137143c32681b1113664f26eac4132f423754c844e6fa172053c7c1420384064032139c00304e5138e25184e288f712a423d4e6b879a601215ac2b5324939a606d8f309ccf1d8c9924e65808245ca731c5e729d539861fd97448997108c26540578462015a5efca7d17bd0c2e32d830a829b0f2c0a64e4d833e509a6bcc0031af10fb60018e4c860f0fb4183425b84c2096a19bc297066d1fd606487f4867f))) (q (ReplayFast.packedGroup 6 0xfec05582870da2064483a89da86730fac02c819d18d610e436888e131aa5acc20389da862301640d0819d291e0082100cf6d040246da15ecf5f057a46d40f98fb8857b08040fa8f6a855b4e0496892c084b70f4441c4221817a5a94b0d41fbab2a27b494a84b11f5d0606a5589e68133182c635409584425ba48a481fb232901660cf81a1012a016416a82cf0302026439e825b136a28d455882bd09fa15b42a880db055a5834a3f981711261ee443f89972c7e279c19c8aa528562bc453f42bd812a016416a82cf04b628d44da8181057a18dc3148011003e1c5c06a8a9f0dd255e212dc099012a016439e841304b606041f582cf057a10e446f88e1259e22041a78311148a58fc501833915ee184cb26818d152a036c6dd433980b215b404a873d06710d3e1f584130872237c0cf81a1069e605c21497cf1c550d3e522965115c50ce60b684fd2e5e377a188c181056b131cbc0425b80b2025439e809903020b3c0cf81a113ae268cbc088df11c2260441289bf09fa15b4c0b82ad0aa1060604a933f057a2c0c04a805905aa0af45568415059e62bc521819f03425e8446f9817041a10a4549417f88765e041c78a7a80b3016404cd33f0129016615e825b00b22ac45818aff08260fac21c88df11c24b3c4c098f52ac62bdc3218ae280b30af412d809500b20b2c0bf809903020ad40ce8e4b0c6e18c4314863b11ea1f34a5587b7147a2ab43d09198856b0af412d80950c6e18c4314819d152e10a415682b515522ab4b01870f153e1b748cb42b5833a0e641d7916a8133025416582bd04b618dc3188a271422026420a834f152e0ab4b01860b1435060612d809500b20b2c0cf80110032068c0ce8311030246acb8b917329124f9450c82b48303025416586310c52067c0088019033a53540c0431183ea07c404a8059059618c4314801100320c44a6a86b724690c463188629033e06740c0c6b7044105fe04a82bd033e004400c83d307da39b404c81f103e6281a04cc19f0342289c7538a1080b30af412d8095052218dc314819f0022006438882e703de0264a6a822f02fe01941f68e6d1e1e369c78384910c9a016473e87570ade3baa0bfc377050205fc21483ab14ca1854214840d315e10e446f92cb105a2bac1068737136105fe140816d0c5218dc38886310022068400c863b0346007c3df892f07c606040bf819f0342605c21088df12fe5e8455693551c6505fe0cf81a1146a605c31a4099857a096c140816d05ce07bc31486370e22025431880110342006431d81a3033a007c04c83390f7e24bc0bf81810f6e0dec85e923b22d6408491b831104c228c21bdc1a32c22176219cc3cb0c5218dc3888f0f07da3ac403286050502068c0ce8339110e09842ba8dd90c3214bc0be85eb0b360ca40f58e0a8673068cb0888d2850352ac4f38a35155226d4b1e8aac84b7025415e86310c52004400c844705a20b340c8808f0d6e136c6f189a1144e2824b1e8a24812b18c431480110032025412d833905020b5c04786b709b626845058a292e3e2892140c28104b6025415e864506f629fa322c2bd04b60ce431b86310e9a0a0404a863b06f6373c55887e12579190e2f394ba86730a0412d8095057a0dec32283390c86293a322c281012a067c0088019033a29fc223844505ae2b2c6fd8a0e8c870af404a825b05020dec19c89b501c60a0431d86290c6e18c482c801900460514ba443398032008c223844515961e940a28ead067238d21bdc41306f6274452e8a9301c60f7696081352d390deea55841308620fac21c88df11c24b3c4c0834f0bde182c1bd964313ee62321bdc63b0c5218dc31890590bb21edc1d5837b20e220644fb86d1019e33521bdd381103d0d3e1f5843911c22604a558c6b2c9e1b443cc8cd502fa033c4f78a772ac61592140c33504b6025412c82bd033e00440d0801907ba111ca6a82e50c8a0e8c117819302da101c1bd87cf05024c3c1a783530ee23832140cda71cda0fb47838f190c8619c414047cf901e10ac987437b94660dec40788f487bb067c00c802303460f74215836b06da1f6c0a343dd8c7618a431b863120b2096c04a82bd0e9a0f740c88a332c061c3c66a817d14321edc96c8e0c87bb18dc318825b0e9a18ec3149059012a0af4a558a33088a580c721425b812a0b6416d83dd1422293c4da825b0c6e18c4314863b033a416407187cf039a29fc215883920be1da443048f582da101c98747cf833e418a1eec25b101e025416c82bd295605b42038337261e103421583dd0f9e26fc305964f18d61e643688cd51b7e05f44f747cf812a0b6412d94ab080e203c0b6930f085618ec31486370c62416400880190046023c0a287cf11ea283c09a80e3209523d6041819f033a5ba47b78f370ed20a5c7e147cf8032008c0a28a0b0f9e23d21eec63b0c5218dc3189059033e274452e8a271526038c0e6906284b7025416d82bd04b62ac45308b031c0e4dfc470898129560cdc571860b2c9e31ac3cc86d119aa05f44f7891314f5096e04a82db05b2096c5088a4f136a18dc31886290022006431d905901c6023c0418f3684b70af404a82d91c0e096c1ee8a2714ba038c1cc980287bb0af404a82db05b2381c12d8011003252ac19b808f07ba182cc658c6b0f321b4466a817d13de37341d89712926b020c7c343dd937a) (q (ReplayFast.packedGroup 6 0x160c34f85e513612626218839d2b82600c46f989313111e3e4e3878f0896113434f8909873a179425dc4bb320624223c7c9c70f1e52ac2218acd158e110c205933b0da2202c542958f0862112c4e5851701561a6cb3385a11c7a561c90949cb95a624523c7c44b089e1e3a4e3c443136926fe30987fd017e63d24dac5590aba26ea193c44b089e0c9a4d8c4bb2c5a24024d6c3d1079218ea46ec42d0c751e3e1f5860b0dba2374ab1420b8d42020c0d2820a832f119c3c787992d0e644c3688197270926ae3cc881d0da25a1a4d1c8812ea126864db805913b1267e205863a863f112c22796c50c1a0c7a18dc39d0635266e2db89c89313185421080db01c616dc52c8aa715da0e74afc95c1151a237c47292cf259622c40c5882f2c3204bc38d87b930164c4c510896583961a844b245b7901216da4a0d1570a2924fe228844f0c1a02d48ad45fd88a2113c2fe88950315214642880db031a51fc44987b9132e5d3c2b7848128a65cba49bc61331ea178c44793330ff923d609492d88b6f11342f185b711e924be4708a2c924f01bc01148fb87d656ca47ac451089e184c2f188c312421ff2478c99d2d5e4cfc4f148d388a2113c2fe889511120634079817a910f183c30589f090c31b74aff43278dba0c9a428c4811b0921063e38419027e4dda2dbc5b7124e414240fc19113f1202e215863a8ffb114422681370b711fe61fc93c08feb0bcca9c8331074645e23f9c24d078a0be41438e7f0092008a3f4c39f11e11f3e05a8aaf2d5d1f3627e840b320a31040b6880d0c123a0c26d8acf0b0e009c19b97c52e6a1ef624680228f6f5cfcb6d4321a8de5c6419045b78be217bc3e185b68f4b0f9408c96e08f1f5a9c971811313125c54a9547778dea009a3b9c07525ad1db60f893ca8e870b2c894474188520b441d2958484bf0ef412f89de8e6f0fac403841307060cfca8147318c1a260a397c56b27f116ce2d985af22151c0e19b82c88df70f3498840998dba0262378c56b298d1ae688591130b5e443a349c6c72fc119c632e86c9004d00460088e008cdf0044543466d802229b2326c011157d19160088d68800f0044003463b80222b0a31bc011133d004e00880128c6b0044a894631802224fa314c011126d189e008906e8c37004447d411f8022047a2f9c0111cb1176600893188acb004442844e18022210226dc0110e8513560088740887f0044405441f80221cba1f6c0110ff90f2e00887f886f700443fa433980221fca19bc0110fd10c4600887bc8503004472f426b80221dda11bc0110e6107de00887728347004437d41a180221bc20cfc0110d710676008869283030044337417f802219b2077c0111281018e008862680b300442f940278022186a011c011004d00860319440803f1e3c4114019873258aa008c01f03de01640cf801100320674714401f80b2008413581a10032008c0d1819d003e03bc3818409050a3a34547817f136a272c52689d70f9e0514bef89b082ff06446f7401f80b2008413581f7003e064471f401f8c5218ec00f87b700b2008413586370c6205fc5568a6705020e5c74491c90756060447a89b50852293c82c8a48830301640088023030204b408c90b282ff007c0fb8059004209aca558407066e6354368833902fe08dc581417f86224bb40bf4311b0ce4e743058564846f27447018a78803f07dc02c802104d606840d1819d259210043688705046e0ddc1d1831106621e6400f837b0876237c47092cb13024e744fe437b80420e9c5328ab0803f0164010826b03ee06740d092c90e0a4c0c00f801101a608dc1d383388623008402c826b03ee06740d092c90e0a4c0c00f9462846f00840d0805904d64c0c00f9463143107de02c802104d618a40cf8011004618ec0ce831107da08dc11a81f70f6e04b40c983fb087e63541bd8e4283ef067c0ce802100b208dc11a826b06220fb4a5581f6846f0164010826b06220fb4a558237079607de1d381f687db016431b8629080e033c71743cb8c5218ec3db805900420c4411b826b0022008c00f80d3295604b40fb83fb087e63541bdca510a5a659a188c059004209ac0d0819d062108de02c802104d618c4314819f0342067411b86b509d2138426a84e706f60c461888285080e064a1bdc629004201640ce826b0c6e06841bd83cb2fd61c3c80043cb8c5218ec3db8059004209ac0088023019e64421bdc6310c52008402c819d04d618dc0d0863b25922864387817d295607dc6cd905927f10ce61e580591bba293c407802104d606840ce816d080e23d44da98d5050a1f3c19c8619081a038c53f85dd06f604d41c5807d11ce061a1e5c0591bba008413586370c6218a40d0863b033a52ac0b6840720b2635414283390c320dec39c8dfe86f71f3c02c8631033e068431d819d046a08e41d587631066179c4a4434f883e4b7a19cc059033e00440d08019033a007c2bd85790122035411c876d050d0a063d08a6683ef26d407789e703ee2aa44da80ef155a279c02c81a1033a0a04bfd930325922a7c3688a8883ef2a0c5564021804203bc4d04021869e05b4513802114220fac2098059034206744d0843911be4b3cc7a8a1f03ee282419c84070c160a1455d8a1a83ef104c1f5843911be594450d8a2b03ee28a21a7c02129562842010ca2700b206840ce80210622) (ReplayFast.packedGroup 6 0xd043c186732ec902e60c482910842271444a8b7707d210e446f88e1259e2204beb960d11a628ac5c481790172040c74848d39c9e635c5c9860d13be2e2244ac2cd1b361ff61d087fc813b522c5c8880d01391ff6afc8b6a813b24e45a7824d0c2a2024209825930060ab421d8b6b11be0acc21492cf25962d741f097d7105e0f9417481330e3a235c04e87fc910f101c4438b9310162374ac78b6b169e55340a48135070638dc88a9939220e2d7413f83250305221e4438b5d07d6104c1ce95b311c204a4b2189811712182cab1881b103a2e443cc86d106ae59245c08b2d0bca1a94b658afa910f0fac1c895b311c226043d08913271e182c3688b89019e4d52229c88d13225864beb87b9025e114a422c38126b5207e003866d0ba51ff642290f080231cfc008478f87fe186a396c063104119be1f4813f0c26347a2fec4fd2cb517862c4968e8503203c41c825b07860a0430486c9267517063968db48b6f1044b6844bd82261a6a228c5250c11113e2b4966a889b160c6c184fd2f7219bc9c2431faf420c7c46f444b8d020ff435b40c5818a032c01143fd8cae195473943ad8b060eb21dcd39709fa15b4408806507fa067c2f484672b490eb62f49402868f1a6cbd28e72863f236c52081d905cd073672b8346834307341a44189863e068422183b9075a2a6c5538ab30bc226dc30981370ffa24944948907112a25cc0c4855b0abe036c550876b15550eb61dc831f088611442268191075a2be456689d90c2604dc2f085b9124a24a4483889512e60624b54855b0abe036c5318ae52f962c021d6d88b0f72016418f844308a20eb457989d7026e4ddc20e933f14bd0eb69bd831f0886112c55e89f91392183c04297670e962bb452c855f01c60c9c1d689832e462a3456a8a3f01560ce438593548897622c3dc8613100e1144226844f026e170449089291186225430788f087730c7c0d0844308a211341dc8a9b154e184421081370bc202fc97543b98842112c1dc8615063e110c09b818b111e4ccc3fe819113a1112e1dc831f103d0ee62db83b9063e2b5418f81a1154e110c55e88090c2a10844e485e5010a112c579990715da1a7c2af890913b5112e2258451089a113c30783f71186234c48184bc877318341dc85e310121144226844f0c221f0c49143b990120c7c2218abd0772272218fc5e7063d14562458090882f038c8804327882e04d407189ba863f0c9c18f81a10886179454d43b98ab618541dc431f834226dc0d08443063e2a6a1dcc60d12810c9e0c889b510e60c9c44383b913f6144e2b9857e87731144227860d0772201c40a83ad1396276430a8421118a17f42b9887f13424a321dcc60d08a2113c1dc89d913a6273440495772916185436889af13490ee6306844b08a2113c05a8515122a244444494ff0772144c30a8b048a270164289432790e626d4221878f0c1a0c9c4878905158e0164abb8acd0da2202430a893e921f141c2258451089e274c49b95771012185436893fe920b1834225844f016a241428a478f888627ac3c7899c920b243c48285e512e525062258451089e02d44a04513aaee186436885131012185449f857313f5144e225844f140a2c04306948b0a26650c52348878886221c4f09767139927862ad97671581221e02c8507110e5d9c4e5cafd139a27ec1d6c44b089e0eb24e0c23b088e08e24dac4432976272c55a49a182a64bc249bc1a1088627044ce89a1136a0c9c4e94887910e27fc3068ade905720ac35a47bd9302220497889e925c50686221806503421ef455a8431126e26fc55e49db88961134950927b289e4962484c61713c11ef60d089090f7a2b642b989db0c3126fe27e95fd26b51ef64df84fd0ad610c4221844b089a57dc0c9816d00ca182474185870b1e4d44a129247019603143de819e937f110c03284fd121210c40c9816d0bca26fc304858315d9278e5158a2292131d3c34f89090bba185c4f0855f137e179c4e449098342110c48489cb8f1e2702484d4ad121217944df899d088601940b689ca92131a7c225844d0abe24224f0c44b089a49d4928944f2529276e2ee81a10bce276a4efc7b32615276e4df8ad493af2bcc2f08ac693a327e42f089ea817f02fc2dc431f810a112c226831e93974e5c4e449c7a9f21cba4ddcf4701f926c623989ce89770f9457041a18976068430c44bb8ae612ea4d7c0bd22b5266e3068de4897712ec0d089cd08862b043c7c44b089a02142f2831f9f6e4964a9f927a834317743c785e7034226fc57c41a18bce06842ee831f137e27e218fc5e70bba26fc2218abd1392156c18f49738896113404284bc8343179c2ee850713361cec30b89731362522cac7954d0b3e1ea434d81a10e725f6ca00868d014d25ce28385e71336185c39d816d0bba110c225844d0c161ce441988390f720f0c21589732cee18cc4dd92470d1a17643f2854708c61e2c83b85a9025226ba4ddc59d08e6012c0c149af935e038c52549b1937e2bca4cdc5e70bba12ec4df8aec9313198c410478f8c2a20242ee85e7137e0e744c4878f15e52626228844f0c16560c47d478f937e0e742218abd09762bb420a844b089a522c51f899b2bd202142ad88e5120e12f225dc4430f1e17742f3844b089a26fc55e8559073a1a7c25d478f8f1e1d3c4c48443136a112c22689bb1336)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10040da82f3043502e61fd8f5b07420c440df9690813b039405c80bb013a01644438b7681cb02ec05c8409013a2c5ca45805910164cec5c88b772b7a2dac3688b890ece2394427977108862e0205cc0bb013a02e40738b1681732e4c05c8b7701ca2e44081892e81cb02e45bb841317260fdc07285ef01760274b6487390ae650042158b6b2cee0e14bba8093298a1e8436880ab16ba1dd4b6d86810c8102e65c980bb013a0fec213988b01721ee45c884431702179434f810312e2200c1bb839f08920b5c596410387ee040a072cb930176027407280e7910e06445bb40e5813a2c5c30780e51722039c5bb8413020e2d3c0a5818d01b61d2cb018c6b0dba2e220a5c3f72d31041e209860f26fe31ac47086dd1c422e22073c0e517222c5c1fb80e7111a040e44089812ac628745c440e781760fec04e93812b562dac5ae83390f6a0bcc1d081bf0655039605c8192818322044c080c0817702745a080e502062ddc20983e701762e4c20580e70bf6202c46e958f2a9a2dac5a786d104863944bd080ab11be1a6c46b833f05d606140a48b5d07060c9488a40e781ca02ec5c9840b02062ddc04e880b055a2daa05dcb4102062ddc1f38413013a201c05d85ef32122e4439c873b10722d3c215824326fe2dac63588df067e1ba406d876b171102ee4038b4102062ddc1f3841301ca02740738b912f421b7c4708981103202ec1218e51060e02acb338b5c81cf040c5bb8b41013a1cec5a7937f01ce2384c508b8882070644072c19301ca016404e40e5962e2d0404e8b930c1e0f7c5c480e516ee104cc848b910e7638845a788e126fd039e209809d26fe237c96792db0ed5039658b8b4117260f7c5c4809d26f65d9c2b5873f17221b7c83a80ab06064d5205dd33f169d02e6bb3809d972a02745a780b9172255b44cc885301760644ae08b7681772e5404e8b4f01722e44ab6899910a6108458b80bb304e2dda05dc0e517262e5404e8b4f01722e44ab68995109e02ecade8b892aee110c36897711701039604e8b4f172a02e45c8956d132e224cb0680e501ce26644298991130222043929405017609644e2937f16ee0d14060c18907ee183c978817b2ac6040c01980c0817302ec05c948b172502e60c480bb172a02745a78615084220244e280b916ee5e04b1283eb11be238496792cb2fae5834416882f01ce19cc14a872706820f04083878702962c5cc528b890c16619cb7386490c3e244c45a414b83124b8caff825f0c925d9205cc345013a2d3c5ca861508420fdc0a592cf25965834417829501720d045b5414b81760b6c1fd8b9510fe25fc72792f10db24b8caff80ab02262d743cc86d10ffa5adc14540b981721ff437240bb83122e5404e8b4f0c2a108440489c51682090c0a58b7707ce5e8446f88e1259e4b2c46b834111725f5cb06882d105e55b408380db01ce039433987870e361c9c5c8829b040e2e4c20581ad2c064cec5c486d11ca2099405d81ab2a9106b60c489c505e222cc423890b035a099413186e701565a8c5c44207af4223844c08825040d0a6e58b8b07040f580c5c4414b813a2d3c5a08243172a10840a58b912ada1c944c88995280a22fc097829b0396081c5a78b9517221c945a08809084618e45ae985905d20dac1ba83a512fa0b848ff414b8322052c5c99907171202745a78b4104862e542108809162e035c1f980bd2c36405443f84470882235c1a082e925ee2daa0a5cb41013a2d3c5ca814b17221b7cab68991130257fc1a243418842202496792cb0682235a0a5cb41068a0fd404e8b4f04862e5430a842110120f7c5c4856d0f064b3c96588d72fae20b41a0960d105e0ba409787b916d6036c38d84230aa64bdc0a583748f0721fc4bf8e4f2f0657fa372c3f905e6539422946d9affa0d160c88b16840f04d45b5412385e60e8cb084117849a10a4159970922de05340f1826a817356ac5ae409d972a185421080b916ba045c0b6812316ee0f9421c88df11c2239496792cb1172232c45897d72c1a20b4417812f01b61ee438d83451726102c1c887c516d6602c9898b2d0396081c04e8b40862b09346de82cb18e5081e0d382070fd655a4bdf8314868b2d745bb842107ca10e446f88e1130228acc2b8b888247064408b411ba69a5fda08bc18901722d741488b950842271458b83ef02462ddc21c88df11c24b3c44097d72c1a28ac5c4860d02f2635c08b811b1d21097e0c483ef08722384440860f2c9e31ac72792f10d82026c424879e82472c5c05c8b5d172a56ac5c9825f16820ffc5ae841b072e2daca778b2d2aa6048a12fd577084a0934166870d269a2e2443f83448247069cc4b989481732e5430a8421017205b4201812317262034afc8b6b08520bcc159944307c22d04120825303222ddcae0839d07ce237c47098032f6a347c96588b901b61c6c097882d0f724c4c0f181e10c52067408f86d106620694baf41238c2a10840c88b772f020fac10688df11c22dac96792cb130210a417997d7105a20bc09787b90e360dd40f09667024603145c488252ac62d045c8824d059e589c3d840b9972a2c5c05c80d9172502e605c8b41060218544e283df1712097c5bb86d9172224b450a897e8db30fe43fe97f284bf062430783f30c2a108440497a118d6593c46f86e50db2097c96792cb11ae5f5c416882f020e) (q (ReplayFast.packedGroup 6 0x4dec39f8745311602e404e81630ad6203c27e88190672464c23781c4903359dc0a486271dd238d409a88a50abe34623feca2b198e35846a580e30de70214b8d425faeee052ec7789c68173058c05c814b05aa1cec12f80b902c6052c04e97511112262c16a85730e7a54243bd42a185aa3a3432a83fb1cc2093428e84590de608743429681004e204402a414b813a052c65d82a11c9e21fc96796792ece355a150c0b3190e0b6cbb3825f9aae57e4ad58d1108ae33aa0a5c09d2ea202d443f8889259e262cbb383df0296097c1fb860f07f60b6cc088457020e038cb3c8c53010628da12fc25f1a3a331c20c965482973174b3c8c9282575abc9c08ca4817302740b180b9267e1ff4150861f2bf256ac4408889131657fc17a8453029658f468c40b9813a058c3f980b92cf25c7c44689a31aa502e604e81630fe61ff404e80e3083a4dec38d873f103204acbfd83df0172323a095cd53069e110c69f40b9b1160274ba897fb016a21fc444834520ea4b3c4c5818725c604d43cc8d190c96186405c812b0b3a4f3c75a48198e36150c2b7861720fe2064bfd834f1a7d20662f28d468ffb3584bfd8d568fe7330cbfd8cba852b1cf4be5877d0ee61bc20b1c163052a15e4bb394bb17fa1fcc16a873d2f961df437884d10ee51fce30a842109fa15e404e8bc92cf2224c4cb882f0e36567c3788785a9ae0034b39807526a2008c262858f02e201948a84295813a058c5f8976717fa182c2b987851792109416a873d0efa1dec32a95f917ba115c14a897f11ee4d323c2d76717fa1854210860b2cf255f44468893177626044cb82db105e1c6c3bd86d1103a0fc45ea84572bf22f720b1cbf90f0a02743f98bfd145621dc456897f10e22eec1fa86df10321e64b8f8bc92bf21ff47228bdd03962f54a77864b0c722ea4089812f01060e7c0b14871ae3e2f242128a2b115a0b34b8481cb0ffb5c7c5e495f917ba53bc5d48083073e1a8410447f3813a4dec99f871b29762f24071834f0bda2fa21a7c55f069d1e165fc809d17e21b743fe87f30f0a2ff23fecbf1013a2eec38a80d72af11fceb8f8bc9084a1b742ae82cd049a4d344ae897f2ac60fc45ea8d9b074e542c5d44785a6f64cfc38d8bc90e4f038c359c6dd0aba263c3ae83b707664b722c0c73b195a038c20e8187026a5b242158d028a370214c3045098202064a23bc0852ee5065e2ba8196869f021434f970c832f17b40cb4327a586393a080c19102010a66042855f0d3e21c407f4265a60e5832080c299020209942bc97cb09fa0c9c23583370bda161c7084327af961cf407684fd0af205b403286090b0e2124062847126a1099614c826502010c1e27e880f060e1822132c265195a629463c8243013a0fd427e80e30af205b40328609060e34dc30a8a2b069e25fc38d94d72a6a599c368985519b50c1e27e85792bee5b042c7935084cb17b4afb4117883a038ca4e83270c2a340c69b810588565b22080c2990202062404e85730e7634dc30a8d2d0c16201c39e810518f2209437480b712fe261c96792cb11762444beb960d2ad65864098813301b60374339855109ee146c462826712ea1e1412388ea820b1cec69b8d2d0c1605b420382cf049a0c1c4bf89132bf2336c08b8d0282030a64696857303120274656957d18f2038c3058aa3100e1acc69b86152cf257e4a3f888d1126340c3dd87c11302265c489956b19b61c6c39382650ab634943f988170dc61424485891d118623f423b85812c4e599c0948101026204140618023090a154c4b5908c8fe71e642f696670252638ca6b42658312336c179957d18f2182c551826518720e8c0da94f5230a1e6440b86e32b991ace39c8839085605246818135071644ac88a855b075e349416c86b285330a6404e87f31a6615ac44384431a4a27cc2af8d370842185451588690ff9221e36886df2cae31e23fecd25010a263450980fc8b2f033cb20859726a11fce14c87fd0fe617b414c87fd0c3121262318587066d1fce6998d2d0dba02742ae8d25010a4cfc69b95f91f5e4a6c68187f3012d1ff630b856f1a4a1794699869f1a5a1b7499f8d372bf24a849528d030d7a1fcec1a87148f63185c7db46e58c2e49622d5c0850abe0c9a14ccd33053234b404e8cad0ad613f43d8855f1a4a1b942f68467270a31e4055817d048616ac3cc93f48f6315ac699809d195a5c7c69b880f05da0b8c8f642ed89fa05b4067964127de4d4214cc09d195a182c2ae957d0dba31e4203879f0156060c08981890c16157436e879f015610740718aa32cce336c1f883970f42244c97e94af264625fc4c386970d321c7c1df82ed05d64b3c45e886d053224ec0c380fd1146582a3cfc0e301f621a443592cf121a50ecb5747878aba0214b8597708f0715bc692476b859e3632373d6f512c51b9606785fc8db35b7c14f461fac7e5d446434345ab5633ca1a0d16f12910c8e5fc83231a3107160e29424867f0e0cb3a43259356206a183d2cf269a5bbc2148d028607324c62e89bd18f10a6e62e8adb18f10a564898bd485170e84372426581c61074041949c84bf59e4b778ca484370524bef8d1a840f3314b8f8d5e835b06141cf94ef18a106ae21088092cf2038c121947f0f725e1a0c2d5f91a35052eafc8c70820f244c64f410384d61fca073c4090c750396c2f93808177) (ReplayFast.packedGroup 6 0xc9a02ec09d017203f40c4805d041a0b9c20997a111c22204b1f88df053602e404e80fd0312017410682e708265e84470898111be4b3c0b6846b085e5f2c39e80db01961b44654986681971bc40b684fd0ad64d54b3580cb00ca187e424915088d713f420997a111ca21b446f94bb0bda0194304858f26a202ac23b8a2b1a9510be5158d6085cf324cbc0881911bd083639d82e72b822384440820d2c7e2fe420999090ad61d2c2f7947701b66232106c16d101e15ac27e874b04190b9e40783eb082610e4470856b09fa1d2c7108bbb02da08364f9811d8c1211ac424405d831203f405c809d085e1a5cbc088e11102187c04e80b9031203f42178697041a105414883eb0872237c47288e3259e4b2c458887b05ce1d3c39e86412ca22b44b0696192fae036c02e80dd0f7204bc09895932626311c0e580830732082410287f1034e06a4bbe811d0011190620a83eb0872237c9658c871476182cab5961918d6593c36086730f021b8c191c72912aa1902173c41507d6027421c88e11302237c96592cf041a10c438a83232ac6321c36f8dd52c1a55acb0c812f01b61c6c3dc980b05ce47ea106c3eb0dce59441068d108dcf083463846979aae5944649442f813a0fac39d842d296a0c8c34b842f0fb25704470888111722604ab18c870dce187c5f846e782da100c1a082410dcd10be1f58413087223844c09563190e10bc688469787d6591cab18c871c8a33aa14dca2b17f9062605c80fd03120a6ca55456190224d9214dc0cf02da15ac14d919309b60c964088e8285375904075960301da06020c4c0b901fa4cfc04e84310312064c99f809d059e104c12683eb0872237c14d8d57041a4d342148d1085371cf42b9841307d610e4472886d11be4b2c9678407059e09343058c6b2c9e1b4473f814d050e1de405580c90a360a6c9a6960d0ac210a406d82132ae10a6e3cc816d1a9621242f6817d31c618220c4c189082609341f5843911be239496792cb11620a6c6a98d57041a55ac1ce960d1a221c6c06d8429306a0b2414fc965188d0a6e20983eb087223844c0816d0c16558c12e8d612bf233cc53e87fd0565062612683eb0312183cc24841305365b4421c8c6b0596354c67588e50da2311c1ce84011162020c350966f29890a6e1f596d1087233ac82b88e083130fac5f88bf92c8e558a07ec0b901fa1fcc0c4829f08260fac21c88df11c228ac7108cc705362f2214fc32526fe237c40c8243013a4dfc46f88bd09fa10442bc869729ae1c6c071829e8d2f10441f595350da231ac2f78ada88d302ac3688e50864b10c40c9829b82da0c1a0c4c7f301fa02e404e83eb08620b8c209829b198631741a899090dbe375446f88e111ca17bc746813302624b3c45c8981109e0634056939d01b6580c515871b0e5e331c3ae87590d12203c39f855f01e63a0c0138cb32fc6099c3cd86970fee11a42f682470312474a14dc56b013a0a6c04e937f11be22f496784fd0ad6104c647824301c65abc14f85ef0e3631aca6b8a1685374dfc470898107d610c43cf881d064a0a6a40ecc7f073a038c042855f09fd0c962f785ed06491fce07e80b90fe61ff622180648fe710c417681928f93388c9bf4189831223aa3cec1890f391ede0c48842801306240044737831220ea320c18911b114260c4891c8607062441e420b8312211a083c189107d03f605c820b01fa02740838cbb190e090c4de80e30e6e19046ab4107820e594462e4107882610c4083965118e20414181410787d60e0c21988df259e595207ec4311c36062404e83eb01fa2f2465d860b073a56cc46f88e111ca4b3c96589811162041cc3396e702521b4436b86e30f3259242848c15198e020cb0697d72ad6586407086730fd664c410440fd882602749bf80fd11be4b3c4de80e3030e355c09a8641ad9210ac68840fd8c160274635850901fa26f45fe40fd937a4dfc472886d11c226043058c6b0da2593c3cc83eb01c6097407e8cf701061edc62945098da215cc39c94012d921dec3ba842b05b21a04b3b864081fb03f4b7680f8841702e404e820b0646142465d8c870f3f1b7c1f580e32d59142630586dd2ca231ac2088c5c8647354cb288c8e8417027410583eb08260c8c5fc8d531986101c30580e32c9e097421c879919e6237c47281292cce4b3c43680ab030e146c07c81351a8e020c0a7815714fa17b462790af05e6426a191c41307d610e446f88e1259e2604ab18bf1197605b420380e315b626f40c385ef1aae04d4b27825d1a221e646758ea105e604a4b3382710661082e04e83230c1e027421887f32ff64dfcc24841111c22394675964f18d60e7444088b108021e6436894c525e202ac0899639188e082cb1b43239aa616dc661416385aa0a540b14101816a1e7a05cc1010172142214ac5790e7a52ec37884d10ef90716a70814682c715e414a40b9817207140b181970af25d9c1918065013a52ec51188190eb61b44b0a8705a84a0d162c794a8864715e416d87050ef61dfc33f87050af252ec3fe942508de16742cd87c884bf097ca6b41c58172058c0e28197068a4cfc1914345813a58f499f8a230ffa206473082cd074e025cb808a2b18a50c8e1a28d6107f257e468c832308a520665158c928ffb288c51595ab19ed07160b180b9013a07147108a2310d6110c3fe41c58886))) (q (ReplayFast.packedGroup 6 0x355a0c2c40b11ba110c209839d087623944368907109e061414e8d4a85471854afc839d2b82371c68888df11ca036c96792cb11625f5cab59619025e0a7e38d87b92626602c14f429d957202c20c2c55d0d3e1794bb8808508ee1444260412b8202017404e812b1aa6330c208818505335b445fc4185873a06141ce840b101634640d4c0e3082204d40d441858876269c6b0412b813a040402e812b19760a740c2840905310a760958cbb013a040402e840b05330a7440580e303123442095c09d020201742ae812b053210540c296d108122f2499d87250da20a8a14cc09d0202104cb688bfd0202104c04e805d030a5b440bf8bc917ba038c0c4418585c60612095c09d020204ac20a829885472584ae0412b80ba102c080809d26761b440958cc701c61e1c2218d4a8257102c40581490aba4cec36888230f320e7421d88df11c22394967890d109e04acbb8875d0bf217bc38d8519106602ac3dc869b0cf638f42ee91150aaa229214cd71f14aa02c630a855d073a5704c0188df11ca038406e92cf259621b442797d7105e586413b81310e421c743dd85090416020405880fe8203040404e8d331a5a157402e82a318f202dc370829917c61834b0d8983110a036c488884f0a3213dc3ae97710e360c9a14ccd2d1a66027402e8101054631e437080b70aba102c46e8d370842185413280db131a1c6c14c954d2b1e349432e856f0e260dfe3648550858b102c1798123023e067431496630d350a8e699840911ba34dc30a8421049a34b42ae933b0da2263438d837f17c602d413280db054610a4c1a82c9058a30e44a1827f12a50a8e69b8d030fc61f14151903286ff102446e8d37101a05b4afc8d03306a0acc61c83b10d420e7c04192352456473402b8f86864f391c6924101813a34cc696855d00ba32b41938be30c1a255c0808c790da20d3e204933a864f34cc193971f1a6d0c9e6998d2d0816202c2ae80d919b6340c1bf8149075604d42d5878322190c8e2818062860f13f49c5841e85e315c497242e7873a2a42155c8b907ca1044121980d30b103260648022854709fc901429d9aae5c7c65d4269816e1b84134429b8e121bdc01342778d321b6c3b0421baf161d9a106cd610f8a3462103cc310f8a314a0bdc3ef02f5075631294f2839b0e149cf41ad8da21d6a0c2c09d01ae02bc80a41638416142208ec26d04ee0f82057c0af016e02d45dd40af990e02cc5f8405d80ba058c69a81cd015e104c08e8d630c2a0ab468d8a1511be5e8421d8c91073260d4628411d82c602bc0e6880f0ad613f4a5a874b0a9a580c03a868d091e064c27e816d0239058e0e680af02c6017404e80af039a357c99f8d630c2a15ac50a895d030a036cb01871b280a04d468d94ef18a213f4350875f0eb2157c0ea41858c2a285445688692c1a224c4cb956b0e3606b40c294ef18a2020c35080f90412072c0c8845917f602cc64841cd840e0174662809d039a10c40578193041a358c30a8adb314a0f9c648420d839a10c4057819302da0c1c103c05d198a027407181cd0862357c1038d63073a10ec472886d0de635240c980af00ba073466284fd0ad6203c0b686090b2e59ac9c2846919210756368966b1a91073602e8d3500ba3314057809d039a358c10396790af2224c4cb84fd297655ac38d86f10f0a580a0e6c05d084e4dec38d820d00ba331404e80e3069e0a6a0d4c1a9030e1ee444892cf106622fc46f871b0db106a62098383026a061c448888f259e22fc46a88df039905de0da847c81f70b3439e85730ef60a843be40af80ba05dc69a8413013a355457796d117f605b405780fb1ac6202430a82ad1a3610a40ea8c9107ce02dcbd088df11ca4b3c965886d11625834beb956b2c32146c06d80e101ba04bc098871b0f723524989980b0ade072c62898f301060e6410281a7035233d4105840305e60f843dd824105e2235a0eac05d013a18541568d1b0852104cb688bfb02da101c126983518a2020c1cc843b3006237c47280db269a605c43688b1059e072c15581e11abe08242ae86a301fe3524055856f0306154cc79948905463e0207dc4131aaa5b445fd873b085a357c2ae81d519221c5405b83510dc2238447288b910da213c3a597e32c6203ec28d87610482314406d8d490d2a0e74abf856f244d0756216880f02da104c203824d07c20ba40ea8d1b056633d4c3488e510da1d2ca5a983306be314416480832d1907562098383258204d446f88d12fc902be66280e3015e2a646b140af81c6062468d841308560e7421d88df259e061c09981312d92357c68d839d08762394427886d11be22f42158aef0aba440427f8723016202bc041810711460754b87829c8313104c1ee417780ba35540c48d63013a0b9c212819117f602d40bb8d5f05aa3a34747901501ae0fec1268e612e12015410d417780ba355404e81891ac60b9c0c88bfb0c1a02d43a7855d02ee324406b87150dc240c20bbc26501b6109412682cd0a3a4d3438d886910fe501407f814f02ed0b9e6629679112221b40c88bfb016a146c14dc4431a91062602e809d084e06445fd8189267e33120c4c0b501c60624880820dad92357a0c4c0e310d221acbb58881076e53fa07ec0971ead032e30a84130132182c1f58c6b2c9e10e437186d711be4b2caa2956b0ce61e0419140b9816a) (q (ReplayFast.packedGroup 6 0x60ac39b496590464cec32e87130d8e0dfa4b1c56f0bd65b4a4b0c53928d1256e1a38e6284371f1410d4959901a0c8c2ca4955a4964a242578fa692a70ec447583ae841b0934214820c9293634c2728d9c9287484c810850d2455250698281788d671c6c359443d816a440421e8366908b203cb7287db108924fe097893b8fb61dc249bc79911e924be0b684070b0124b63a18299066d24a6b1381812a2a008a492c12f0ee1248e09b890f921e51ba48ac91528dd21562f8885492431074c3a491d96d202cc637491582320e5cbce491185ae6042487c1192f39242e1b682f9028d0f1e1e3844886930e0c1a4490987465d0a482c3a106e523f6041976e84db09b44ad48f7872e2d5a478c6870681094e12988ea90df1ecc437451d8a3a116417d81e305350cfe209833e91df0f9c1f28b3683930e9c0e448eb88524f0246dd4892f59236658780b71765040e001810290e30e8443848d38f425472462c6e91ac922f6b0d80bd2f1122d6c58886a83430e1c0d048b1aece33023a2c4811159122e1fb8744868f2034443850502da20bc244848b00c60d1a42dc39710b522b696592cf2b425f5cb0c85ff1cb922a658c961b1685227e44f80b5016e2eba44fd5e1161922566d68b1d017a2d1a3c0c04f0f0102a612780a8889b17a4226466f883219ba3d2c38f0f4914962ff8524907b50b441e488782da4d6a008c01126f51b9e1f786e68f070e7c3c147f988461fe21aec35d268d1326264953e8e8709343a14871859a366a1bcc3793271215e2098d1e83cb0cdc0f2437b85060dea2ccc38b0b3117ce20585f290930464a224847880a0674411434783020d1a421c4112f4120fe64b86dd19310a7601f829c907b4f843364103849a040a41dc6830ba520be40997b0903b4d64b14828687fb0ff435a47fd901a1ff4aa6481984f655da3fec01f05351fce35780268fe31b1c33f87630e9919ce867912b029e3eba20fc14d07f659a42244011884e0042070c41f20d9037607080dd0415040e0f081031c910bee166824d07f619ca081c2fb03c6040a187c583061e500a3ecc80d26b51e7e40786088f0f160c2d247858caa6002276c4f309da19649d1478387160e5c60e475f8b06570c3af80908f034fdc2d088268ebf01ac03794f0828303240be81411d151d6e11c993f26910c3e18785a68ce714a433982868eb364bc7c3991f2465045e08b9114837b10bc0de474587e22f5a039c07300d208f239bc2cd049a0feca8685288e53188481a472582de227a391cd9129011c860aa912a8e17158421746f98c0a5cbc03240a980460324054451595ea14542ea46e785d60464c2746e3897212b47c546db8e8a36ca0dec40103791b662d58336818f050c0a080c68daf100488146c38b06174c03c94208d3b13f42b6854c8d2f47b483680f51ef519ce02493d08cd34b3c965960d2d8655aa320c04527ed18c62c4829a8b5705bcbd1429f89fa15348c9864c818f0a7c06380228b03203c1268a6e8aeb104cc3444f789ee59022b8c39d313913fe0a8923289ef05b406784fd138511ae1ce838b08d511f60a18141004511ae1cb8cce88d30e2c615446785e60dd2217c70b0df2009a14fc29f0045107eb3691ec87bb433c895815124550c9eacd847b11de48f218ad233222a055c7c343078b12175a182cff720ba168a162ce4122d50a8e186918e853f093ca8d4299849a0b2c14c429d80821a6a14cc4072df5091e3b583148193030c064420d85f22a3a104c06f3061081612682cf0509080613581b90c61077e14282890caa4d9a0ebc191006d072e17c8336822f053c85e403983be0b8201bc05d0072522c01b870110ce20842bc96152a6a0c1c056d779284900de01b8192800b00f43298004806f045c01c805d2916563caa686ef0ae618641ce81cb0da2102c0b6874f101a0274221861b286e167c39a85050d3602acbed80d5290200a43348413040a0f9caf488df11c2239496788b910da02b48a397e304ce066412382092c1a5f5cb7780db01c204c42a9820b0e6e1a0c97288a912b2215c0eb8729236e08047b68037236108266ab851b1a9508166438a7118fd072e2b986192a9a1bbcac7840b29161cec39c94010be61a342a996a10b3e1a6a08bc03900ba15cc30c809d1a5a522c63c80b72a9a1bbcac7840b039634dc30a842106ae036430d859f1a4a336c39a869b0ab602141cb841b2fb6045c4a58d03290232b406d8f812b260ec20e5d48b18f25534368840b0e765b244058581280232b42068d03111a223c3dc8243071604d498a41859456237cae0412b8aea119c2f684ec8073064c01c805d020313f42b5816d101a563ca1b861881634c4c0f187be8073040404e812b267e02c46b08d53082a0a64058805d0256040404e839d267e358421d88df25965864106839d267e3584c0180db0876237c96596190f724b3cbeb812f2ad61c6cc058c4f2626078c0f081cb0f821eec471887b11ca22c406e80e1082a202457481310106082410286a50d3a1fc46a3816b0ade00e42a8820b0a0a140c28482c50d8633cc1f28304816301740958101013a06140588bf107d24cfc6ab84150872239445888df25964b3c1ce86152dde347cb0696192ad6344409780db053d02c604e805d020204ac0c2829d082a5b444fa80b0853b4cfc56b8bfc830b102c46e81850546) (ReplayFast.packedGroup 6 0xddc09a8187111e110c43d974119c90da625e8bd706d2044c484888d111e2204486887b0e8633e4abb84430da233944ac80850bca33cc2f88137084605a41c58cd68e8712f45eb97510e8517c61b48909111e4ccc43d888d121a220425e8bd702261854abb83ff08861b44672808512b233cc09b87c30b7605a447e85f106ee3094ace844905ae31a24acc5e70afe52ec3c3855719da116c05a85169213044c1a597d72dde33cc097814f02a6335c2f385830ee24b646e085a50fba1d7c9f38d8f12b10da625e8bd71212287c43f92cf06d1287e978975319f233b4ade8c6912f30fcc4bc436986965f5c679812f0bce15fc96c8dc106d233943af98ab010a35ba484c615097a2f5c484887f11064b3c43d834b2fae5bbcb578cf3025e335c6508dc129de3394612839f10e92426978975319f233b4ca387458b3e52ea25eca1f16be242467d861514ea0e74548978d19e610ec46f88e511c628ac3a2886d10f633b4672851b019621d405584bd19f1287e0c88cdc9213064466e8909081623744058ca119ae2d7c0d4c383035127f62e78e629213064466e8cf907d60e74b4b95b319e6238c9c1887b0afe335c5af81352e8215bc672488b884218543de8991111a2146b0c818b0f471ee4492474393c633b231bcfaf245650d48f645438c2a2142081c10330660b2c5118a1f080e2892081c2cb0e86027c31b816d080e150c51081b90205150ec1e84290c6e101c126816d0ac21d0cc1981d903de0cd451387a300e2051c17c85430a96136c1f081b90cbe3bac76c8ec51cda124ca2d47a383b210a448482cb0c6e1e8c513805d13fa27543a180db306a34f469d8d31304a222cad849fd93fa60d43458cfc94535e345be4a278c6e1d0c07681408c6f18dc512c3fb0325288e39e98328c6f1d0c04f82cb049a18dcc6c8a218dfe3a340814637859660cc3a181d9049a027c6c8982b27a2607c31b81b729ba195411c4a1f849a61149864a1d872e1eaa3a3c7d70e8d286e30680b5146d286632a94dc902720444098026942b0f0c7f8499d80de123a4aace8526b1170e2a385c28dc726743718a1512aa12ac9294a15896e636a4c7cf71238203dc80540f581ea4192127c407049e032414242cf980a309c614898f18450a1e16782870e7a15cc0768e9d2ae1284e2098dcb087128463e184212ab5099e05b86e104cd0c7e20a831e93931f0c4e44a0f88223784b5449d98c262b6a2b6c16d0e7a15b21dcc16d0771091e06782470e1a14a2143c40702da0a1a081c24d0852158411b8102850f03ac39e8103859e0934214856113fe078c081826b050d15b6acf80ed0d3a15b427e86f90b56122430480c50b122762506c5432a4d282e09b80368e17093416683fb0a523a343854a09910e075a503d5ab16312816bdd88fc94072034c55491db1de520246cc91d11b127fe167932093af15b44eb49fdaf1a337a2d1c5a70f02168a4ddc3eb2a45207e2b689ba8d6f0fe435b47fd880e1ff23e7c55d0f9d1b8e2ee86e2823b000c08e42a18ec60a82106c16f041917a640f933a861f17a418747fd82da1ff2140c2811065080e1019184834f1a840d3919491b323645ed49fb8dbe35724fcc895171d25ce1f3897293ef05bc2c389e093eb5c8459c49c58c0e2712463ce8d118d211eaa686ef108d20fe41f8c8c93e7163c46349f18b0663aa129c17104a5138e2cd84e2923b02d448e49ef8852078423349ed83c6119a4a4c097022d1b663e18c3489cb13f436c44e39b62416a26bd8d31292139427184d693d74a3489585b124e9272e24f9276822f045c4e549e9a79a009a356c6ad0d62009a4f3c7b92ab907261fc81c8928b25147a849e5801655924f0c80f2951277ebcc833893b71ce42a949d9833e54d24ebc19f0ee9274e04f802293a315b4a1241e783ce18e24e6c4052d8d24461fd89108c5b18b4bfc444f89fa113a08bc11702b6055484a49cb9eaa3e1c0a88f4487130e24a8f41bb837662ea4e4c7c716e1271e2b689bb0d39271630297908ad34e5c032844d8ad211346e049bd812e3eba4ddc73509fa0c941e5819f136f11bc29749b580ca4d6a4d7c03f27d526ae9cb803692e35ac497b496f8f4220044b78971123e2604be349a789fa14cc9ef9526934b104c3079908933b1b8c4ce43c5878a541a371c9a50dc625524d2c4a7096612d47c749a3845e0ec24d0cfa7283e12847cc499d9f1a3e924c4c04f08e525a603c814692cf118c2d447a78d0e009a399c00b02591c0636887008e5b1c243d78e728e031e6441343038606259c3d345c18e021704b63872d07861ccc41a86810ee922f61f988bc8f5704640b387ab121d21564b487a68d6f0e8417998cd0d6e579c34084ca8f57215443b40e5a7020394c9b888d0fda232c37342ab910263f40ba85f5055517863d585e0918323049f9471f93125092375c6f50e0e0c4236ac39d0dd517ee46f85fb31511b3e1ce89388d8b094436744f98c9a20d221fc73f087e193432285e0849313e438f86d504921b124cac613070a04fc3e39519076a215a0ccc1990336235a4c7c4210037006ca87497da77239524b9c39b086918ee202863a8e6f1dcc2a8451d8bce624a18ec31122c906ce44e81b285ff0bcc198401fb28e55dc32e83ff101a1094166824d1cc23a34547801f03220c7414d84db08b214740ee82ff001e)))) (q (q (ReplayFast.packedGroup 6 0xe5c1cf8bb1173a0fe41a08457014a00a44a88b0a835b17ac0d6426584ca5e345dd82458bd60912132d4ab176a05ac5de8bb704ca185cafc8b0b17665c7c042855f175e3ebca77809684cb52ac5da816b177a57e45d98bb70bca1a7c585971f010a2ebca7780970d7a3ec2122c421035b15bc2a1418d8c2a1084473818a82f704d471385fb06f105ae2898bbb03265d9cbc68bc0820f0644bbb402982f606b40b582d705ba0b44014818d048a06440834245832215ac27e824526aa02b4b0a98ef29ae1cbc9f086891026113c12fd35b091d0916666842116a61adc27e856b0c2a607407494d701b6252c2af9385196d063616881ad005205ec0b582d705ba203c9bd8427106e064434381070e7e52ec2b5818d0e22464cbbb98ef0e5e171c221848e831b0b5c46094ba820f2f3435b8b53197e1c5406b855d0dc2586c81488850ade21b428d8cb6805305ec16b82dd05a20ffcca380592aee00a45aa8107031a25942b78cb900b2330405b8191179e22d428d418d80b20b440148b5502d60b7416b817b328e55dc0838cc10aba036c0c88731179d00a6abb8059328e0b5c16e82d10052041ea5d819101d25ddc2cd935081d313f42b5825e80530b5cabb99470cba0b74389850307fe20340bd816b05a200a4223819101ae03a44b285570ade185c4148107178a32c4b0d887f110a4b3c43697d701fe05540ab901a820f108404280ff10d221ac96788812fae4bac083961b31262f22083cbc719760fcc0ba81531b921f62074c50301b65834448886d0de603a4a66861900ea56d4a1b40e98aae15bc132889f196100a6abb99470cba1c4c28186cb0d8e1b444068b4d13521854210819101ae2c3445e961b048a21fc96797d7031a4bac098813301b602740749567058e16ac43280230052041a0eac191178d05ee0d6816b05ae0b741688c61166a0164abb81d518b6157463183ff03222ebc44f860d04ca036c4b2856f18b211dc43580d9110205ec62b41d598c6185421094bb0ad613f40ea8c590abe0214a4e80db04bf1cbc41e855083ab17acbc68c5c835b05ac16b82dd05a220540d68b3503222ebc41f8c63101e109c41a94bb0ad6111446081d50346097c8c94835966a2ebc40a88350e2a035c62d855d113e5d4481488850ade21b423b8c58907f278cbfd8c5a815b15ac05693549053227c0598bc684bf205437484fd0ad652eca6b90052eee63bc733978527da1cbc40788370b8e537c02e89c1026e4d241af81ed1c6906b60b586df102a0b5c16e82d1032220a422194bb0ad613f403285e7107e06b412f9350835b4f7c0d68344907f3c3438248298dbe205438a80d72062227c5a6963d178d1ba6310967a835b1bc4b0180752b6905ae16882dd05ae06b40b58cc926f6332c5a88191107e2f2a0b5cb5118be06445e580b32aee1b44ca387990886036465a848b0bca02141cb81192a9621e40b541ad85ba0b4416b8191179620a466580591992203c62f8b510dd252ec0d688c189fa15ac297961506891ba66648c5f16a22f2c05980d70dd21c54818482985ba0b445e5882927c22d4416b883f1992651cabb86c7107a1c4c39794bb2eee166c506483f98be02ccb1f907510fe28ac374c83518be1ba465e48358dbe1b7462d46b796a62f340598c608c0f107407188c12d51180e86c913302a248d229ac535128a05840af8f388a6b3d24887815d211510f603e86170c5e127c2559246879322540598bf6871b20fc1c686e113f50e364628d5a866755dc6d542a99d1a0b4416682d5293e03b415482d1059a0b5421e842505620e34199816f07920f5c0b88023028e5f749f2878b28610cce35b8607079205b41eb9361106a180c19986d11292002c46d8d771b62604c29a8dab010636046b3838711b12526bbd89ec8c0705bcbbf86030d6f0f240b683d72fcd180e3018dd70d6e25240598b251c6202724a4c16d174638c45d446b7980e38c4606460382da303c5998bad1b5e30d21c6c43d055205bc30184250d6e4d84bbf838c8d6f10f416a82cd05a20aa414886b71292171c15895dc9293180c2ea85410c311ade0b783c907ae01c4bbf85d10b960cd435b88db1be2286a21ec2d5059a0b4415882a90c0e05bc1eb8425052210f419a949f06d60db403881470ba215342e589490ade025c35e8a1b943635ec6c38d931b1e1284a2d4a1b943605847298e9331063a7a50dcec91dda396c2528e1492b33ab477c81611b492526af98958887b0b5416682d1293e0ac416882d505520b3450d816f2efe110c04b843d1c5a36640aa8ea4887b025c0b7977f144205b406d83371292013c0239351087a646c5118541143e15fc3b98edc9447181c2a68617324d10f65d28c21165210f461e494982de5dfc4a44a21891630cc1be8dda943f1d547744a1b8c0e286c04b856f2c02155250dd49f12b127b66bb90551be125666bb8f671be124261ec800306511d0e2f795108be3196432f877e8acf12ac2b341e388521f744f6403985e6115c21183a10fba0db40f18038897b1ef4470448b86d212f40c9436996be12f45eb836919f6203c02c988b26f633e438d86870916183c99f873f1942038c0928c690be230940418a1b146e33b4055856b09fa4d548c986d10666189a092c0e3083a567409293f28be30da467d933f1942038c20e842707f60b5cc08844919ae) (q (ReplayFast.packedGroup 6 0x1d4c8f548a9826a04dc688466b8c4a19aa3dfc8130f7d229e34f957490eb47cc3a991f4879309641e489f88c5f096431795ef01662f9a432c865136121be33b94c090d7179c2ea4865939e013c96c462f8eee57ba21ec43d0c5e3e5c2498fa29093441c8f881532169210e00c84871a9a55f464047f38d561fca27fd13109fe434a41fd207242a12647c040fd83de03f241ed0bd02a6445241ac5e71cc661eca784829880e61323bbc0b5016e0292383c7070eed11761d1845c851b52dc14647ff88265b8c97547d9a2663efc0a790d88fa71ecc24e8fb08f6711a42d984b309363e722d9c4b7096a272a234c9a1283e12e4251926c88030e7423442ff88020bfa28ec33105e60eba23dc5b324390c9e1e196cc804b1474193847b00491eae2e384c52c111b663e386d88e874834912850d20391bce2f693588bf748a480f850d2421150e33188268a3b0c9c28e84ab09263e7228ecf8f093e49021b1c3632aad121e0928d5b090e57e468944878a8634bc2fd8d59090e04946ad828b0a3917ee06c84878a8634bc24381371aa604d468985fb1ab21bcc398c4471d1a0682379c5431a5e17ec6ac848b090e04dc6a981351a261ade1cb8ead034117ee2a18d2f09160644ad58bf2890f122c0928d5b0a8634bc0c8801917e6108430a97d702320fbc424888d111e356444088cb10f6651cabb81750f3202cc37387a91912344c14d839710ea616c6a08d53090e1f7473144bb872e616a092c5431a5e06445f9988b0f7201646ac812509165ff443f88d11c2e344c9c18d530c2604dc25d41258032049499f8cbc824b038c2a18d2f31161ee49bd871b024a4b9c68941258a8634bc0c88bf300b23564307937b0e360494644841d2706115c6a982d725d604dc2f18a051891150e00c85431aa617ec65e8411073a58146ad98f5141e223c1da83e707d623547128c891ab205fc68945fb8bf6356c2a18d5331ea2754b9092cf0916344c46f81232c76312219fc613067d17eea568bf3085a267c6ac83eb0a865a5c6a94543a95a2fcc2a18d5b0bf632f4216899f073a356447d88df11a2370ca5a8d130f7204d470b851b126e122a2fdc019295a2fcc2a18d5b01c6179c0b68189108a344a2a1c6150b06179c00c839d152257e4b168cbd1a26237cb1d8351189260d4644451d83222fca25fc3e92d2d11de1ce87c305a310544744019803211dc04e82d113aa2de225dc5e3143911de23b8b7905a300641688b970322281a23bc2d1172e0064209838f08ee2db4c3488df0b06179cb168b990fb61dc4097837888ef00641688b97071e04d41bcc7a10a350b461688379032502c621480b086f30de404e82d116f200642c185e708ee12ec5cc447788160b445bc801911ba202c5a8817b16d90de61688b7913aa0062168c01900b22e6430a82d1013a04dc1cb87c30bc606443d58b1885a311dc00c811902e6651c02c8b9906020e5c20d8b6d0bce06840b78e8d088e37e474d812d0b4217940208963170506862bf99470f52179c2c19577101a182433887dd13fa175a00cc01916da0684afc8b988033122c0d08b9900322de406c8b97051611da00cc1a1173218541bc8b1907d20064597839b156e215c3dc87c3025e1dc404e401980322d0c24581a117320de458c821b16da0bcc168886f172d00660d08b9906f22c6410d8b6d09160064597812316a2210c58384be803306845cc83791632108400c8973097f131c5c5437986f2122c2a181a117325e3404e839d11f60e0628e88de86f3122c0d08b992f1a12fa0d0c3790f32122c0d08b1903222de41ce83810a36150e3d98b968a370fac47d88570e8623821c0c12f026a04dc5b6893b013906861bc848b07022db4a568b7926f6622c0d0878b16a21ed426a43818702122a1bcc48b0a360de45bc451b89162b245cb848b07d652b458c9697097f23d404e447783222c621c0c42b0c762e5c1bc8b7907d60e7448d94ad013a2c643ed85830bce5b940b683810f3d0de60c88b1900b22e5c1fc933f16a210740d08b6d27060bcc1d0809d0c2604dca22811313bd0686c4587b926f6064458c8059172e109c1fc813506f22234447888111aa393c0d080ab165e0e9c22482d711522e2c227c56b134d0de6b26809d00b206445cb8b19026a0e2c00884430b06179c3da8b830b4e17940898d2085a352b45bc828b16da0b44449899728310b46b778b6c858f1a7c3508c3e835b1054214812303b20b1c1688c6501b651fcc0180ed035a1ee41bb890b2b010b1e13283790c2a104c042990f02462cdc477838f30d25ed4c01885711be1c6c06d82c686f357041bc88df0abe15645158b3e86f357042f2869f11be23944568907097d0b4613282d1082606b2168c4290c2a104c604812303b231941f2838f30d2284c42b88a711be0a94163c12f25965fd4c0542658862068eb02803682d7104cb4c965e814b52ac5da816b177a09945e0937b00b21c6c2218bb70d3e17940528b0b0abe0b1c0d18977109e5c920d1c059177e622c3dc84270ffe200c3cc87a106ee0e7c1c58bb1173a2ecc1fc82f30392192c0dd87d3138a068c30b98f8858f2efc5de8bb90e2a1b7430b929a814b110c5db85e529562ed41328bc1014a2eec9c18bb3071648cc22391f0814b52ac5da826517824decc458687084e16b409b85e322623be40a4835b2466) (ReplayFast.packedGroup 6 0x3532140c0bf00ca0acc0b694ad027d07262458c9b18423194a45810282ef1ef4a87803682c75e3463f4133832204fa098cd4b026204fc09984bf1a5504ce098813f1a96178c0998ce902320fbc1cb813730b6216c69083bb10f235444658e09328d04ce5c38131027e352c2f181370266311404b839f010623f443b8879259e2204b25964d2b6210341d980bf01b653fc17983a11a8a3d24ab7872e826704dc30981c919725aa44468881026603646a84133839232e420e83a72c7e5114642811305ae05da098c131032234aa098cd4b02621a2c6a841319a96104c1ce86d531ea044c96788df170e57a4642948b2c82353c04dc0811a8900ce1f58415086e237c965956b0c2a4b3cb2e885711c2260444092f12bfe4b8c72786490f3600cc55b81330262026c3e086c102c509de09b8135186109a61c98387199d088619e91c1237e46f424980be821b07a41b8836d00f204340a340f1827e2dcc59e8b7f04422d2a06ec62f2b8902063a782690aba104c1ce843b11ca213c13b88df25964b3c04c80f1158a354430a96ef2e3e5834beb95452ad61c743dd80bf196e036c09781310f721f0438d85093016037445386bd012e02047df40f18862104cb68813f073a10ec46f92cf25d600dc471887b11c224342ae954d0da203c42bf812f0862104c1ce843b11be4b3c975803702da185c50140f18316061c2fc85ef0a3202ac078974b0d3509a699f818884cf182c353848b082610c41ce868b194e00dc09f96670252179c4f8418995ae04fc209839d04ce32d404c855d087632dc46f88e508165534967884f10161b44975875d017e075c38d81890db620cc06d85f305021734349426788620976548816b0c2600da0cccc59291632da09fc19917d204fcbc68bee833304fc5f7851317d657e405f819916265c7c5e294ef174a1af4aa84199827e2fbc5f083812b8104fe09f8bed00b22f841ce841303322f441f2986913aa237c5f488d1270602fc1d582eb026a385c75787b9052652d45e24199827e03645f6413fa9562f840cc8be904ba02fcb908bef31164dec343813f00ca052471a8b1304ce412c31996770a92189a12ec19917d252ac5f0825d17de622c3dc826917a20aee30981370bc60e5c4b74269a9562f849bd871b03322fa422b81370bc62c4c13395b11122223c45f887b11fa2e9416b8029014a10749f9426781c64cfc5e2425d83325e345f441998bce0662125c07f2d91066640a818f17d6066405286df2976035c38a862f20610666a558be103322fbc0c78b1317d65c7c5e28065059a092c27e8e8d26b5092e589971f178a52ac5f08425059a09349a6897f00ca2f9c746982517a21fe4105d5f9017d0666a5d94ab17c2109c9bd871b2d922fac5898be7267e1c9c5e2416ba70604f60d480be8277184423b40c189fa2822004c60f0c26104c1f5880702d6026421c96b518d6593c46f88e10da64b3c0cc88810316393c09e813b013600cc00480c104161edc4ec824b09f60f044618789061222ca0e9c43103671a2c01b40bf836633fc5b3825d1a1a0164687826717b209a463680bf1a16641c68380d72c3621fc96785732cf2583465180db05aa1cf4734877d03a60b0a05fc26918da2d9c0d98cff04ba343402c8d0f057602fcbc98ca2817f52ec2ee95770dea01646878615328e203416896030de2036c154847522a2170cb06857d1a12229405f42d18e92018a15dc1b319fe2d9c1348c6d04ce2f6412e8d0d0e9e55dcca3865d1a0e1c4c306855d12ae1b1c28186cb1306328c06d842522a600a4a1c4269836633fc12e8d0d00b2343c30a826717b22d9ca4595bd1a16341c00f87cf1945099e0d9819119fd09760d98cff04ba06445ec425d87ee06cc67f8b6704ba341ca7f887f11124b3c4c588611a16099c651842505aa3a3498488251516334463686d1049a107a133c1b319fe2d9cb3c97671a1d097612e8ca316ce15ac710888d2d5215fc684425d93c64cfc68741b384ba06cc686806507d6099c5ec816d2d2e4e5c684425d8366343412e8d0f07d610c430a93a12d2e0b4442b87a31a1109765b381b31a1a341c1348d0b0c160fac39d8ca325d216dc15d964f17b2097446f879919a24b3c47a88a52c963422134c413013106ce21893a116ce06cc636948b1a1656f4683855d08124cec36884310876237c47088e5259e220442796c52a161d845ec8c2d0d2a63d4684816d08124cec40680d90bce221c3af857f075662ac29e85252dba04241bd41b396ce06cc5ec80b301b229cc66841b388624e8421d88e111722d9c13481b31a1d09a6aa686d12b1e0f9c20588dd1946553c05580b70306319c68342679c46251a0d9c1b30afe5e3468441b38ad6341c2ab8615150210542b98d0b16ce18c463697a107ce1b8405b88df11c2239496a92cf259622e4465890d10da213cbeb961904ce09a428b963101fe1d840988647077e00f40a781550fd60374c3781b28c6310542b98d0b1a0e0264686857316ce10546858d072da22f6420585570c2a185c99d86d1131a1c6c31883e501b23342318c615082a10e496a88df01b64b3c96597d72c3204bc45287b92c5a25ec31847d3b28a11ca0f3c2f30846079a3d9c3f912090ab630a82ac8b674cac37342bf8832235c12082be85570f9405982aa88d311a43d985b30fa63e6a3a9d2bb23fa))) (q (ReplayFast.packedGroup 6 0x5bdcc4340f181ce02040198d4f03120492073c431073a02040198b871696039c5ac83e502f6246c05f9383006d039e07380d91709039e21880e7027e02045a5841116fe0e74305868b0cca24dc01b40e781ce03c45c28081169610c49bf88e10f7a06ca078c08101ce2d2c208801916fe05cc218948b167a03c4b1586d107224cec2028b5881cf039c05f8081024604cc2db8105196904ce04080330b6e32e2091c0e7017e00cc6a281050249039e0738385081e02046538cb081cf00cc1f4840f070a10cc47088812d8a06a46a24081a67e00cc04080e71a9e026c5c340e78ae600cc2bf8130810300cc0408d5108621f340c940818862064c040803301ce3514b288b8681cf00cc0738d4f0ada04c2073c06502da00cc0988413010261b4674935b080604a42f38524810300cc040933f1909020609181330e7610b40738177027e02046a6818504ce04920c2c43102da0194b2081130daa26aa040c42d01ce01940c282ed0102350a0c2c413125e0ba421883eb0872237c96788d1296a63d43dc8037073a370cb7c80be82ef04cc091843102ee12fc01b4177885a039c0328177128e238444087bd2d8a1d1c21680e7049a350c3a594b52c061f440de84e482ef52d46e187b9017e1d9c46f88e111a21ef470b8ce68267048c2188193006604c4032816d080e179c2c1860909fa1414292809b03020a1c6a7412380664cfc5c34033824610c420a8033260210e4065c34711bd00ce0c280330246032c6738615026604fc97a8adb196e086c14041338196048c0c28ce700ca05b40998cb70566082a099c61505ce00ca065c177027e032cb218177027e032c1f58185006604cc672876b0c2a2b6c64d40cb87d6061401981a314d2338430a8adb0195068e0bb813f12560dca0bbc41508620c6c46f88e1259605da05dc3a3017506161f2813a8067048c5c283eb006604ee20a986911be4b2c1c784310c2a2754b0c832310ad00ce5ac8123170a26e409d85ad06e60e74019813e8277048c5c283eb086204ea091c133030a0f9c091801929162cf2091c431034606141f4813f02da0f941f3880d02661854afc82e7017e06b4a458c6518b2211c09181e3181204bcb1d92d12fad06b6640848b056632d20c2c133086206140d681c91a8106b62188513027704ec01b414b8ad602b4a69814b2c0504ce09984152c76237c96792cb0c2a2144132413382662ca40d68081187906b6099874f086228ac46f894706a25e0409f8c091b7a310a099d4ab026610540e995bd06125c7c15a8c5914560ab446f80bf30d206b2184d5bd167a0ad620a830883a7074c15a8b8483a710540e982ad2e3e02fc65b8a2b306a237cbd08c8283a705b42b481d2826757e405f81330d9e062e5a58081196104cec1a8615082a10a409181d9063e04cc46f92cf2596605c0c5961907aa5bc218fc74f08620ddc1c8831f18c90dce201816d00ca10c401b81290bce160c2284369a1b643743f590d8826756ccc1483e718c9046ebc68ce28037046c0e4801b0a0e18540b185830bce58b443f837a8237072400d8507023604cc5c2411b8392006c283811b05a20da4099c163111604ca1b4cc8301f632da168c6152d5e224c4cb90510a26017208dc61502365abc449899720a20b442f3805c8237072400d811b19063204bfd8132823707241b98cb51a9a109412682cd0c16046c746806504160acc1b443738392006c283820b02c6160c2f3962d10fe25741b9838106ce04ca1b9c3fb0a0e21c41d098b906e632dc0949751027d0e062ae8ce719361b74a77950b18410b4630a801b0392141c10581630b0658b443f837b12fe5e34b57971f111a353442182d10c16244c24583fb027e0e84c5c969e86f7141c06c8191027e1834a378c6516b2007ca458c9b0f9e122a0b1d78d00ba02740b1948b003e351cb8f8cb28393082c00d834712fe237c0e4837b30522dcc63a971f1a4e522cc2b8d2886f70d1c46f887f06f62cf45ac8b732c762ca422e8113025205e409f437b8c2a038ca3f87b90f8600dc2f386c305ce336463a81930282599a0e4c01b068e237c0e48cab16962b5c62c85752c7604fc64d96f31821072600d834711be21fc032837b0702072466c8c752bfa0aca0e4c0650a0e0204b1d96c5039204fc091816d056630221c0c335167a2d641408b7286f70d1c46f837b30522dca1bdc01b068e237cc148c75068e21fc1b3813f02da019446f9829049a60d461b8407072a254c04b8934868f185421092cf25965f5c4169051064704bc3dc8771006d006e00d813f2c36221445d80bd06462234beb812f132218542109051105a55ac3dc87c50e361dc405f805d006e027422995772d5e338c3688cb3129a1d0461f401b86462234beb812f11c2264430a842100360d1c0c883511a51006e00d837b10590c8e19192cf11be2204b0d813f130220941c08893132e18542109051105a075c3dc895a870310840c897a11a510d1ebeb812f0696075c2f3833d868e53c2191c8812c3604fc4c088250702266442998cf0a0e0c8c0c88d2886470194beb812f2f1a5bbc05f833d081605b40eb85830bce1f7430483230b450e06beb812f08425864a87837b8f720cf63b881d68613131cbd0418781c61074b54818700ba04d49c180be84b752ec99f856b00ca1ce4bcb952704b60d12168cd470f7a) (q (ReplayFast.packedGroup 6 0x5d44a5d8ce08023020400880d908ae2e140608d4307420bcc1fc80490f661d141954049802203640408b8508ae0bcc211807f006604fc02480dd022625e464182d7023a025c30e8c428093000c024827901a205c405087f881bb00441fc83a105e65e6404080d908ae2e14019813f0672354406e80b319060b3416d8cb72e3e353206ec081002203646a884212aaa000c0d2845707420bcc2118033027e037464183f31bae1fe4120826312e222da06ecdd7023903061d083f900fe00cc09f961b2ea602d4641811304da0b5c3d989090ff2310c13c839f1b710206008845707420bcc1fc807f006604fc97881130f665e64145807f08460ce4019813f02622e1c2f3875f2c7e32144ac811c802300cc09f807f0022044c97880bf01b202040608b85111e5d4c43d8d430c8638746a44081806604fc03f801102264bc406c80810bce2e14ba994bb1a850206019813f00fe004408992f101b202fc6a896ef1126265c20c80dd1a91004605f84190022020406c805d2c9a224c4cb80ddaa1e04c2040c0110bce160c2d292d90afe0204c0a868d29e250342b587d2810315fc2f385830b4a1dc4361940d028a1f4c0b7851f1369004604092d90f6a0042040d88b07f250c43d682f70f220cc42d4808126b1026621793548103622c1fc87ad05ee1e4419684471d1a278203fc07f00b2020443f92cb259e026467497d72c320d2c09787b90ee2338a04cc0d900ff21fc967807f0132030699f8cb7030e2e1204cc889131600cc09f92e300fe622c3dc887f123e4b3c04c80dd0c32177402e81370c266264ad885bf01b611d4bb3933f0e5e030206ec889131600cc09f92e3013201fc444898b10fe4b3c019813f2ece4cfc2b5805d3132030665a8861196102663cc807f26f6220c43d857f2706160c4e792d9017e45c4089838b026a059c3fb8f050a761e7a03fc889131600cc09f809900fe04c4060857f1a9e21842b58d4480ff0264040887f259e2204019813f0696222c03f8ce2813302646a840c18a2604c204cc081110201fc67340818132220c466887b006604fc060809b328e1e6404086e7017d020604c888310f6030404d805902620204ca387990842108c4048033027e0fbc466887f259e04641cb834b062e0c646a383bf034a25c493083a5145630fc0d38162818322244c58033261204fa04dc033027e35242f1813710b5026644188cd0132190c05f8301006604fc37387990bce15fc2c1886515ce1894310877129e261f43f04099a7060204444898b110a21b443f8033027e179ca5d98931a9e2e1c6a29309016a354420b81a11d1a604c0148c44810300cc09f97ff006604fc04083970232063cc83948b328e00cc2cf80dd01ae3f7c2238fdc810321fc96780812ece3542040c34b0a26352203fd5f9013500ce0c88033010215ac03284f718ea05b4a54857d16e60264695807f0182178c0788cab01c6181cb6b937881e313f42b5874b296a1bc42a880ed2ba90306040806501810266040806509fa5e345044081832200cc0408d2701e2026469540f18066092a073c2eb026a0a4a04dc453017d020601981911a46026c04081c91a5502060198080813700cc0c88b731a4634a404d8cab2e3e038c695807f0d6620e204dc0330322026499f8d2a8133064401981c91a45020603f899e806700cc04081231972104409885ad01ce019404d8d5126fe02644708d451c4213f4078409b8066048c5c380e7013602040328033024632e420881310b5a15ac27e812529a602ac504813f0f4a5f5467441258066048c040813101ce1d3c218870d05c63a342b44123a956039c1ce843b11be4b3c0b6812502461044407843131ea00dc0b58b8501324e5c5bf412581ce02043a78431024a177409e8259081205fcade933b104602fc3cc94ab0c2e4b041c188e3109a04ccc85986b04f61a6c3c08e3d2426250c162413d8862064c07380810e9e10c41718133933e04942ee81331062480c21580bf2a9a563c32e843127421f1c8e68037087e0eaa099d58f0f32267c215843110661ee49d0867a824b039c040874f086218642ab94ab133e563caa6842b0f32197436893a108762394471884f109a1d7438d88330f72200409282e3239a0eac71e8dc50a56618c00e97db28da5cea092c6f70c8a178c01b412381ce02040c5880f0862048c65b89ad0326563c27e94372975048e07380810316203cae084fd11be23849678e2131ea03c6504813e81cf020421880e7024603c465a88672bee32dc1f596970bce00da078c12507d610c4091816d01e2203c073839d123626aa092c12301e204945c18d4d133e10ac09e41258862048c07880e710ce2e141ce825c824703c407380810246096c65a412381e2048c12d80e68247048c09f80e70f923532091c13f086205dc01b8123024a2e0c099888d2d51048e07880e70102048a0bbc0e701e202040bb8123824632d20bbc0f1270602fc1c2808125d204fc1f4843311c204945c1813381ce56f464082ab01b2122a092c0f101ce048e2bc85c081e3039c04080331972353c5c3841101e204fc091948b190a273405987a519d1048e0198081197204c46a884bd26fd03c607380331a9e0ee409840e781ce10c41ce80810066104c0788513026200dc34598f5259e237caf4819931ea224445f841301c606a450780bf076e) (ReplayFast.packedGroup 6 0x2244436888d110204dc0c8812d0af20b6c16a82dd084602142238083297607e40e183d72c3e0daa041c0ab31de03e40f38083086507e604281d5320e0174ad8888f10f622344408137032204b42bc82db05ba111ca5d81c306ce02b4a9391930eca1dbc22184e3068a1bc402884331b2a39340fc41c38bba41147e4903f01ee059479581130a6e025c00087b309d210cc0ff9048810b0754c83805d2b6222344408191025a15e416d82d505ba23b40e28445088e25ac8b98d6b010a10e4a5d40858c0a095c3fc8363038610cc041808488730b740ea8579088e0644096990705b60c0429985310ede167479a87b308672e84602963f184d071647698ef0389107e9ab8f5688371d94b0a881e860336c48bd412d888e0c040ea857905aa106c083800d2ce606440c793552a4e04b43b286f100ea56d42cd81eb0689106e20b81d50af20b6c0c8818f28ee1cbc3b289d1098a052a20bc1d50af215fa208c5e311f90fce0c880a483ab15cc16d81d503221ddc06b902b08860cc21b3c2d505ba5caa1a5c5eb0aa90b4616e809683ab0b4416a81d505aa22c416d82d518b602cc16e8c1306ce21fc44292cf10da0d2cad3887319750d9e16d82d518b602cc1b38e4f197d0b462b981912ece0b6c16e8445088e0fcc1688bf687e70644bb382db05ba10440e98c4d191a020c1f980e301f228dc43485ef1095104622384450ae6064416d82dd05a30b44abb818f0dde1dbcca3880d01ae0364221878f0b36554c04b8051031636940128f57286e151c60580e31e390d9ec8382d506ce586c4bc80d92bc50d9ec8382db05aa316c1b380d918ad103660c8b9f2c7e300a083c2db05aa041a200c6e107e9067e0cf87d50e0d0fd60bf83f487ef1a24c7843f585261d821f7ca010ac90f56060859b00490f261fb83f501490f061f3891a86230c444f443bf8f161e9a163c2c70556313a1dcc29300310ede47888388733102414d9636872b182c4dd4393a3aa477417391ee8723474c18991ce871f48bc90782e7243502262488088870f12442b14383892211821c0c49127890dee2488478802313040084379895e00421b9c6a300210d462588010866712b400843318ab60042196c5e500210cae2af8010864712ac00843218952004218fc4b500210c6e2ef801086331294008431789460042189c4a100210c2624f801085ef127400842ed89360042175c49900210ba624b801085cf125400842c58926004215fc4b900210ad625b8010855b12cc00842ab8d4a0042149c69f0021074e44a81d283cf0e840f3428187220de213dc6d10665001624e800484e700c42b3426d953a3a3202fc05f10dd07d63b18a18800b07d400242679026189a132c399071e0e0c60e42638cb2262200bc0170e65097e01b805900b90976253801081cb046420c813504ba17bc072425d872e16cc48787ed0641096e01b957700b9092e2f380c0848309341fd842507c102167998f2d03e23cba028c0850021000e02880032996255426284c30c31082e3bc820b0031086e888922d02ae3e12105d1e3041621d20cfc5e10e0d05d60ba819e8417478c3aa875723f103d68e080f51ee105d60ba853483f7056cb7f41d3879232320e4c683037b170c24741b3873a23da0d6c39d16e9069e03395ca834b563caa681911ce2185c406943701b217b42cd87a90d92004433886830cfe154c06887f30e26589ca68843c81a300443f483b1012e03420d1c0450261067e29a8e6f02a6055c79d41998f5259820c5c6910d0a00920c4c0d10021061e37184f5002106162c8915082ff156400841778b0e249c9ea417582a205640aa8f4082e34b84010416f84561af20b5c50f2d75058e0fd8010826712340998552827f052408b413d8b0e16a2099c67f004904c69fb854308e5049600193590a3e4d6a091c06f0a72097a08ec4130dd9046e37e819f1026619206ec39f0801034641f95991efa127c9024087810e0042060c4f308d2004205fc743202e142c80c402589de009400840a189ae0042040c5bf0bee16f2024c613142100ce2c79644802300440198192803715cc2a940118092006c02c801116b22e1c1cb841b2f1a02fc03fc09d03423a342238eac80370124ca380592aee004401987a9003656f414d80a10bce122473194f10fba503438c87d30f0d006e019813f00fe0124abb86d10036030402c801101023194c83836718f903061f980b32b3a553c2f7884b116d0206640971f1909006e0248059002200cc09f808101820464674801b19c1030603f8033027e5d4c4bc8cb1003e31f2050c033027e04c4210801b19c234fc04dc119097502060248059002201fc019813f2b7a020409884210136046408d409b806604fc4bc8c65097631fa040d5bd2aee203403f8033027e179c2c1857f0a4e14842d2935b0226604c746897900523022024c01100fe00cc09f804907de5ff4a378119072e17d430681751a8602ac040897919060fec0508cb7084a0b3412685291d1a0a140d2827305d20c4c46488cf057e21f405f809b0e164d4c41a40a180fe00cc09f80492ffa51bc3068d43072e046420e985b0c863522040c07f006604fc02497fd170901260088b59002200cc09f807f19ce393cba88ce1015601242f38ce3026e15ac8c993510b1e5e34674833913c2052471a4049802200cc09f807f19ce))))) (q (q (q (ReplayFast.packedGroup 6 0x4aa223dcf3708f63dba175c67700be422482540478d6200840ca8659242647341188f8706f2120a010c09b0caa4a6c32a8659284a196c04d9185032a1ac431f81ef09363a6474b920705d6470401e82310432125c7c091a5281e44340a790b7008e225c45080212452171c335967708c2621a023ce971d3206c49c9901904b2011cbed87e701aa4b5c28295908937026c8f68231013619643588faf06020a54a0787208933173cc7842618a22098407e4497a40e48841bc8f8085d74704903921504620baa14ac29524a10bae1758f80892b475c8ef82e723e1124e30b8f76892311dc21f44699ede46b41bc8617236510fe30b8468848710fc12144838c2e48ca23dcf871f863f147cb8f6100be00f42414465807a119223ccf8324120bac90b447788ee0c5c1bc924688ef3e8c1738f96887f10fc7c982e71f3d11a63d886e5088b0bac93d443f862e0de49214243a4ae49e41758fb4843b46f48df82e72385081e30b92a2835314fc953406780ce57d20cac22f0466026c32c86b1088a47440d48e7923c23dd473d843f281e43fc0a790ad08c21114117809b0cb208cc35881a923c239e48e8843f03de196c8ac865723d218fc32a821d233a39ec121906723ca081c0ca91e688c31514a59445184c23c7a222c617045e1ac419691f0887f3dd417591d881371ac4357809b087e10f6243833100311076210899281fb03f463b409b888a2054358817f0656155c32c86550cae188c3108625087e10f40c88b15139e0174228933f31162d343f2841d074a026c5ad83f90375114632a86af0c4618843128b8f0fbe1f0c95d827b07f60b5c0dc874d0ea510f60bf832b0aae114421e44538b52182402381290145114634589cf006d10fe2ab843e888b1ac40bf832b0aae195432b843f10422e3221fc6590caa509221ed42516e910e62a58024886714741d8441f881a3e1c9158309056a487ca2b923488373d0c17b8f3c882f106c20b832306423e1220dd2071f020d4491144179efa0ad4905440d9f0e484c191922a87db4494191911a86e7021c1b98fa6873f0e7c043816887830e741e043d787ae0b141848f9687af3e8c1919246876f19ac9934393a9263a542ea43919f824a0c1759262870f0e1c92a82bf24b50e1e1a88379253d081e8c297b3007a3e2a0b5c6d9040d02fe3a1816b017d0df61db883686cf13142ce87d3091d0d8e945926f3202449a188d2a1056a4a32180c30124b24a341918fb686030c04928831f1f2d0c0612e83791f5d0b761d083f905e6633400286bd263e086426542db8c7252c426541bb85e606ec18842d585d63e1a168c31b00a205a214bd1d723be0bac7bd41c983d2072418b831925410a567d782eb24e909de2b591650dd61c7c19c41c99f4649d493f8617057e49ea076c56b01f65f2c39e82d5031e0a5407682a9015a1df434e86fd0c6a0722139c39307220ba419991da84d3032c47d425780ca0aca0bec17d02e9090e2e1877283ff09a4615837d183d07e67df83331f2d07a67db8fbf06263e8a0f3cf95058a3e820ead24f24e60bac7d641c38636096a0d4c1a9063e09747b941a99eea0de48e84195832a19dc02f86c1114622ac3ce8918834f1b0402f8677052e528a0a3c67d034d048e02284730c42048a096c6810f1654c4c4387e4820f4ecc1c340fd967e570446f92cf01fa3234c7a8c87267e4e0c62d81a918dd03f6ae08431019503e67dd9291061249f2042c0871f61020e35c8083242e16d491840838b6211ea002c4430ae6064416d82d505ba001416884470106106c2b984fd060257dcacf86f129ae01d4b3981e926a215fc27195b50f56051c7ab8371068a09dc3c18e1e810715cc3b78769015a51da002c00503220b6c16e80830ede021404b8087073e111c7c340a7810e025c05380f91f16143c7c840f98a1a14447d440a7810e025c0538f230a163c82053c097010e3c9a042d57701ae2c7c5848b2b166202f487b408385b600140c880d705ba020c58f8b09165602f4042957721ee2cc2042c2dd000a2cac0c88b0905b62c7c16a8b2104861b4445e40838ae60b6c16a82dd01061dd404b80f92bbe573c22380a703d2021407e95650cc200341f640f985ba020c2b98775012e0b6c16a83ff014e111c0f480fd01b2554a053c0a7004a002c9fb408583d2123c4f280fc81070aac16e82db000a06442b98085012e2cfc3b280d70e9e020c958902f1f7e09cc130925f1b624652042c2dd012e0b6c0c8876501ae15cc1558085010e3e9c2878f24810b021c7dc408385564a52002c0f9010a001406d819103aa0b6c16a82dd031e39d422384d3010503e6042800501c60754c8382d505ba5d9c1a580f91835021600280e303220754c8382db05aa0b74042840d2ece21fc3348c1a81f35e3402e4085888e0b7404b800501b606440ea82db05aa020e2bc84fd010651dc18098ef0ed2107a002c4170009020e2bc94770eca4d52002c1d5320e017409b95b1112221b40418149088e0014055810701f240fc0b080510bda411a002c2d503aa641c02e81370106052422395b1111a22042bc82db05ba52ec04290451f9203dc7958537012e0004b3884d309be13a481d9043208200148244085832204b40ea8579320e0b6c16a82dd001a02b4ab995270ede559422184e301fa10ca041c1d5320e0174ad8888f10f6) (q (ReplayFast.packedGroup 6 0x1ed41df4073847e03d44c780730506539c9ed40238532076c0114107820e0e020d6d78f2c19067e204882326760a6c3c5830682ff05fc21e419da5524a1418992b2823f032c08286e506a24a82082c2bf06f2497a065c1f91f6d02c635e8021263d01fe1eb8294801300245ba80b1171e109c03f8613013a5d9c2bf85e70886155cc3e82970ebe072203fc07f16b600245ba8191162a02c45c78059171a0fe40658b6905e64e0c1d0809d29ca2234c4c933f1699032e03f8b5b00122dd40588b8f03222c5402c8b8d066a5d9c09a9381003222343de809d029209ec05dc5e3226102c60588b8d017657e45b440bb80fe2d6c0048b7503220a2c58a40b180fe090a004c431035a00240588b1507d210c40654009971e06740048105003100265c7819d00fe2d6c215863b171a0cd40588b15134a2cfc05d8b2b0736047c004809c833b02c458a807f16b62da41c2866f013a047c06c8b8c823f02c458a83e9097a56ca058c07f16b605b41ce819f171e57e45b48261171a203405888df2b660f9c59f948b0566006449c8b4c816301fc5ad839d033e2e3c1308b8d101a57e45b482f32f1a027430a840302da4b3c96597d72c1a5514ab5812f01b61ee438d85e104ca094c47589ef04aa078c058811f033a5b643144265833e2e3c965956b0e361854aa287b9259e583406d97d7025e01fc5ad839d04c22e34bc6809d169a24e44bd8847003109862188268833f01fc5ad840302da09845b4880b171a1a2c04e85e7108901fe03f8b7504ca2c540cf8b8f04c22da4215899f171a1a2c140893f0139099670d807f83222c5408c80e52b560e5c5b48b8d00b22e3c21084bb00fd09861308b8d07d6099419f825e84cb09845c68431066a15c409a851b05021e6447a8b5a84c3267c2168b4d02f6090e06c8b5a83771f0c5994043a43e010c7d1816102b649ec86486170b3a0f5c93a4043a43e06ec121927b04c243240a8912300d64e44a408043008a40948c192470ca6384c44e88f30c2e49d4286846484c3487c121927b012e1674923826124fe08c48ef426184c20c8473b4261a43e116c93d84770487057c0ac90c9326a448a0ddc1ef010e025c7d1413b80722cec024809d02762d14c4f839d03762d1c065c415019610da0ddc57f0bce4e0c59c965311c226042b980192ac652ec59f413b807204ec0c9419f819660a209dc80d00722cec024809d02da102caa6958f0cba179c2c180d90f5217a43048b3711de19c46d9813b168d00e6024809d04862d1402c8b472bf22ce413080390d6e2cda01cc3ff03761124002801900b22d1cafc8b392aee1b441798039033e4bdc59f895d06960fd2130c049013a090c5a28059168e57e43988b388487012404e85830bce20541218b4726f6622c2bf87d10ae61934a5d834b2b5a36ac19692a48487064444580a48377108c59c84272bf22d1a024c2431676012459b82650bc6098400c988b26f61a1c21383f90b5a04dc13d8ef922620df40a486cd08ae0e840dd82a505c109eec4584270c2e17b4149827b22660a5e41580210d7909ee1fc814911da51f4a58836108ae0b749c88dfd00490996bc68b4684c3090c59d8049166e001422b976713ea2d1a121c2430d162d12121c9d5166e10144ca8b39101658145a34049872e178c1218261168a01640248b4684c30e5c2f1824304c22d1c0c8988b13ce0292130c3970bc6557c1f942438f321e84ca38b44843b106483c40bd963e02f45844219971a2c6c05e8b44840f04d4196988e83ff48d490982e9243d074690f82d524250706a4081c0832b196c219409b8bda16742c7859b3185019e97282da80c309940ff403d8a3e4fba017c231043e0b02014c32b0662121a010c6550052018401081950c2e48dc3fd92a48053018401e80210d5e195c32d8195005e15ac32a990d01361ac403382d7005209ec1c6861500a22162033d90d31c2512c30b82f5065a0a8c91940618042195c3588617065a4aa201ec657004200bc32a86b130fa00f4030918725020b9c1034061807a00bc01086af0cae196c0ca987d0ad6195432c86b10c2e6434121838f04626384a25839705e900f6017802130fa1abc32b865b032a196432a86b1007a498c94182e7008f185c952403db0fa64342b5803d0ff6185c21f918f04620c34c70944b05e900f690f921305ce185c23c8231043900be02386b10042196c32c86550cae07bc01792632572465c01e913f112e228403090850a820e4411891fa80c347ec0f7823104320e448dd853f00be4ada017c0470042196c32c86570d6218840f7802f03a20bac130915908d2477c14b889700c2087c450939923461db4033920284c30bac01080470ad6188435886570cb2196c01781d10cb619648ac906d052e3ffc3c2826120290bae32c802f23ad07462a0853f03a2087c8eb8f7b06f247c499a8155220d07460f7847f23ae468c23d91ff0cee017c17581d129620cec843447b91462264234d15932324802017c0470042065432d86590cae1ac40f78231043211a47cb9267235a45dc017913f112e22849cc937324d2019c92385410a7e52c4175926480cf1884312943f287a019a234c6590922195c32d86590a8214fc23d803106f211a430b92a688d3150432b865b0cb2126c24b84688937185c83f449780be125c30b918e892f228c44c913f0c2e) (ReplayFast.packedGroup 6 0x5da40ee981527ad014e203824d0306032408a982d0ba20ae415b801a805b00ac009800703b60764016805300e60774203820080e7101c0c180c90b16204444394030a49014e9a29420805b179c015c0130e76001c16581d90322101c0158053040a084c1078211005a185ca71402d829200dc2358103005a0bc40394053800e004c01581d90292076c0c884070192014c04783ab0045023e0ec814903ba0844bb0826b0b1a0bf4a38811080a7014c0ee826b2ec2084c0dc81f680a7163417e87970b3e0442015c73b28c1008ea3881748027001c0ed82cb03b20a640c88407049a05b423583ab004600ac2ff860107c20adc054858b002500ae0c882cb267e001c0ec81dd03b60a6401587e30bce001c99f81d903220a6416581db03ba00acbb487e3302a014c2ea93d70289014e99f800703b21f8c0c883ab0532174430c820901e900ae1d5846b00a605249a285e70ba6023c01582090eb1023e00184c9289e08fa015c4810055014e0b680130bae176c2f5809100ca07f4304823f09fa457c379841680474cfc00381d903220eac23581dd03b6101c12683cd07b20d74029872501d6008a029c2cb080e060c06482fd0fc21dc4009402b812207f420b4013805600da003c0c7000e06441d5846b011e014c009824d0eb203d47c39233290e50340a4921f0afe0c5c6f994710af60952063c10b000e06441d58053018e00840478013024a133407a84d90292160c2e993e9139d049604786188217001c0c883ab00a611ac047810b1f0e48cc18f922a82170644029808f000e11ac1d5810b059608d40b680f50292521c09281d08217001c047805303220eac3ac40f5ae220c540b09928819f042c2c0409988aa02647e78f54813305740ab9094811f185c02980070322101c126808f08d60eac067964101320eac2f5813e819f17b40038191075611ac0478053080e09340b680f5019e596403289c30a46103207ac24d01332074206408f8322001c16580610752014c2f6841e80a7014c04785ed012d023e02985ed05960a640298013000e064420394d101224e44161806f0132590404783ab01e9042688c911f05d2449207ac6170c06010c17b83dc8133001c0c8859d08d60eac143874903fa07fa029c007032211ac029408f861607d4bb040538026001c047829900a60264b98806b02120c3c048409980a6023c14c85830a29014e126800700a6023c14c816d0132082411b83d301ea187c16140f585320824126823707a603ac0b6854b0a8a05dc3044099800e0644126805301ea0eac04c40f5885a602204cc191000e00b2047c555012d014e0c88407049a05b416583a9012e5fbcb7e97a70ade01a4037854f2f82154c3028037055e0f84c3c8082805b11ac0bf40138026001c01685e700a60a7403585550121014e19e802d853a06441d5846b080e237401b802b0596025c047806f0bda05fa015c149026e43ea009c00703220eac123816d002600ac02985ed005a022630b80d080a70694063402b8026001c0c883ab08d6091c20388dd29160a440bf85ad013204c40f78299059608d4a788e630d0202c43f0981503324f5c4138e3b028a5dfc9e4805301ea46fc1bd88ff115621748bf8f65201200ac044417f806e05243f180828263522c04c971d1cc5026605080c10ade00b2009c01301321552081c9c9026e444a063c2cb047902662f68013800e06441d5846b048e522c406816d005a004c1fe84170932185c10d83b900a23e0c1998f7c802700b41d5846b080e1a0c009811f082d00b620396270261004e411859b0c2e105a003c013000e0834496400780260834214816d049a2a3c2038007005a060c06480711cd609fc99d402d80260644106816d049a10a420385612c4e1cb40e3948b049a51c40164007ac4e004ca458191080e08340b6824d0852158439681c7000e00b60f28398800f031c009948b03220ec41b8844b049a10a4203802d2ef6001c164402d880e060c0be861710461ff434683d48027101c009818302da064441480c32c82040c1d887e9267e09342148561217a3ac48d583e105f205fc04c917312d23fe47c3921f1cd641cc0fd802d04f2185c8b581f30cfa0dbc915409988520dc408b87df2ef602620bfd0bd08fa445408b8153012e17ac27f4029805205fc00440a189e2028211bce190581031e0c89470802705b41268429080e1584009810330661afc26d4013824e004a04cc6870591004e0c883b1046e05b420380cf0026072c15880c7006e048404c83711cca25a409587e90636120c20f4099819e05b41268429080e15843438098818f10a40b680c72e6e0daa0e5c24d2a1a4c32009c3b10852093416481cb0212004c7fc850126b6596c03241cb8852072c1b541c98182155c0e4423783220ec40b6824d0852101c2b09471046e094c1b8836b05f21c0c0c884070d0e0994b1b8ff731120982132c6872652537432f8261939e4cfc3ef423793fe08dc37f8e7e84a739940c887e9076210a412986bd00ca098430b859d082d09860848e65032251c4126816d04aa25a47fc80c101420b2429d93ee84a70424732819128e210a412685ed04aa3fe412982c884ab101c0b68583060a0a32129c9690ade13b20fec6bd00421ad20f8d15910c607c40fe8f62823713f408d4243a5ae002ca4a41f99f824a6c184928283c7))) (q (ReplayFast.packedGroup 6 0x58844f9832f03d6122a0d7c0291379066623888ed005236a20c1c5ed012e00ec30b8161030200342f38051030611c447680291ef203f47a741838bda025c01d816100a206440c18da500ca028e2c786090aee028a0c1c5ed012e185cc178160801b17b4002877f0be21df49dc8e8d1e62003440f8472801b1cf4006418182c200ec30b859b328e17b404b86bd28ae1964a2a80050c5619fc3bd93b91e620604238800d05421c5a0c0c6f12929058601d86170bce166cca3805d0bda025c0b0813703021af4a2a80050cfe1dec7468f5511da060ca4a41818b3600ec2f3994700ba058409b86170bda025c0c081991ea60ee4002877c8333058430b85ed012e179c47681991b26362c74082f71b0d06062cd803b0bce651c02e8161026e185c2c785ed012e060447683f70332361c6c982f71b1506660b08617007617b404b819907723efa0ccc0050efe033c0c1cd7f13e506066ba8d731e9e3d4c30482f70a8a3d320b0c03b0c2e179c2cd994700ba16740c885ed0bba021c5848b310c1e184c09b89151646192c0a48b2527021f1cafc888f16664cccc45808102c2041e1848319224902f620e8b328077185c01d859d0b36064cb208db1017a0ec42018432817b00ec2ce81932c8236c42cd85ed065e1fa404b841e8137026c083818306123efa04dd29524ea025618c8fae807700ec2f380370b3a166c2f6809726b2026c1d883af0866036417f840301ae060405e8f29012a302a05ec0370302035c04b8009017a025604a8fbf1f5e4b940c1c2f7020d02f605e8f288303021c0288b31001201241ef8b08813717b404b809a82ff3e047bf82f71f0900ee2f3859d0b3617b404b86590d764c9c342803b26b252540bf809b813605da0bfc3af086623b41e2417da4a2491c17b925e81fb04dc16340bf817e03f20bbc7e9083d05d61749274807711bc2f686bb28ae00ea0b0d677264d011e023805f03f104fe0259495006651aa02fc0471f82185c9418317254900f601e8262808f3f0402f813f06f2011a0a2c1fd000a1da411789a308c6504c2298db6827f3f0402f8323253504c62b5942480bf3c34098813f00be52ec0a0c56b0e09017e098805f027f3bf475e86590c69017e098814524c60584786814126b2150429f92e504860af409f805e82c33c3429c935a828b498c0a281311e1a05849ad8f0d04864a3c304831f0b1e4a7a0b0d359028a04c42a385450afe4b94121928f057a0c7c94f859b0b3a017e8c89081255a46d495790d500be0576970932e828b04c47868f911f72365c32c814508e6002c96b935b0bce14e430c41459b2e3c3427e94a90b1e4d6c0e18fb2826304c47e041418a72165209fc53927dd04c615a8131010e05042f392e5027e4d642ce859b0b1e185c866814f056a0afc23a8f0d1dc246bc8c2929906c64544997868920f6225c94b88a108bd04fe786813e82830afc952413f8c2e3b841a24131856a1a541c386172499049e0378045011d0496264806f290242b46fb8df5216242a47ee918904ba14349a890af001203cc2e19036806b11d401a90ad1bee37d485882ed024a42bc1a294c2806b11d404b81ef0462085c111822d2142432c85390bb05da049c33e90d10b3601149c890d729a2424c328830d2112228c44c913f035e00d412c8fe10e5e618a093c12705ee0c8485f4127a18e0b148604125a1520b14855412188363cfa08ac115065a4aaa08ac617256a4a1c17b929c822307540f3832306124912085c31905ee3cfa083d27f056a3e8a082c105020e3e8c1768fae820f0c7c18b9274820b4a347db830924f5024e20a80928207046ca1240f58cfe07f2065c0cb020a4a841a8925881d711dc92c84451f6d034688e82c52255033e2f88472819310544c940c780fa19cc15a87d881531fa41d88416811f3a1c1b3408985ee446a041cfe91fda0b147f5407b9e9e3d2c1908f5280ef01d40de402d86fe1c5a011c02d004501cea68872e807719fc378402d80760ab4016403b80760bb412e9240807700ec9254061866649fa029c2e905ce4a8201fc31324bd00ee173926c805b008c1898333247900ae0fe80b11075008e0119249247e0bdc9294023804649ac174928880470b141909276803719d408340138026006c7d683211f79006e1a883232525004e92e8f95056a493a003d4d1007e13249a8400382da09342038191000e000c00980232f4e00ac0c1964110520324016842905f20f84300834d003500b6a2c83a9029218840be8617031617b4239402b804603ac0c0402380460644001800703c201841d4807700f6004c203816d005616742f68088805700dc0bf80cf0105008e003806d00ee064400181e10752045a009c003000e0644203801303065904414803b005600b40f080770752008c2f586170fa60342016c02b019205042c5945907261a1430b824a8057524c03d81408027001c009807b00ee160c43540138242000c0038191080e05b4bd380c9005a0a9c009802b06ba1dc2016c003080e049c0e5402b876209341f0801b8fd23ac2009c24d26961a3ca26945906be01942f580f48007001c203824d02da0764009873b005a5da4408879307c20ae415b800326de006a001c00703b60764009802b005a1cecbb48053268a16240ee981505960a642ea8073049e000c4e74073800e0764009802d0e76) (q (ReplayFast.packedGroup 6 0x6440e2973d1b4d043e2218076815b1ba4341880d328e06140c340a3884a01d413a827f26a60332038c191015a04c4025810f27b601c4034814d014604c4a5d859d1b4a38d40a78e0e829b053416b8189801a52ea051c131009606440518618821f0aa44a783370482043ca5440cd884a0fec0669387085e60b419b40df826a37cc27e84dd09a214bca66854d0caa037c35687630cfe3a34408938b04ce1824ca3988b0f2a1c4412087f0826b064406b8d9130565d6c07d83fb1d1a007c9c382fb1cc2195414781f525f61c3c1208459257e621402a949281773a340c48c4b174e56ac611800d074230bc09a95f9189a4dec30c818b00ba052405d418b8a7655820c4ce8d074e0e940c48bd317b6199cafc805d17ee15fcab0853b26f506261d283a7031233bc0728d1483130e941d395ab19a657e46788189111a2204b5987bd1c9e4bc411381490156044cc1786170131062610e80db01c635b464e4183a77a0a220c0c3fb03bd00be002823302c25c9c212873d005d03ee0c880d701f65d6a0bfc00d0c3105f606d872e82ef02c407a883282eb1a0c0fe417182ce0eecc03416b85ee4a820b0c3cf078d056e10c815b0eee02cc5fa415b84321ddc645403f807e49ea061c5e70ebd02fe2c1802b0185024e14491c7017d01866808d1717b6024c68a4053807e49ec0309246807f014c01f413d85b21df2099c331205503e607c813306320bdc7d541339f3e0ad4938403f807e4962096cc0b2bd90486a00873902590446943929d06123f1a086c10d06120ad4766410d9b2a0bdc6c4410b9b3e35d46be8d711af2368c0b8932e809b2674003804c81bb267400387288153037405441099f2e0ad492f410789fa1cdc378400780de53e40039602803b007400940fda9024d42074d12b064244ca06ad10d22160b148844089821203540449116815302a47a640dd820e448415a911e81a3034489140d586420b1489040898112042201dc0c10b3a00ea061c5e70ad6061a01dc03b006502f60bf80bd242a0ad490c40bd86320c24911403b807636a40a7815b0612442a054cf5305ee3d3a01dc03302fe36a40a88f5305ee3d32019c1210066431c18490ca8067048408582b5218900760be82c5064249fa009d25102ea4a52006c5ed0bce025c0068617003a00cc0128013088e110401d807b014f25a40a482f92add00ee00680330c2e17b404b801d0026111c20b80050076179c0aa815101fa3d0c7d38d950b2652a401440138bce004c02e85ed012e185c0068033004a00740548047014e1df41fb813700f701ec1f68351056a4462053c025014e63c405e8728814f01740618051026e029a061c07b01fa3efa05ed2e531e20fdc27e95270dd21164a6b40a98bda185c00680330da25094368877f012e00a405480511ee902a6368877f07724a52053c3b907d900ee00e96230bda025c30b800d0066009474084171c6a05546d240138bce17b404b8617001a00cc01292e5003a651c02c87a9014e111c0548da51d0264cc01d9431002502a62f68097003a00cc2f38617001a009497280d9014e111c22080a9328e1ea43d795770cda164402c880d286e4544338868d002605ac1b686fb021902a67ab881927b1029e2f680970c2e00340198025003a651c3d487af2aee19b42c885e700b22034972877d1d1a50dc8a8867105861a34009803b1eea03a40144033803a185c00685ed012e179c35e80050066029cca383ff00b20364354941308920edc9ec818b0d06108c08881f102d5029e019801d0bda06442f38617001a025c05386bb0d0601fa053c05d0d7a001404b86550cae196ca2598e100fe4b9405381f12ece50941cb82ce806700742f681910bce185c006809706ee00cc738865500fe029e02e86bd000a1a5404b877325ae5d9ca128d911e62002405380bc806717b430b8097213a003403f401d8c2e00342f6809700fe00cc1d88193080604a400e85ed0d064274a098194806717b400e8617001a025c01981890fd2037417981930bda1af430b966727ba04a42019413065219fcc9183650ef500ce2f6801d0c2e025c34186bb02ee2774be1401d8c2e00342f680970bce009405492e5003a105c06e82f300660f0c1e883d30326599c9ee81292f5e1644194915104f2467c34b98e680670bcc972956f2e8500760b085ed0c2e025c00680a9004a179c0c9816d025200cc00e868d2eda526403b8966803b00cc2f68617001a064c0b085e7012e009497280a9002600ec03293cd2cce05b41d780c301aa10a423389690b0e52a400e40d585be3dea061c4030252599c0b682f3004a20a406180d50f6a095ca6b86050a8e140c013813312520d4c1f0826f122e1a5c10540d592ce04f403a89d2806717b430b8097001a02a40c984030252599c0b68161075e0bcc2f3802525ca53e41fb86890a8a0054005818100260dd401d83d3286e182421983650066035413c8f7a830319ac1aa83412932176412887f482c30ebc2f68617012e003405485e7267e10acc43916506721cfc0f1819302da599c094840308660df40df90048077014404e8087037500362f680970076185c0b08051030200340c181af1b4a01942bb41838bda025c01d861702c206040068051035e285c2f681610bce025c2cd803b0c2e01440c0800d0b3a060c2238199035e26f419580471b4a) (ReplayFast.packedGroup 6 0x19ca029c03100fe05d43418ee900ca006c02d8155081a01dc0a291ec809f00c400d804f00a601fc341817506463b0c0328087029e0554861840d045245dc03b84610aa24994030804711361cac81140618ede475a02dc683284a13f43b1811b0e6d014e184803100ca006c2ce865900a6016c76b86f1295203d402fc5850795016e184859d00a6053c0ba859d00ca383c030805b0ede017a030c1750ec6017e09f94d280a75254005857f029e4b5c864404f864600c4084803d8b3a031a018c031020a0c0401e804f00a64a5418f8fbe80a70afc1568fae809f0414180803d06223eda01ec57f2976090a018c0310196019400d80990b42013c01e831b02ae00ec0f48da512c2508201ec0cb0ae63edc950831900a249ec00c8da100be1d440d440318ae600c423a80eb01321684a78803b0636014c05892aa8063006c01e803102ae3e8a018c03d0062002c00d93630a72055c0328da526b500f693d857302e900c62b9803102ea03aa018c56b2929006e00d912b0ad6006c895856f003644ac03080312266006c8958e351c720ccc18982bf223a448c0918f548063006c895803109ce530c88e806322620b9c01e912280c7006c30b912a8063006c8958617003644ac2b78f551c6a38e48988379062e447489198ab0485006e041801b223a38d471c80270062448c1768345226100c601880270036447471a8e390d064ed47aa831f226224cc03187630281018e01886830036447432c80271c7238d49da8f55063e44c442f81ef1266155c89a805b0ede0894023813f21e6226c7f7405b93e61dea018c0270036447489982b505ee3d54a9f9122804f17b4a5d401b8036018c051845b0aae38d419180d11eaa1a0c003810303f9006e03185070146116c2ab8e351c7201ac7aa8031012a1344891801b226a19fca1284fd29521954a66802704ce1e3489c91370cf2193c87594330705006e02d80630a0e028c33a801b21d603dc47c91071fde4ce4c91914321e501ae03180a309d252ea031c06b01460f6c035825d00c644c2051c557088603a204ad13108860972035c06b1eaa1554191408380d6155c30c406b8aae110c0358f55056a0c8c1849133223a448c2bf824280d7110c031c55700c6049c88e80e92a82441a031c5572246034417b94c32265018630b9130807b44c401e809704121324020911d212a0ccc899823302be445201ece351c7244c47aa8379057e4474899803d0131014e2da85af2261012607a86f08067185c017859d013653a4022809b00fa00cc89590cf02a218da019c073005100be00e80258c2e014a00bc1d700ba036400b401f899e1a6a007c57308ea007c04b8025001e075c01b805d013a1c8c002948b07fe02bc0d198110292020c09988a8801f11d40198025003e025c2b980490da253340358233043e008435587630fe6154c2c2806929a200bca409491001e16a47fc80630f1604843d6871706e2589c23580d50b6a04e42fd80608127522cac7840b30c61f2a024c025003e01243918033012e15cc049822b2a82064c01794e901c20a2409d8203026e0b1487e40938ae611d400e404983220124b338033004a007c04b857300d608cc115954101261dec0d9873d2e4e0382035c4750066028a024c191003e11d40198025012e15cca40806927aa154c4ed873500925264a3885a880930644a3884750ae65204035806d30c60b640c8877f04661b5c1b8846b044100ce23a801f004a530c2b9804529a2276c239866b022a16d4331809100d601b49ea8641012e063c2ce85730efe08b400298c306e211ac88a4025803e11d42b993f900d2534402280fc803f11d42b9802500661a7427e93f90ec614cc00f881e806700cc23a857300fd00ce0c7802504c611d42b9800d0b3600ec01982d30ed208bc2a9896b022d00ee01b994700b900ce012865931d215ccc1780250cb263a4a4a800f08ea15cc9ac80330ec6154c7fc82632e7500ce06682890091009623a857301820094006858f0b3600ec019810d05ee0c246c994a90c12140c9ac8239047e15cc3be85f1019e18f439e800b0eb60d647fe4033807611d42b980c1004a1674019858f001a02547d38edf1dba52a49ac814f047e08e40548ef1019d025618c85731f5d00ee2b9803b012a00ec2b99294807711d42b980c1001a0b4c012859b01f2163c08682f70612364ca54935901be08ec05e803b03da1fbc7de40df88ea15cc06080250b3a00cc00681ef0b3603e417b8309021a001401b858f1b2652a49ac8f5d265e225c45082151ed250fc19a8139029202a2069c147287d03360238203061211448ac40ad82ba50fa051c5730039007e0b6801e813f07bc0c4401f803e064a046c39d0ffd01c6196839e80ab17240a4401f813e064403880d730566204069941d2eb603ec1fd801f049a012c17d872925f6023422c80a31cc256ec056865d00aa3bdc6d38e39029e0da202ac2a9049a0fec02a8240815b0aa421288130f7e015602a98852d01028e03881912eb6035c1668134811b07d421c4071832201c4051808d00d226bc9ed874901990236051854b00e214b40c880250cfe1d8c04681fd01be0b5c1589776814701c429684fd03221bc4a6b80ed0552028c4d780ad0262195431a810f0c3104c6038852d0de2064427e94d701da0aa405189af015a09f40c3810f0df2)))) (q (q (ReplayFast.packedGroup 6 0x2384055888102f2044c96c87b5003e13549ba401f800a001c00480190dc204ec368801f09f100ce0028431005e00dc00380090032160c2f386e1027605b4b138129003a631a017c033000a103c00c803500821f1c00381391262178c1ce80091c4a0d241da819b05de073c0e688df11c609244268599005e200a020c005000e0e7400c8395001100d6002800702721f1c207839d003200244988395000a04e43e385e3081e0e7400c8035086a237c47188d1123e21347128349010216641c4880305de45fc34c8854806b103c1da8e250067235447192c0805f1a641814023886263d41a58036803f285419381b5003d003e0028e6727be008a003d4bb0bda003c21880650ad6179c01780072bfa0d12003c00502ea179c0038162805f00140248032802f5e3404e400f801e010402280171452027200bc041008a003c5be82450082011403289be801f0104022800f000a0104215880f0032027403f856b13ee005c149829706363bb419294a9005e00d40378075030e11bc1f74035a9f257549b6402f8ad61cbc0608073005e01a401a401780f2020c045801681070104022827716f627dc2fe8197018a2c4203fc041008a01e4afe807d800a10ac2f682970ad613f413b880f29660d14a5494372a5214bc01780f130d64b9406e8239047a0e8c9e440798082011404f8b26808b011402c988b03224e0c04e809f00f22cc458481370036065ca7494b1001a00b40e44079800a01149c1809d0bc6108c00c83a500f217b40028019013a178c03c988b0f7201f203cc0051be60a4c14b92a0808b52ec2f6804500f202743e18423001a0e9403ec0050c2e000405394e9013602c40884079a97617ac03286170002050c2e485c504da52a2033c0050bce030c2c1857f0a4e02fa022c005008a113419680190526179c2c1802b80564a82022c09d03222c740218b9b2b56065c5b1806707f20bcc1d094e5111a05f4ad84043b28e03643cc8b6302320112020c643008100ee04e8149026e0c6c896400f901e26fa005c56b09fa20342d5800b29765dfc02a854e80171134000400586ae15cc005857f000a00ec00792e500820e9421180a7209d003e2b9857f0082002c2b9857f001e00ec1d28042800b0014005c00b032501de4fe877080e715ac14f406d8ad6041a011c4eb004501ae0eb8bc880c7075c5fe406183ae2fe202fc03b182d016e01d8c5480a700ec5d5404f807630ea023c5e70f0d00b601d86bc803f00ec172400b808e063c0b685730016024c00f81a512fa058a005c18f0bce003c027802d001653a47d1402d808e063c2f3802d3202002a016c053007615cc31086ab0d1204f4016877480a700ec2b980750ee6152c24787750efa0b64ae74047831e179c027816d007607bc2b9886700a64b9427e8325103e041c4eb877d0aa21a34246804712d64f6cb9396670a621674316810b0689014e0b689c6809f144c2b9861900ca01f40b68573009e014c000940f068a058a029c07d009e15cc029800102c601e4476808e80a7503c005404f82da271c02788ed0015013e03e8573009701fca4a809a808f0b4c01d4045872e12ec2f18137076605c201fc149007d01060a4800a807f17b4000403d8292027409b801a807715cc0bf40358096274a018c5830bce01441968293018600ac7d84021a96a2f0a00ec5ed0f0e11b41d6882f0c89005e242812a8017110c000c01d002e00040058021286a00c430b884880630104012c2090049008600e80170002002c00d8021008208240ff81590c2e00fa010c0170036185c27f81591079007600b86170016025c119801d065a13fa00ec00b2a82010400b8209002e000430b8494802f000400580172a820074a48806f23da475c16291de803b002c04b80170466000400d802107ba13fc00e803102a2432416290c28063487c1629212803b025c11995410d2a0194037918929023a349a885c301c2049400481511285005e0058097000200740379491002e0f7411691ec802f000400d800b003a01bca488097002e05440188321242608b48eb40318002002c00e806f2922025c301822d23ed005e00b90c28043054c861825d219d005e19090d8802b0e2c1ce8d048003005400584c9012e0004116823323be47dc17b91ec800300542bf801700160114048806d29a213240188015292e006c00080210b3600ec1ee8139007a432417b8034807b054490f923b015a46aa010c0150c31005e00580450122132400a8021018652542ce8043002e0c6c0b589ea80430084005403180164d64010c045099201ca00ac61700165744022801b012e132404881ef002a01b42b580c3292a4d64239825b063604e433192a524f646cc8c7943f033a228c44c81b1265e40b4a3190d2801700c430b803100ca008434a809b008e00f47d78da506423e5c027857f0b1e123c304800b0a8a4fdc3ba8028809f3ebc1908f971b4a013a01ec6950079013e0328344808f008434a8031008e00f61a882b5007a4942023c69501361a347d78fc706423e5c2cd87eb1f890086018801b009e3efc01086850d061a047b78fa3022216d41a1800d03de034a010c04f1b4a3efc018806503fa1d3c0298fa30afe00343b992e503de3cdc7b780210a8a3f0c0d380470ede3dea010c00d00421cdc02f860880a715fc007404f8062013c94a80530b3a) (q (ReplayFast.packedGroup 6 0x4dec02c856b04be052c002813701220224026807a802300940b98011001600ac14980a90c8615ac0a58051014602e4813891d1f4d00ae0b9802500160044321805d02965e34368907500e5002e03284fd0ad652ec0008005001650a42e4814304d900160e28004802300940428011015201e4015974d13c601240338038802300c41968010806300940559351010a00ac4f180310071004601280ab26a2116c149803500a2004201ac0ab26a2021448089031456388464c8031b28e166ca5d402582e6035c0148e1b065a0144012802703a601fc04286152bf2005c637809b0526316ca77812d005a025c02a8372804f0cb40148026804b0cb40b980d700520094149801700fe009e81586172059009606080410069004e22180271c3600a4018832d00a2004c012803f05ae0b34016805505260aac00b805f00b6020c056403f806200fc00940558c2e3ec201fc02500a20cb4249402587f605cc04b872305ae015401f8057036e009202bc1730e46025c16b81ef065a0fec14281610c2e02ec03f902c807f4d64062401387f600c40b9801326b2015c04b872305ae0312009c051005200c47d7832d005205cc04b872305ae01540098911007e478202ac09705ae02bc06340138052004a01fc055000100c6221803100ae030c01f405780a200a47d740318886386c028832d2aee1c2401898bd0f6100c62218e1b00a20cb401887b1007f53a4000403180ee203402b803f22be00c203bc0511d1a369416b809680af014402b80a700ed00fe30b80a1012e0b5c139402782e615aca5d81930afe05fc488803e800b009c2b594bb0afe00140bf40579d1a015c6d24031891220342e7819e800b4d44002859b328d00169aa93510b1e001404c80a30de2562cb01400585ae26cc46340038006001401840c7800a0602062c005030500560028014818300140bb40bb8176000a05fc00502e90136002804c817b001407a40b9800a07f205bc1ad000500a60028028816b0b4400140b38822000a058c00528c902be002816e815b02e400140a98656000a028c0510005029e00280b081470014374409d8c0e000a04dc85900050266002844e812b06ac0014093800a29f2048c00527bd023eb8f8002811759e4001408792ea000a042c0b30005020e0718002810302dc001407f816a000a03cc0f3000501d60028d3a80e700146b2406f81fe000a034c00517bd01860028d04809300146474047800a0182021c005195d00f6002848a8077001463d4039800a3252015c005192d008e0028bca803f00145ff4019800a300200bc005090d00360028d3880130524505801a800f05b40154003800a000c2f385830032110c0114003802e007c006800300122e6cabb800703222c74021809d00722d8c1cb81a10afe604c7468ded1666111c6dc891113f100e6006800901b22e6a00fc00d000600245cd8b7103222c7407280d916c50026002800d0032001c001800903222c744308987109e110c0028019000e002436e83f4801b0014001988b003e1f6c04e85e300b2006499f8039122200ec59886a1000a110c0068177012e021201dc003003e4cfc01c89110672001c9bd8059007607d432f8443001a05fc04b811e8077001400c800700121b74001801f267e00e4488988b0fb602742f1800d254900e600280070006622c00f87db013a064402c8009007236ac38a80d700762094818897f1242227a01dc005000e035c38a8dab02b640c200fc0050006064402c80070012006400f8039267e00ec58d895716a500ee0028007001200644128987109e110c200401f800a000c00c844302ee0cb4149801f05ae3a3401d85e7007900ee221937b0c32062c01d401f88864dec006817f00763bb40c54003803e2df4001844301b20cb40d9802f013a007c06c8b57000e00240238b110c1a248a023c01f01b22d5c4cf842b0cce2d92017c6db005d00d600281772541000e0c98005000e000c00f800916f61c5400c86dd267e001417191fa8007101c01a8037000601160b6880f1412179c094801d0a49000e00f8007006a00dc0048b7b0c16201c5ab800303660fc44898b4912fe4e0c0738b64806b007c003800916f6182c01a8b570006244c5a4892112fd00d6002801f02da001c0048b7b0c16006436e880f2cce04a401a888d111e260446a9563102e0ecc1da87991c4a2d94750827105fd00d600f98ad31320acc5a44033825e0002015c2b30005007e002801f000e006401585ed0bce0a4c04e8033006a011c5cd8b6f08560a5c0224047800a00ac2f68019000e002436e893d12be0fd2022c0050052010630b9294806b001401585e7013a00642f682930bba001c1ce80090876239447183c1109e213409d83f5100a1024380402b873a00ac3ff809c80670e74064402b888600142c1802a805f20342c195fd03261824205954d0d92186a015c01900470a4c196802a803f001400f80070032002496088df11ca4b3c427802307e9007eafc8005000e002400c86e102761b4400f834f000a001c00480190dc204ec36e840f16c2266c58d800302f62d4a00fc6d12faa001400f800700120064370813b0dba1b44218802f006e2e6c019811302522c6c4a0876680671f5c96c80470d8a03ba00fc005000e002400c86dd0da210c40178037081e0e74bea8b9b279a00cc58d876714ae) (ReplayFast.packedGroup 4 0x1cfc0a4835b0576027418e8361007a02943da81bf115d001e0c88009001a075c309868b0bc604dcbc680750022001c447887b26662134059804f001e005404980b502ce166442085ed02261e642be85a6801f203c0eb881502da004c00b856b09fa52a403e83250afa165c2dc85bb08ea1ee437884e1001e26da009c60b104a244c01d96f30079001e008868b2f1a01d4407964d2b62626403080db00861d2c00396030076209400b40118d165e3403a880f12fe4b3cb2692eb2b62626403083bd01b6010c3a580072c0600ec0438016801b05b42b485e7002e182c0068113025200f435388d3122601844bf8845068e01d2006c16d0ad2005c30585e725b21e64006801112fe26141a3887b00ea00744228051040e024a008d2d90f3205b42b480170c16179c2c185ad1226206c01e83e31b8a63ac022824500e900361ce98b511f500260c88009006e0d2c0c88051065a00341ce8013023a0f9401e81290021004e028832d001a0e742098113002200f4c3488e310f600cc0b440119b8a02ac028800d073a002401b816d08762394436806f0ad200a2006c009006e003401780752bf20914030832d00a2102c08080010052050c0e087b11f5d00262d6978d011a01d4006840b10160022002c01302e6110c0c9802502e60044a5d85e70182))) (q (ReplayFast.packedGroup 3 0x2c40a4983500d50036196800901721a1405380bd00a202a4309978d011a026c007937b001a074c06b8026801f00845f2400da6f611645e7400b8696000c003400981520a4c02092a0800f001400381930012003400c8245065a014400895f900d253bc0118083001e007c488800b014a005c04080b68023014c04b802d013e0aac02a80291f4d003eafc80690846020ca3f87b9124a022c447887b2bf201a4028832d031a01c40b28377072e014c089803d08ba02941e48094801b00240c9933f31164e0c1a58023065a000404185cb12da41fa004c193008e04dcbc6801900b24cfcc45937b003e008c00d87b90e36) (q (ReplayFast.packedGroup 1 0x2f437880030b5a000447694e90f62012a001c007000a000c0eb4005800e00140058443065a002401680bd00da003401b805d04be018cabb8001011e) (ReplayFast.packedGroup 0 0x443000e0cb40288009017e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39743 : (runProg 6 (evenMask 217) (s39743,get4 s39743 0) p39743).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h24 h60 h64 h72 h76 h79 h80 h103 h106 h112 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u106 Z2356 106) 109) 112)
  have u111 := (R u112 (R u109 (R u103 Z2410 103) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s39743 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R u60 Z3075 60) u64 64),Z6956,(R u1 Z4 1)⟩,⟨Z1005,Z4184,(R (R (R Z7686 u24 24) u64 64) u128 128),Z1005⟩,⟨(R u93 Z1531 93),Z5189,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2323 109),Z6204,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u12 Z152 12),Z3452,Z7158,(R u12 Z152 12)⟩,⟨Z1139,Z4473,Z7788,Z1139⟩,⟨(R u103 Z1796 103),Z5469,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2603 113),(R Z6470 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z406,Z3652,(R Z7337 u24 24),Z406⟩,⟨Z1307,Z4719,Z1307,Z1307⟩,⟨(R u109 Z1906 109),Z5654,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2774,Z6664,Z2774,Z2774⟩⟩,⟨⟨(R u80 Z711 80),Z3874,Z7536,(R u80 Z711 80)⟩,⟨Z1418,(R Z4862 u72 72),Z1418,Z1418⟩,⟨(R Z2107 u42 42),Z5986,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2895 49),Z6831,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3205 u110 110) u128 128),(R (R Z6991 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1026,Z4291,Z7705,Z1026⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5342,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2506 113),Z6256,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3498,Z7209,(R u65 Z226 65)⟩,⟨(R Z1173 u24 24),Z4519,(R (R Z7822 u64 64) u128 128),(R Z1173 u24 24)⟩,⟨Z1826,Z5517,Z1826,Z1826⟩,⟨(R u60 Z2646 60),Z6512,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u106 Z492 106),Z3718,Z7364,(R u106 Z492 106)⟩,⟨Z1347,(R Z4785 u72 72),Z1347,Z1347⟩,⟨Z1953,Z5704,Z1953,Z1953⟩,⟨Z2792,Z6721,Z2792,Z2792⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z3986 u72 72),(R Z7576 u24 24),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1440,Z5075,Z1440,Z1440⟩,⟨(R u106 Z2182 106),Z6022,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 Z2959 60),Z6854,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3320,Z7058,(R u65 Z63 65)⟩,⟨Z1042,Z4354,Z7735,Z1042⟩,⟨(R u80 Z1640 80),Z5378,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2523 49),Z6358,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z270,Z3542,Z7251,Z270⟩,⟨Z1196,Z4575,Z1196,Z1196⟩,⟨Z1844,Z5558,Z1844,Z1844⟩,⟨(R u49 Z2682 49),Z6564,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z554,Z3773,Z7492,Z554⟩,⟨Z1376,(R Z4807 u72 72),Z1376,Z1376⟩,⟨(R u103 Z2010 103),Z5757,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2828,Z6757,Z2828,Z2828⟩⟩,⟨⟨Z930,(R Z4015 u72 72),(R Z7635 u24 24),Z930⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5101,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2215,Z6066,Z2215,Z2215⟩,⟨(R u60 Z3004 60),(R (R Z6877 u64 64) u128 128),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3375,(R Z7095 u24 24),(R u1 Z101 1)⟩,⟨Z1114,Z4418,Z7760,Z1114⟩,⟨Z1735,Z5429,Z1735,Z1735⟩,⟨(R u113 Z2555 113),Z6428,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3615,(R Z7308 u24 24),(R u15 Z305 15)⟩,⟨(R Z1250 u72 72),Z4616,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z1860,Z5608,Z1860,Z1860⟩,⟨Z2750,Z6612,Z2750,Z2750⟩⟩,⟨⟨(R u12 Z585 12),Z3829,Z7516,(R u12 Z585 12)⟩,⟨Z1402,(R Z4836 u72 72),Z1402,Z1402⟩,⟨(R (R Z2051 u39 39) u48 48),Z5859,(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6805 u64 64) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z979,Z4134,(R Z7660 u24 24),Z979⟩,⟨(R u93 Z1499 93),Z5138,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u12 Z2251 12),Z6138,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3047 u124 124),Z6911,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u45 (R u29 Z3121 29) 45),Z6960,(R u1 Z18 1)⟩,⟨(R Z1014 u24 24),Z4254,Z7690,(R Z1014 u24 24)⟩,⟨(R u93 Z1535 93),Z5317,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z6216,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩⟩,⟨⟨Z164,Z3458,Z7174,Z164⟩,⟨Z1144,Z4478,Z7797,Z1144⟩,⟨(R u103 Z1808 103),Z5477,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2613 113),(R Z6484 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3660,Z7343,(R u65 Z434 65)⟩,⟨Z1317,(R Z4752 u72 72),Z1317,Z1317⟩,⟨Z1927,Z5666,Z1927,Z1927⟩,⟨Z2778,Z6676,Z2778,Z2778⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z3878,Z7547,(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u60 Z1422 60),(R Z4870 u72 72),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2121 109),Z5996,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2913 49),Z6839,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩⟩,⟨⟨⟨Z35,Z3211,Z7011,Z35⟩,⟨Z1030,Z4310,Z7710,Z1030⟩,⟨(R u93 Z1590 93),Z5351,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2510 113),Z6272,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z244,Z3505,(R Z7228 u24 24),Z244⟩,⟨Z1180,Z4538,(R (R Z7831 u64 64) u128 128),Z1180⟩,⟨Z1830,Z5531,Z1830,Z1830⟩,⟨Z2660,Z6524,Z2660,Z2660⟩⟩,⟨⟨(R u106 Z504 106),Z3724,Z7375,(R u106 Z504 106)⟩,⟨Z1354,(R Z4789 u72 72),Z1354,Z1354⟩,⟨Z1963,Z5715,Z1963,Z1963⟩,⟨(R Z2810 u39 39),(R (R Z6730 u64 64) u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z895,(R Z3993 u72 72),Z7583,Z895⟩,⟨(R Z1460 u76 76),Z5082,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6030,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u106 Z2978 106),Z6858,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3327,Z7062,(R u65 Z67 65)⟩,⟨(R u29 Z1057 29),Z4370,Z7741,(R u29 Z1057 29)⟩,⟨(R Z1654 u128 128),Z5386,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2527 49),Z6392,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z290,Z3563,(R (R Z7264 u64 64) u128 128),Z290⟩,⟨Z1200,Z4584,Z1200,Z1200⟩,⟨Z1848,Z5582,Z1848,Z1848⟩,⟨(R u113 Z2713 113),Z6574,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3799,(R (R Z7500 u64 64) u128 128),(R (R Z561 u76 76) u79 79)⟩,⟨Z1384,(R Z4815 u72 72),Z1384,Z1384⟩,⟨(R u103 Z2019 103),Z5777,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2832 103),Z6768,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z934,(R Z4027 u72 72),(R Z7640 u24 24),Z934⟩,⟨(R u93 Z1487 93),Z5109,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2224,Z6074,Z2224,Z2224⟩,⟨Z3011,Z6885,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3392,(R Z7115 u24 24),(R u65 Z115 65)⟩,⟨(R Z1119 u24 24),Z4429,(R (R Z7768 u64 64) u128 128),(R Z1119 u24 24)⟩,⟨Z1750,Z5439,Z1750,Z1750⟩,⟨Z2575,Z6444,Z2575,Z2575⟩⟩,⟨⟨(R Z323 u39 39),Z3619,Z7313,(R Z323 u39 39)⟩,⟨Z1254,Z4677,Z1254,Z1254⟩,⟨Z1864,Z5616,Z1864,Z1864⟩,⟨Z2754,(R (R Z6626 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z3847,Z7520,(R (R u12 Z590 12) u16 16)⟩,⟨Z1406,(R Z4840 u72 72),Z1406,Z1406⟩,⟨(R u103 Z2057 103),Z5956,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2873,Z6812,Z2873,Z2873⟩⟩,⟨⟨Z985,Z4150,(R Z7664 u24 24),Z985⟩,⟨(R u29 Z1503 29),Z5151,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u106 Z2270 106),(R (R Z6168 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3051,Z6922,Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 (R u93 Z3150 93) 109),(R Z6979 u24 24),(R u65 Z22 65)⟩,⟨Z1018,Z4270,Z7695,Z1018⟩,⟨(R u29 Z1555 29),Z5330,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2394 45),(R (R Z6232 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3464,Z7181,(R (R Z189 u72 72) u76 76)⟩,⟨Z1148,Z4498,Z7805,Z1148⟩,⟨Z1818,Z5497,Z1818,Z1818⟩,⟨(R u113 Z2617 113),Z6496,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z455,Z3675,Z7347,Z455⟩,⟨Z1327,(R Z4757 u72 72),Z1327,Z1327⟩,⟨Z1943,Z5674,Z1943,Z1943⟩,⟨Z2782,Z6696,Z2782,Z2782⟩⟩,⟨⟨(R u112 (R u80 Z819 80) 112),Z3882,Z7552,(R u112 (R u80 Z819 80) 112)⟩,⟨(R u60 Z1426 60),(R Z4890 u72 72),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2165 106),Z6004,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u113 Z2933 113),Z6843,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3255,(R (R Z7030 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1034,Z4318,Z7716,Z1034⟩,⟨Z1606,Z5357,Z1606,Z1606⟩,⟨(R u113 Z2514 113),Z6286,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z260,Z3512,(R Z7232 u24 24),Z260⟩,⟨Z1184,Z4550,(R (R Z7836 u64 64) u128 128),Z1184⟩,⟨Z1834,Z5542,Z1834,Z1834⟩,⟨Z2670,(R (R Z6532 u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z3738,(R (R Z7382 u64 64) u128 128),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1358,(R Z4797 u72 72),Z1358,Z1358⟩,⟨(R Z1972 u110 110),Z5724,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2817,(R Z6736 u24 24),Z2817,Z2817⟩⟩,⟨⟨Z906,(R Z4002 u72 72),Z7608,Z906⟩,⟨(R (R Z1465 u76 76) u124 124),Z5089,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2198,Z6046,Z2198,Z2198⟩,⟨Z2990,Z6863,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3337,Z7084,(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),Z4382,(R (R Z7747 u64 64) u128 128),(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5406,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6404 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3572,Z7272,(R Z294 u72 72)⟩,⟨Z1232,Z4597,Z1232,Z1232⟩,⟨Z1852,Z5588,Z1852,Z1852⟩,⟨Z2734,Z6588,Z2734,Z2734⟩⟩,⟨⟨(R u12 Z568 12),Z3818,(R Z7505 u24 24),(R u12 Z568 12)⟩,⟨Z1391,(R Z4822 u72 72),Z1391,Z1391⟩,⟨(R (R u103 Z2027 103) u111 111),Z5788,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2841,Z6772,Z2841,Z2841⟩⟩,⟨⟨Z958,(R Z4042 u72 72),(R Z7644 u24 24),Z958⟩,⟨(R u93 Z1491 93),Z5117,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2235,Z6084,Z2235,Z2235⟩,⟨Z3037,Z6891,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3399,Z7125,(R u65 Z125 65)⟩,⟨Z1127,Z4446,Z7773,Z1127⟩,⟨(R u106 Z1756 106),Z5448,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2579 49),(R Z6452 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z354,Z3635,Z7318,Z354⟩,⟨Z1278,Z4686,Z1278,Z1278⟩,⟨Z1868,Z5624,Z1868,Z1868⟩,⟨Z2763,Z6636,Z2763,Z2763⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3859,Z7525,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1410,(R Z4848 u72 72),Z1410,Z1410⟩,⟨(R u103 Z2062 103),Z5964,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2882,(R Z6818 u24 24),Z2882,Z2882⟩⟩,⟨⟨Z991,Z4155,(R (R (R Z7672 u24 24) u64 64) u128 128),Z991⟩,⟨(R u29 Z1507 29),Z5159,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2298 45),Z6182,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3060 60),Z6946,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3180 u64 64),Z6984,(R u65 Z26 65)⟩,⟨Z1022,Z4277,Z7699,Z1022⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5338,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R Z6246 u24 24),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3489,Z7204,(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1169 u24 24),Z4514,Z7809,(R Z1169 u24 24)⟩,⟨Z1822,Z5508,Z1822,Z1822⟩,⟨(R u60 Z2639 60),Z6504,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u12 Z471 12),Z3690,Z7354,(R u12 Z471 12)⟩,⟨Z1333,(R Z4764 u72 72),Z1333,Z1333⟩,⟨Z1948,Z5694,Z1948,Z1948⟩,⟨Z2786,(R (R Z6708 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3886,(R (R Z7565 u64 64) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u12 Z1430 12),(R Z4900 u72 72),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u106 Z2172 106),Z6014,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2946,Z6848,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3261 u111 111) u128 128),Z7054,(R u1 Z43 1)⟩,⟨Z1038,Z4334,(R (R Z7729 u64 64) u128 128),Z1038⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5367,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z265,Z3528,Z7241,Z265⟩,⟨Z1192,Z4565,(R (R Z7847 u64 64) u128 128),Z1192⟩,⟨Z1838,Z5550,Z1838,Z1838⟩,⟨Z2677,Z6544,Z2677,Z2677⟩⟩,⟨⟨(R u12 Z522 12),Z3765,(R (R Z7397 u64 64) u128 128),(R u12 Z522 12)⟩,⟨Z1368,(R Z4801 u72 72),Z1368,Z1368⟩,⟨(R u103 Z2004 103),Z5748,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2821 103),Z6748,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z922,(R Z4009 u72 72),(R (R Z7622 u64 64) u128 128),Z922⟩,⟨(R u29 Z1472 29),Z5093,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2211,Z6058,Z2211,Z2211⟩,⟨Z2999,Z6869,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3352,Z7089,(R u1 Z91 1)⟩,⟨Z1095,Z4399,(R (R Z7753 u64 64) u128 128),Z1095⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5421,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),Z6416,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3591,(R (R Z7282 u64 64) u128 128),(R Z299 u72 72)⟩,⟨Z1240,Z4607,Z1240,Z1240⟩,⟨Z1856,Z5598,Z1856,Z1856⟩,⟨Z2743,(R (R Z6600 u64 64) u128 128),Z2743,Z2743⟩⟩,⟨⟨(R u12 Z575 12),Z3824,(R (R (R Z7511 u24 24) u64 64) u128 128),(R u12 Z575 12)⟩,⟨Z1395,(R Z4828 u72 72),Z1395,Z1395⟩,⟨Z2042,Z5812,Z2042,Z2042⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6794 u24 24),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z967,(R Z4047 u72 72),(R Z7652 u24 24),Z967⟩,⟨(R u93 Z1495 93),Z5128,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2240 u111 111),(R (R Z6100 u64 64) u128 128),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3043,(R (R Z6900 u64 64) u128 128),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3433,Z7137,(R u65 Z129 65)⟩,⟨Z1133,Z4462,Z7779,Z1133⟩,⟨(R Z1787 u39 39),Z5458,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2589 49),(R Z6462 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3644,(R (R Z7331 u64 64) u128 128),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1292 93),Z4691,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z1879 45),Z5648,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2770,(R (R Z6650 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z3864,Z7532,(R (R Z694 u13 13) u16 16)⟩,⟨Z1414,(R Z4855 u72 72),Z1414,Z1414⟩,⟨(R u112 Z2070 112),Z5976,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2889,(R Z6823 u24 24),Z2889,Z2889⟩⟩,⟨⟨Z998,Z4167,(R Z7678 u24 24),Z998⟩,⟨(R u93 Z1527 93),Z5179,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2303 45),Z6190,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3067 60),Z6950,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u60 Z3077 60) u64 64),Z6957,(R u1 Z5 1)⟩,⟨Z1009,Z4186,(R (R (R Z7687 u24 24) u64 64) u128 128),Z1009⟩,⟨(R u93 Z1532 93),Z5313,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2324 109),Z6208,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u12 Z158 12),Z3454,(R (R Z7162 u64 64) u128 128),(R u12 Z158 12)⟩,⟨Z1140,Z4474,(R (R Z7790 u64 64) u128 128),Z1140⟩,⟨(R u103 Z1797 103),Z5471,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2604 113),(R Z6472 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3653,(R Z7340 u24 24),(R u1 Z408 1)⟩,⟨Z1309,Z4730,Z1309,Z1309⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5657,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2775,Z6668,Z2775,Z2775⟩⟩,⟨⟨(R Z722 u110 110),Z3875,(R (R Z7538 u64 64) u128 128),(R Z722 u110 110)⟩,⟨(R u12 Z1419 12),(R Z4864 u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5988,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u49 Z2902 49),Z6832,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3207 u110 110) u128 128),(R (R Z7000 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1027,Z4292,Z7706,Z1027⟩,⟨(R u93 Z1580 93),Z5343,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),Z6260,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3500,Z7210,(R u65 Z227 65)⟩,⟨Z1175,Z4529,Z7824,Z1175⟩,⟨Z1827,Z5522,Z1827,Z1827⟩,⟨Z2647,Z6516,Z2647,Z2647⟩⟩,⟨⟨(R u106 Z495 106),Z3719,(R (R Z7369 u64 64) u128 128),(R u106 Z495 106)⟩,⟨Z1348,(R Z4786 u72 72),Z1348,Z1348⟩,⟨Z1956,Z5708,Z1956,Z1956⟩,⟨Z2794,Z6723,Z2794,Z2794⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z3990 u72 72),(R (R (R Z7577 u24 24) u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1441,Z5076,Z1441,Z1441⟩,⟨(R (R u106 Z2183 106) u110 110),Z6024,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u60 Z2961 60),(R (R Z6855 u64 64) u128 128),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3321,Z7059,(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),Z4362,Z7738,(R u29 Z1044 29)⟩,⟨(R u80 Z1644 80),Z5380,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2524 49),Z6360,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z281,Z3559,(R (R Z7256 u64 64) u128 128),Z281⟩,⟨Z1197,Z4576,Z1197,Z1197⟩,⟨Z1845,Z5573,Z1845,Z1845⟩,⟨(R u49 Z2694 49),(R (R Z6566 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z558,Z3774,Z7494,Z558⟩,⟨Z1380,(R Z4809 u72 72),Z1380,Z1380⟩,⟨(R u103 Z2013 103),Z5759,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2829 103),Z6758,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z931,(R Z4016 u72 72),(R Z7636 u24 24),Z931⟩,⟨(R u93 Z1484 93),Z5104,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2217,Z6068,Z2217,Z2217⟩,⟨(R u60 Z3005 60),(R (R Z6880 u64 64) u128 128),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3382,(R (R Z7106 u64 64) u128 128),(R u1 Z102 1)⟩,⟨(R Z1116 u24 24),Z4419,(R (R Z7762 u64 64) u128 128),(R Z1116 u24 24)⟩,⟨(R Z1736 u42 42),Z5430,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2556 113),Z6432,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3616,Z7309,(R u15 Z308 15)⟩,⟨(R Z1251 u72 72),Z4618,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1861,Z5611,Z1861,Z1861⟩,⟨Z2751,Z6616,Z2751,Z2751⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3830,Z7517,(R (R u12 Z586 12) u16 16)⟩,⟨Z1403,(R Z4837 u72 72),Z1403,Z1403⟩,⟨(R (R Z2052 u39 39) u48 48),Z5862,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨Z2867,(R Z6806 u24 24),Z2867,Z2867⟩⟩,⟨⟨Z980,Z4135,(R Z7661 u24 24),Z980⟩,⟨Z1500,Z5142,Z1500,Z1500⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6148,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R Z3048 u124 124),Z6918,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u45 (R u29 Z3125 29) 45),(R Z6971 u24 24),(R u65 Z19 65)⟩,⟨(R Z1015 u24 24),Z4258,Z7691,(R Z1015 u24 24)⟩,⟨(R u93 Z1536 93),Z5318,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2337 45),Z6224,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z177,Z3460,Z7177,Z177⟩,⟨Z1145,Z4490,Z7798,Z1145⟩,⟨(R u103 Z1809 103),Z5479,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2614 113),(R Z6488 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3665,Z7344,(R u65 Z440 65)⟩,⟨Z1321,(R Z4753 u72 72),Z1321,Z1321⟩,⟨Z1936,Z5668,Z1936,Z1936⟩,⟨Z2779,Z6680,Z2779,Z2779⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z3879,Z7548,(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z4872 u72 72),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2122 109),Z5998,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),Z6840,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3233 u64 64),(R (R Z7015 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1031,Z4311,(R (R Z7711 u64 64) u128 128),Z1031⟩,⟨(R u93 Z1592 93),Z5352,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2511 113),Z6276,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,Z3506,(R Z7229 u24 24),Z247⟩,⟨Z1181,Z4539,(R (R Z7832 u64 64) u128 128),Z1181⟩,⟨Z1831,Z5532,Z1831,Z1831⟩,⟨Z2661,Z6528,Z2661,Z2661⟩⟩,⟨⟨(R u106 Z505 106),Z3733,(R (R Z7376 u64 64) u128 128),(R u106 Z505 106)⟩,⟨Z1355,(R Z4790 u72 72),Z1355,Z1355⟩,⟨Z1966,Z5716,Z1966,Z1966⟩,⟨(R Z2812 u39 39),Z6732,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z901,(R Z3994 u72 72),(R (R Z7587 u64 64) u128 128),Z901⟩,⟨(R (R Z1462 u76 76) u124 124),Z5084,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R (R u106 Z2188 106) u110 110),Z6032,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨Z2979,Z6860,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3328,(R (R Z7067 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1065,Z4371,Z7742,Z1065⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5388,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z6398 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z291,Z3564,Z7266,Z291⟩,⟨Z1228,Z4586,Z1228,Z1228⟩,⟨Z1849,Z5583,Z1849,Z1849⟩,⟨(R u113 Z2714 113),Z6576,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3801,(R Z7501 u24 24),(R Z562 u76 76)⟩,⟨Z1385,(R Z4816 u72 72),Z1385,Z1385⟩,⟨(R u103 Z2022 103),Z5778,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2833 103),Z6769,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z936,(R Z4034 u72 72),(R Z7641 u24 24),Z936⟩,⟨(R u93 Z1488 93),Z5111,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2225,Z6076,Z2225,Z2225⟩,⟨Z3012,Z6887,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3393,(R Z7116 u24 24),(R u65 Z116 65)⟩,⟨(R Z1121 u24 24),Z4430,Z7769,(R Z1121 u24 24)⟩,⟨Z1751,Z5441,Z1751,Z1751⟩,⟨(R u49 Z2576 49),(R (R Z6446 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3620,Z7314,(R u103 Z342 103)⟩,⟨(R u29 Z1255 29),Z4678,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1865,Z5619,Z1865,Z1865⟩,⟨Z2755,(R (R Z6628 u64 64) u128 128),Z2755,Z2755⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z3854,(R (R Z7521 u64 64) u128 128),(R (R u12 Z591 12) u16 16)⟩,⟨Z1407,(R Z4843 u72 72),Z1407,Z1407⟩,⟨(R u112 (R u103 Z2058 103) 112),Z5958,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨Z2876,Z6813,Z2876,Z2876⟩⟩,⟨⟨Z986,Z4151,(R Z7665 u24 24),Z986⟩,⟨(R u29 Z1504 29),Z5153,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u112 Z2273 112),Z6172,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u60 Z3054 60),Z6923,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 (R u93 Z3151 93) 109),(R Z6980 u24 24),(R u65 Z23 65)⟩,⟨Z1019,Z4273,(R (R Z7696 u64 64) u128 128),Z1019⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5331,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6238,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩⟩,⟨⟨(R Z190 u72 72),Z3465,Z7182,(R Z190 u72 72)⟩,⟨Z1160,Z4506,Z7806,Z1160⟩,⟨Z1819,Z5498,Z1819,Z1819⟩,⟨Z2626,Z6498,Z2626,Z2626⟩⟩,⟨⟨Z459,Z3677,Z7351,Z459⟩,⟨Z1328,(R Z4758 u72 72),Z1328,Z1328⟩,⟨Z1945,Z5676,Z1945,Z1945⟩,⟨Z2783,(R (R Z6700 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z3883,Z7555,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u12 Z1427 12),(R Z4892 u72 72),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u106 Z2166 106),Z6006,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u113 Z2934 113),Z6845,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3258 u111 111) u128 128),(R (R Z7036 u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1035,Z4322,(R (R Z7717 u64 64) u128 128),Z1035⟩,⟨(R (R Z1627 u16 16) u24 24),Z5359,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2515 113),Z6288,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z261,Z3519,(R Z7235 u24 24),Z261⟩,⟨Z1187,Z4551,(R (R Z7841 u64 64) u128 128),Z1187⟩,⟨Z1835,Z5545,Z1835,Z1835⟩,⟨Z2673,Z6536,Z2673,Z2673⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z3741,(R (R Z7387 u64 64) u128 128),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1359,(R Z4798 u72 72),Z1359,Z1359⟩,⟨(R Z1974 u110 110),Z5739,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2818,Z6737,Z2818,Z2818⟩⟩,⟨⟨Z907,(R Z4003 u72 72),(R (R Z7617 u64 64) u128 128),Z907⟩,⟨(R u29 Z1468 29),Z5090,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2199,Z6048,Z2199,Z2199⟩,⟨(R u106 Z2991 106),Z6864,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨Z88,Z3339,Z7085,Z88⟩,⟨(R u93 Z1082 93),Z4386,Z7748,(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5407,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),Z6406,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3574,(R (R Z7277 u64 64) u128 128),(R Z295 u72 72)⟩,⟨Z1234,Z4598,Z1234,Z1234⟩,⟨Z1853,Z5589,Z1853,Z1853⟩,⟨Z2736,Z6592,Z2736,Z2736⟩⟩,⟨⟨(R u12 Z569 12),Z3820,(R Z7506 u24 24),(R u12 Z569 12)⟩,⟨Z1392,(R Z4824 u72 72),Z1392,Z1392⟩,⟨(R (R u103 Z2028 103) u111 111),Z5803,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2843,Z6773,Z2843,Z2843⟩⟩,⟨⟨Z959,(R Z4043 u72 72),(R Z7645 u24 24),Z959⟩,⟨(R u93 Z1492 93),Z5118,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2236 u111 111),Z6092,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3038,Z6893,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3412,(R (R Z7127 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1128,Z4448,Z7774,Z1128⟩,⟨Z1761,Z5450,Z1761,Z1761⟩,⟨(R u49 Z2586 49),(R Z6456 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z357,Z3639,(R (R Z7319 u64 64) u128 128),Z357⟩,⟨(R u93 Z1281 93),Z4687,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1869,Z5639,Z1869,Z1869⟩,⟨Z2764,Z6640,Z2764,Z2764⟩⟩,⟨⟨Z671,Z3860,Z7528,Z671⟩,⟨Z1411,(R Z4849 u72 72),Z1411,Z1411⟩,⟨(R u112 (R u103 Z2064 103) 112),Z5966,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨Z2885,(R Z6819 u24 24),Z2885,Z2885⟩⟩,⟨⟨Z992,Z4156,(R Z7673 u24 24),Z992⟩,⟨(R u29 Z1508 29),Z5161,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2299 45),Z6184,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3061 60),(R Z6947 u24 24),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3181 u64 64),Z6985,(R u65 Z27 65)⟩,⟨Z1023,Z4278,Z7702,Z1023⟩,⟨(R u29 Z1566 29),Z5339,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2490 49),(R Z6248 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3491,Z7205,(R u1 Z195 1)⟩,⟨(R Z1170 u24 24),Z4515,(R (R Z7811 u64 64) u128 128),(R Z1170 u24 24)⟩,⟨Z1823,Z5511,Z1823,Z1823⟩,⟨(R u60 Z2642 60),Z6506,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z476,Z3691,Z7356,Z476⟩,⟨Z1335,(R Z4766 u72 72),Z1335,Z1335⟩,⟨Z1949,Z5696,Z1949,Z1949⟩,⟨Z2787,(R (R Z6712 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z3978 u72 72),(R Z7567 u24 24),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u60 Z1431 60),(R Z4903 u72 72),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u106 Z2176 106),Z6016,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u60 Z2947 60),Z6849,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3317,Z7055,(R u1 Z44 1)⟩,⟨Z1039,Z4345,(R (R Z7731 u64 64) u128 128),Z1039⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5369,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2519 113),Z6350,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z266,Z3531,Z7242,Z266⟩,⟨Z1193,Z4566,(R (R Z7848 u64 64) u128 128),Z1193⟩,⟨Z1839,Z5553,Z1839,Z1839⟩,⟨(R Z2678 u124 124),Z6548,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u15 Z525 15),Z3767,(R Z7489 u24 24),(R u15 Z525 15)⟩,⟨Z1369,(R Z4802 u72 72),Z1369,Z1369⟩,⟨(R u103 Z2006 103),Z5749,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2822,Z6753,Z2822,Z2822⟩⟩,⟨⟨Z924,(R Z4011 u72 72),(R (R Z7626 u64 64) u128 128),Z924⟩,⟨(R u29 Z1473 29),Z5096,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2212,Z6060,Z2212,Z2212⟩,⟨(R u60 Z3000 60),Z6871,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3357,Z7092,(R u1 Z92 1)⟩,⟨Z1101,Z4406,Z7754,Z1101⟩,⟨Z1712,Z5422,Z1712,Z1712⟩,⟨(R u113 Z2552 113),Z6422,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,Z3596,(R (R Z7291 u64 64) u128 128),Z300⟩,⟨Z1242,Z4608,Z1242,Z1242⟩,⟨Z1857,Z5602,Z1857,Z1857⟩,⟨Z2746,Z6604,Z2746,Z2746⟩⟩,⟨⟨(R u12 Z579 12),Z3825,Z7512,(R u12 Z579 12)⟩,⟨Z1396,(R Z4829 u72 72),Z1396,Z1396⟩,⟨Z2043,Z5813,Z2043,Z2043⟩,⟨(R Z2863 u24 24),Z6795,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z968,Z4126,(R Z7653 u24 24),Z968⟩,⟨(R u93 Z1496 93),Z5129,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2241 u111 111),Z6120,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3044,Z6903,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3434,Z7147,(R u65 Z130 65)⟩,⟨Z1134,Z4466,(R (R Z7781 u64 64) u128 128),Z1134⟩,⟨(R Z1788 u39 39),Z5460,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2590 49),(R Z6464 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3645,(R Z7332 u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1293 93),Z4714,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1894 u39 39),Z5649,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2771,(R (R Z6652 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z3866,Z7533,(R (R Z695 u13 13) u16 16)⟩,⟨Z1415,(R Z4857 u72 72),Z1415,Z1415⟩,⟨(R u112 Z2073 112),Z5978,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2890 u128 128),(R (R (R Z6828 u24 24) u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z999,Z4175,(R (R (R Z7681 u24 24) u64 64) u128 128),Z999⟩,⟨(R u93 Z1528 93),Z5181,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2304 45),Z6192,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u60 Z3068 60),Z6952,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R u60 Z3078 60) u64 64),(R (R Z6958 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R Z1010 u24 24),Z4187,Z7688,(R Z1010 u24 24)⟩,⟨(R u93 Z1533 93),Z5314,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2325 109),Z6210,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u12 Z159 12),Z3455,(R (R Z7166 u64 64) u128 128),(R u12 Z159 12)⟩,⟨Z1142,Z4475,(R (R Z7795 u64 64) u128 128),Z1142⟩,⟨(R u103 Z1798 103),Z5472,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2605 113),(R Z6476 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3654,(R Z7341 u24 24),(R u1 Z415 1)⟩,⟨Z1315,Z4731,Z1315,Z1315⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5659,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2776,(R (R Z6670 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u15 Z742 15),Z3876,(R (R Z7545 u64 64) u128 128),(R u15 Z742 15)⟩,⟨(R u60 Z1420 60),(R Z4866 u72 72),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5992,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u49 Z2907 49),Z6833,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3208 u110 110) u128 128),(R (R Z7008 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1028,Z4298,Z7707,Z1028⟩,⟨(R u93 Z1581 93),Z5348,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),Z6264,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3501,(R (R Z7214 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1178,Z4530,(R (R Z7826 u64 64) u128 128),Z1178⟩,⟨Z1828,Z5526,Z1828,Z1828⟩,⟨(R u60 Z2648 60),Z6518,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z502,Z3721,Z7371,Z502⟩,⟨Z1349,(R Z4787 u72 72),Z1349,Z1349⟩,⟨Z1957,Z5711,Z1957,Z1957⟩,⟨Z2796,Z6725,Z2796,Z2796⟩⟩,⟨⟨Z883,(R Z3991 u72 72),Z7580,Z883⟩,⟨Z1444,Z5078,Z1444,Z1444⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z6026 u64 64) u128 128),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z2964,Z6856,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3323,Z7060,(R u65 Z65 65)⟩,⟨(R u29 Z1050 29),Z4366,Z7739,(R u29 Z1050 29)⟩,⟨(R u80 Z1646 80),Z5381,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2525 49),Z6374,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z282,Z3560,Z7257,Z282⟩,⟨Z1198,Z4581,Z1198,Z1198⟩,⟨Z1846,Z5575,Z1846,Z1846⟩,⟨Z2705,(R (R Z6568 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3793,Z7495,(R (R Z559 u76 76) u79 79)⟩,⟨Z1381,(R Z4811 u72 72),Z1381,Z1381⟩,⟨(R u103 Z2015 103),Z5760,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2830 103),(R (R Z6763 u64 64) u128 128),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z932,(R Z4025 u72 72),(R Z7637 u24 24),Z932⟩,⟨(R u93 Z1485 93),Z5105,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2219,Z6070,Z2219,Z2219⟩,⟨(R u60 Z3006 60),(R (R Z6882 u64 64) u128 128),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3384,(R Z7107 u24 24),(R u1 Z103 1)⟩,⟨(R Z1117 u24 24),Z4422,(R (R Z7765 u64 64) u128 128),(R Z1117 u24 24)⟩,⟨(R Z1737 u42 42),Z5433,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2557 113),Z6436,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3617,Z7310,(R u15 Z314 15)⟩,⟨(R Z1252 u72 72),Z4619,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z1862,Z5613,Z1862,Z1862⟩,⟨Z2752,Z6620,Z2752,Z2752⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3832,Z7518,(R (R u12 Z587 12) u16 16)⟩,⟨Z1404,(R Z4838 u72 72),Z1404,Z1404⟩,⟨(R Z2053 u39 39),Z5871,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2870,Z6807,Z2870,Z2870⟩⟩,⟨⟨Z981,Z4142,(R Z7662 u24 24),Z981⟩,⟨(R u29 Z1501 29),Z5147,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6152,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R Z3049 u124 124),(R Z6920 u24 24),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 (R u93 Z3141 93) 109),(R Z6974 u24 24),(R u65 Z20 65)⟩,⟨Z1016,Z4262,Z7692,Z1016⟩,⟨Z1553,Z5321,Z1553,Z1553⟩,⟨(R u45 Z2338 45),Z6228,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z183,Z3462,Z7179,Z183⟩,⟨Z1146,Z4491,(R (R Z7802 u64 64) u128 128),Z1146⟩,⟨(R u103 Z1810 103),Z5480,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2615 113),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3672,Z7345,(R u65 Z446 65)⟩,⟨Z1322,(R Z4754 u72 72),Z1322,Z1322⟩,⟨Z1937,Z5670,Z1937,Z1937⟩,⟨Z2780,(R (R Z6686 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z3880,Z7550,(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨Z1424,(R Z4874 u72 72),Z1424,Z1424⟩,⟨(R u109 Z2128 109),Z6000,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2927 113),Z6841,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3234 u64 64),(R (R Z7021 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1032,Z4312,Z7712,Z1032⟩,⟨(R u93 Z1594 93),Z5353,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2512 113),Z6278,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z250,Z3508,(R Z7230 u24 24),Z250⟩,⟨Z1182,Z4546,Z7833,Z1182⟩,⟨Z1832,Z5536,Z1832,Z1832⟩,⟨Z2664,(R (R Z6530 u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨(R Z506 u76 76),Z3735,Z7377,(R Z506 u76 76)⟩,⟨Z1356,(R Z4793 u72 72),Z1356,Z1356⟩,⟨Z1969,Z5719,Z1969,Z1969⟩,⟨Z2815,Z6734,Z2815,Z2815⟩⟩,⟨⟨Z902,(R Z3998 u72 72),(R (R Z7596 u64 64) u128 128),Z902⟩,⟨(R (R Z1463 u76 76) u124 124),Z5087,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2189,Z6036,Z2189,Z2189⟩,⟨(R u106 Z2982 106),Z6861,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3333,Z7082,(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),Z4374,Z7743,(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5389,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z6400 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z292,Z3566,Z7267,Z292⟩,⟨Z1229,Z4587,Z1229,Z1229⟩,⟨Z1850,Z5586,Z1850,Z1850⟩,⟨(R u113 Z2720 113),Z6580,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z3810,(R Z7502 u24 24),(R (R Z563 u76 76) u79 79)⟩,⟨Z1388,(R Z4817 u72 72),Z1388,Z1388⟩,⟨(R (R u103 Z2024 103) u111 111),Z5784,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2835,Z6770,Z2835,Z2835⟩⟩,⟨⟨Z941,(R Z4035 u72 72),(R (R (R Z7642 u24 24) u64 64) u128 128),Z941⟩,⟨(R u93 Z1489 93),Z5113,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2229,Z6078,Z2229,Z2229⟩,⟨Z3018,Z6888,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3395,(R (R (R Z7117 u24 24) u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1122,Z4432,Z7770,Z1122⟩,⟨(R u106 Z1752 106),Z5444,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2577 49),(R (R Z6448 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3632,Z7315,(R u103 Z345 103)⟩,⟨(R u29 Z1261 29),Z4679,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1866,Z5621,Z1866,Z1866⟩,⟨Z2757,Z6630,Z2757,Z2757⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3855,Z7522,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1408,(R Z4845 u72 72),Z1408,Z1408⟩,⟨(R u103 Z2059 103),Z5960,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2878,Z6814,Z2878,Z2878⟩⟩,⟨⟨Z988,Z4152,(R (R (R Z7666 u24 24) u64 64) u128 128),Z988⟩,⟨(R u29 Z1505 29),Z5155,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6178,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u60 Z3055 60),Z6924,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3158,(R (R (R Z6981 u24 24) u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1020,Z4274,Z7697,Z1020⟩,⟨(R u29 Z1557 29),Z5334,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6242,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩⟩,⟨⟨(R Z191 u76 76),Z3467,(R (R Z7187 u64 64) u128 128),(R Z191 u76 76)⟩,⟨Z1164,Z4510,(R (R Z7807 u64 64) u128 128),Z1164⟩,⟨Z1820,Z5504,Z1820,Z1820⟩,⟨Z2628,Z6500,Z2628,Z2628⟩⟩,⟨⟨(R u12 Z460 12),Z3679,(R (R Z7352 u64 64) u128 128),(R u12 Z460 12)⟩,⟨Z1329,(R Z4759 u72 72),Z1329,Z1329⟩,⟨Z1946,Z5678,Z1946,Z1946⟩,⟨Z2784,Z6704,Z2784,Z2784⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3884,(R (R Z7556 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u60 Z1428 60),(R Z4893 u72 72),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u106 Z2170 106),Z6008,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2939 113),Z6846,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3259 u128 128),Z7039,(R u1 Z41 1)⟩,⟨Z1036,Z4326,(R (R Z7722 u64 64) u128 128),Z1036⟩,⟨(R (R Z1628 u24 24) u64 64),Z5362,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z6290 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z262,Z3524,(R (R (R Z7237 u24 24) u64 64) u128 128),Z262⟩,⟨Z1190,Z4555,(R (R Z7842 u64 64) u128 128),Z1190⟩,⟨Z1836,Z5547,Z1836,Z1836⟩,⟨(R Z2675 u124 124),Z6538,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3756,(R (R Z7394 u64 64) u128 128),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1360,(R Z4799 u72 72),Z1360,Z1360⟩,⟨(R Z1975 u110 110),Z5741,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u103 Z2819 103),Z6742,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z920,(R Z4006 u72 72),Z7618,Z920⟩,⟨(R u29 Z1469 29),Z5091,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2209,Z6052,Z2209,Z2209⟩,⟨(R u106 Z2992 106),Z6866,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3341,Z7086,(R u1 Z89 1)⟩,⟨(R u93 Z1083 93),Z4397,Z7749,(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5413,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),Z6408,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3575,Z7278,(R Z296 u72 72)⟩,⟨Z1236,Z4599,Z1236,Z1236⟩,⟨Z1854,Z5592,Z1854,Z1854⟩,⟨Z2737,Z6596,Z2737,Z2737⟩⟩,⟨⟨(R u12 Z573 12),Z3821,(R Z7509 u24 24),(R u12 Z573 12)⟩,⟨Z1393,(R Z4825 u72 72),Z1393,Z1393⟩,⟨(R (R u103 Z2029 103) u111 111),Z5805,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2846,(R (R Z6778 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z960,(R Z4044 u72 72),(R Z7646 u24 24),Z960⟩,⟨(R u93 Z1493 93),Z5121,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2237 u111 111),Z6096,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3041,Z6895,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3417,Z7129,(R u65 Z127 65)⟩,⟨Z1131,Z4453,(R (R Z7775 u64 64) u128 128),Z1131⟩,⟨Z1765,Z5454,Z1765,Z1765⟩,⟨(R u49 Z2587 49),(R Z6458 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z360,Z3641,(R Z7320 u24 24),Z360⟩,⟨(R u93 Z1286 93),Z4688,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1870,Z5641,Z1870,Z1870⟩,⟨Z2768,Z6644,Z2768,Z2768⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z3861,Z7529,(R (R Z692 u13 13) u16 16)⟩,⟨Z1412,(R Z4850 u72 72),Z1412,Z1412⟩,⟨(R u112 Z2067 112),Z5968,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2887 u128 128),(R Z6821 u24 24),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z993,Z4165,(R Z7674 u24 24),Z993⟩,⟨(R u29 Z1509 29),Z5163,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2300 45),(R Z6186 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u60 Z3062 60),Z6948,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3182 u64 64),Z6987,(R u65 Z28 65)⟩,⟨Z1024,Z4280,Z7703,Z1024⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5340,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2491 49),Z6250,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3495,Z7206,(R u1 Z206 1)⟩,⟨(R Z1171 u24 24),Z4516,(R (R Z7817 u64 64) u128 128),(R Z1171 u24 24)⟩,⟨Z1824,Z5512,Z1824,Z1824⟩,⟨(R u60 Z2643 60),Z6508,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R Z484 u42 42),Z3703,(R (R Z7361 u64 64) u128 128),(R Z484 u42 42)⟩,⟨Z1337,(R Z4767 u72 72),Z1337,Z1337⟩,⟨Z1950,Z5697,Z1950,Z1950⟩,⟨Z2789,Z6713,Z2789,Z2789⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z3979 u72 72),(R Z7570 u24 24),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5073,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u106 Z2177 106),Z6018,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u60 Z2950 60),Z6850,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3318,(R Z7056 u24 24),(R u1 Z45 1)⟩,⟨Z1040,Z4346,Z7733,Z1040⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5373,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),Z6352,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z267,Z3536,(R (R Z7247 u64 64) u128 128),Z267⟩,⟨Z1194,Z4567,(R (R Z7851 u64 64) u128 128),Z1194⟩,⟨Z1840,Z5555,Z1840,Z1840⟩,⟨(R Z2679 u124 124),Z6552,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u15 Z530 15),Z3769,Z7490,(R u15 Z530 15)⟩,⟨Z1370,(R Z4803 u72 72),Z1370,Z1370⟩,⟨(R u103 Z2007 103),Z5752,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2823 103),Z6755,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z926,(R Z4012 u72 72),(R Z7633 u24 24),Z926⟩,⟨(R u29 Z1474 29),Z5098,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2213,Z6062,Z2213,Z2213⟩,⟨(R u60 Z3002 60),Z6872,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3359,Z7093,(R u1 Z99 1)⟩,⟨Z1102,Z4414,Z7757,Z1102⟩,⟨(R Z1733 u42 42),Z5425,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2553 113),Z6424,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3613,(R (R Z7292 u64 64) u128 128),(R u15 Z302 15)⟩,⟨Z1245,Z4614,Z1245,Z1245⟩,⟨Z1858,Z5604,Z1858,Z1858⟩,⟨Z2748,Z6606,Z2748,Z2748⟩⟩,⟨⟨(R u12 Z580 12),Z3826,Z7513,(R u12 Z580 12)⟩,⟨Z1400,(R Z4832 u72 72),Z1400,Z1400⟩,⟨Z2046,Z5816,Z2046,Z2046⟩,⟨(R (R Z2864 u24 24) u64 64),Z6800,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z969,Z4130,(R Z7654 u24 24),Z969⟩,⟨(R u93 Z1497 93),Z5132,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2242,(R Z6122 u24 24),Z2242,Z2242⟩,⟨Z3045,(R Z6905 u24 24),Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z141,Z3437,Z7150,Z141⟩,⟨Z1135,Z4468,Z7784,Z1135⟩,⟨Z1789,Z5464,Z1789,Z1789⟩,⟨(R u49 Z2591 49),(R Z6466 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3649,(R Z7333 u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1299 93),Z4715,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5652,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2772,Z6656,Z2772,Z2772⟩⟩,⟨⟨(R u80 Z708 80),Z3868,Z7534,(R u80 Z708 80)⟩,⟨(R u12 Z1416 12),(R Z4858 u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2083,Z5980,Z2083,Z2083⟩,⟨(R Z2891 u128 128),Z6829,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z1003,Z4182,(R Z7683 u24 24),Z1003⟩,⟨(R u93 Z1529 93),Z5182,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6196,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u60 Z3072 60),Z6953,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u45 (R u29 Z3115 29) 45),(R Z6959 u24 24),(R u1 Z12 1)⟩,⟨(R Z1011 u24 24),Z4188,Z7689,(R Z1011 u24 24)⟩,⟨(R u93 Z1534 93),Z5315,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2326 109),Z6212,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u12 Z161 12),Z3456,(R (R Z7172 u64 64) u128 128),(R u12 Z161 12)⟩,⟨Z1143,Z4476,(R (R Z7796 u64 64) u128 128),Z1143⟩,⟨Z1799,Z5475,Z1799,Z1799⟩,⟨(R u113 Z2612 113),(R Z6480 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3656,(R (R (R Z7342 u24 24) u64 64) u128 128),(R u1 Z420 1)⟩,⟨Z1316,Z4732,Z1316,Z1316⟩,⟨Z1924,Z5663,Z1924,Z1924⟩,⟨Z2777,(R (R Z6672 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z3877,Z7546,(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u12 Z1421 12),(R Z4867 u72 72),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5994,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u49 Z2908 49),(R (R Z6838 u64 64) u128 128),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3209 u110 110),Z7010,(R u65 Z34 65)⟩,⟨Z1029,Z4306,Z7708,Z1029⟩,⟨(R u93 Z1583 93),Z5350,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2509 113),Z6270,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3503,Z7221,(R u65 Z233 65)⟩,⟨Z1179,Z4531,(R (R Z7829 u64 64) u128 128),Z1179⟩,⟨Z1829,Z5528,Z1829,Z1829⟩,⟨Z2651,Z6520,Z2651,Z2651⟩⟩,⟨⟨(R u106 Z503 106),Z3722,Z7372,(R u106 Z503 106)⟩,⟨Z1353,(R Z4788 u72 72),Z1353,Z1353⟩,⟨Z1962,Z5713,Z1962,Z1962⟩,⟨Z2802,Z6726,Z2802,Z2802⟩⟩,⟨⟨Z894,(R Z3992 u72 72),Z7582,Z894⟩,⟨Z1450,Z5079,Z1450,Z1450⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z6028 u64 64) u128 128),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R Z2971 u42 42),Z6857,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3325,Z7061,(R u65 Z66 65)⟩,⟨(R u29 Z1051 29),Z4367,(R (R Z7740 u64 64) u128 128),(R u29 Z1051 29)⟩,⟨(R u80 Z1649 80),Z5384,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2526 49),Z6378,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z283,Z3561,Z7259,Z283⟩,⟨Z1199,Z4583,Z1199,Z1199⟩,⟨Z1847,Z5576,Z1847,Z1847⟩,⟨(R u113 Z2708 113),Z6572,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3794,Z7496,(R (R Z560 u76 76) u79 79)⟩,⟨Z1383,(R Z4812 u72 72),Z1383,Z1383⟩,⟨(R u103 Z2016 103),Z5775,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2831,Z6766,Z2831,Z2831⟩⟩,⟨⟨Z933,(R Z4026 u72 72),(R Z7638 u24 24),Z933⟩,⟨(R u93 Z1486 93),Z5106,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2223,Z6072,Z2223,Z2223⟩,⟨(R u60 Z3009 60),(R (R Z6883 u64 64) u128 128),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3385,(R Z7110 u24 24),(R u1 Z104 1)⟩,⟨(R Z1118 u24 24),Z4426,(R (R Z7767 u64 64) u128 128),(R Z1118 u24 24)⟩,⟨(R u106 Z1749 106),Z5434,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2558 113),Z6440,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3618,Z7311,(R u15 Z317 15)⟩,⟨(R Z1253 u72 72),Z4620,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z1863,Z5615,Z1863,Z1863⟩,⟨Z2753,Z6624,Z2753,Z2753⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z3842,Z7519,(R (R u12 Z588 12) u16 16)⟩,⟨Z1405,(R Z4839 u72 72),Z1405,Z1405⟩,⟨(R Z2056 u48 48),Z5954,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2872,Z6809,Z2872,Z2872⟩⟩,⟨⟨Z983,Z4146,(R Z7663 u24 24),Z983⟩,⟨(R u29 Z1502 29),Z5148,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u112 (R u106 Z2269 106) 112),(R (R Z6166 u64 64) u128 128),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R Z3050 u124 124),Z6921,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 (R u93 Z3147 93) 109),(R Z6975 u24 24),(R u65 Z21 65)⟩,⟨Z1017,Z4266,Z7694,Z1017⟩,⟨(R u29 Z1554 29),Z5326,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2339 45),(R (R Z6230 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3463,Z7180,(R (R Z188 u72 72) u76 76)⟩,⟨Z1147,Z4492,Z7803,Z1147⟩,⟨Z1815,Z5495,Z1815,Z1815⟩,⟨(R u113 Z2616 113),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3674,Z7346,(R u65 Z452 65)⟩,⟨Z1323,(R Z4756 u72 72),Z1323,Z1323⟩,⟨Z1940,Z5671,Z1940,Z1940⟩,⟨Z2781,(R (R Z6688 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z3881,(R (R Z7551 u64 64) u128 128),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u12 Z1425 12),(R Z4875 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u106 Z2164 106),Z6002,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u113 Z2928 113),Z6842,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3235 u64 64),(R (R Z7026 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1033,Z4314,Z7715,Z1033⟩,⟨(R Z1604 u79 79),Z5354,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2513 113),Z6284,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z251,Z3510,(R Z7231 u24 24),Z251⟩,⟨Z1183,Z4548,Z7834,Z1183⟩,⟨Z1833,Z5538,Z1833,Z1833⟩,⟨Z2667,(R (R Z6531 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨Z512,Z3737,Z7381,Z512⟩,⟨Z1357,(R Z4795 u72 72),Z1357,Z1357⟩,⟨(R Z1971 u110 110),Z5721,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u103 Z2816 103),Z6735,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z905,(R Z3999 u72 72),Z7607,Z905⟩,⟨(R (R Z1464 u76 76) u124 124),Z5088,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2197,Z6038,Z2197,Z2197⟩,⟨(R u106 Z2989 106),(R (R Z6862 u64 64) u128 128),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3335,(R Z7083 u24 24),(R u65 Z70 65)⟩,⟨(R u93 Z1076 93),Z4378,Z7746,(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5404,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6402 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z293,Z3569,(R (R Z7271 u64 64) u128 128),Z293⟩,⟨Z1231,Z4588,Z1231,Z1231⟩,⟨Z1851,Z5587,Z1851,Z1851⟩,⟨Z2731,Z6584,Z2731,Z2731⟩⟩,⟨⟨(R u12 Z567 12),Z3813,(R Z7503 u24 24),(R u12 Z567 12)⟩,⟨Z1390,(R Z4820 u72 72),Z1390,Z1390⟩,⟨(R (R u103 Z2025 103) u111 111),Z5785,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2840,Z6771,Z2840,Z2840⟩⟩,⟨⟨Z954,(R Z4036 u72 72),(R Z7643 u24 24),Z954⟩,⟨(R u93 Z1490 93),Z5114,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2230,Z6080,Z2230,Z2230⟩,⟨Z3025,(R Z6889 u24 24),Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3397,Z7122,(R u65 Z118 65)⟩,⟨Z1124,Z4434,Z7771,Z1124⟩,⟨(R u106 Z1755 106),Z5445,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2578 49),(R Z6450 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3633,Z7316,(R (R Z347 u72 72) u79 79)⟩,⟨(R u29 Z1267 29),Z4685,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1867,Z5623,Z1867,Z1867⟩,⟨Z2762,Z6632,Z2762,Z2762⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3858,Z7524,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1409,(R Z4847 u72 72),Z1409,Z1409⟩,⟨(R u112 (R u103 Z2061 103) 112),Z5962,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨Z2879,(R (R Z6817 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z989,Z4154,(R Z7667 u24 24),Z989⟩,⟨(R u29 Z1506 29),Z5156,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2297 45),Z6180,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3056 60),(R (R Z6931 u64 64) u128 128),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3179 u64 64),Z6982,(R u65 Z25 65)⟩,⟨Z1021,Z4276,Z7698,Z1021⟩,⟨(R u29 Z1564 29),Z5336,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u112 (R u80 Z2479 80) 112),Z6244,(R u112 (R u80 Z2479 80) 112),(R u112 (R u80 Z2479 80) 112)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3488,Z7202,(R (R Z192 u72 72) u76 76)⟩,⟨Z1167,Z4512,Z7808,Z1167⟩,⟨Z1821,Z5505,Z1821,Z1821⟩,⟨(R u60 Z2633 60),Z6502,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z465,Z3689,Z7353,Z465⟩,⟨Z1330,(R Z4762 u72 72),Z1330,Z1330⟩,⟨Z1947,Z5679,Z1947,Z1947⟩,⟨Z2785,(R (R Z6706 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3885,(R (R Z7560 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z4899 u72 72),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u106 Z2171 106),Z6012,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2942,(R (R Z6847 u64 64) u128 128),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3260 u111 111) u128 128),(R Z7041 u24 24),(R u1 Z42 1)⟩,⟨Z1037,Z4332,(R (R Z7726 u64 64) u128 128),Z1037⟩,⟨(R (R Z1629 u16 16) u64 64),Z5363,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z6291 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z263,Z3527,Z7240,Z263⟩,⟨Z1191,Z4556,(R (R Z7845 u64 64) u128 128),Z1191⟩,⟨Z1837,Z5549,Z1837,Z1837⟩,⟨(R Z2676 u124 124),Z6540,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3763,(R (R Z7396 u64 64) u128 128),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1362,(R Z4800 u72 72),Z1362,Z1362⟩,⟨(R Z1976 u110 110),Z5742,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2820,(R (R Z6747 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨Z921,(R Z4007 u72 72),Z7619,Z921⟩,⟨(R u29 Z1470 29),Z5092,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2210,(R Z6056 u24 24),Z2210,Z2210⟩,⟨(R Z2994 u124 124),(R (R Z6868 u64 64) u128 128),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3351,Z7088,(R u1 Z90 1)⟩,⟨Z1091,Z4398,Z7751,Z1091⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5418,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),Z6412,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3589,Z7280,(R Z297 u72 72)⟩,⟨Z1238,Z4606,Z1238,Z1238⟩,⟨Z1855,Z5594,Z1855,Z1855⟩,⟨Z2742,(R (R Z6598 u64 64) u128 128),Z2742,Z2742⟩⟩,⟨⟨(R u12 Z574 12),Z3823,(R Z7510 u24 24),(R u12 Z574 12)⟩,⟨Z1394,(R Z4827 u72 72),Z1394,Z1394⟩,⟨Z2030,Z5806,Z2030,Z2030⟩,⟨Z2852,Z6793,Z2852,Z2852⟩⟩,⟨⟨Z962,(R Z4046 u72 72),(R (R (R Z7651 u24 24) u64 64) u128 128),Z962⟩,⟨(R u93 Z1494 93),Z5123,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2238 u111 111),(R (R Z6098 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3042,Z6897,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3432,(R (R Z7136 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1132,Z4454,Z7776,Z1132⟩,⟨(R Z1786 u39 39),Z5455,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2588 49),(R Z6460 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z366,Z3642,Z7323,Z366⟩,⟨(R u93 Z1287 93),Z4690,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1871,Z5642,Z1871,Z1871⟩,⟨Z2769,Z6648,Z2769,Z2769⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z3862,(R (R Z7530 u64 64) u128 128),(R (R Z693 u13 13) u16 16)⟩,⟨Z1413,(R Z4853 u72 72),Z1413,Z1413⟩,⟨Z2068,Z5974,Z2068,Z2068⟩,⟨(R Z2888 u128 128),(R Z6822 u24 24),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z997,Z4166,(R (R (R Z7677 u24 24) u64 64) u128 128),Z997⟩,⟨(R u29 Z1510 29),Z5164,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2302 45),(R Z6188 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3066 60),Z6949,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3183,Z6990,(R u65 Z29 65)⟩,⟨Z1025,Z4290,(R (R Z7704 u64 64) u128 128),Z1025⟩,⟨(R u29 Z1568 29),Z5341,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2505 49),Z6252,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3496,Z7208,(R u65 Z221 65)⟩,⟨(R Z1172 u24 24),Z4518,Z7818,(R Z1172 u24 24)⟩,⟨Z1825,Z5515,Z1825,Z1825⟩,⟨(R u60 Z2645 60),Z6510,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z491,Z3716,Z7362,Z491⟩,⟨Z1344,(R Z4784 u72 72),Z1344,Z1344⟩,⟨Z1951,Z5703,Z1951,Z1951⟩,⟨Z2791,(R Z6719 u24 24),Z2791,Z2791⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z3980 u72 72),(R Z7572 u24 24),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5074,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u106 Z2178 106),Z6020,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2953,Z6853,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3319,Z7057,(R u65 Z62 65)⟩,⟨Z1041,Z4347,Z7734,Z1041⟩,⟨(R u80 Z1638 80),Z5376,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2522,(R Z6356 u24 24),Z2522,Z2522⟩⟩,⟨⟨Z269,Z3540,Z7248,Z269⟩,⟨Z1195,Z4568,Z1195,Z1195⟩,⟨Z1843,Z5557,Z1843,Z1843⟩,⟨(R Z2680 u124 124),Z6560,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u15 Z531 15),Z3771,Z7491,(R u15 Z531 15)⟩,⟨Z1374,(R Z4804 u72 72),Z1374,Z1374⟩,⟨(R u103 Z2009 103),Z5755,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2827 103),Z6756,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z927,(R Z4014 u72 72),(R Z7634 u24 24),Z927⟩,⟨(R u29 Z1477 29),Z5100,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2214,Z6064,Z2214,Z2214⟩,⟨(R u60 Z3003 60),(R (R Z6873 u64 64) u128 128),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3372,(R (R Z7094 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1105,Z4415,(R (R Z7758 u64 64) u128 128),Z1105⟩,⟨(R Z1734 u42 42),Z5427,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2554 113),Z6426,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z303,Z3614,Z7307,Z303⟩,⟨(R Z1248 u72 72),Z4615,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1859,Z5607,Z1859,Z1859⟩,⟨Z2749,Z6608,Z2749,Z2749⟩⟩,⟨⟨(R u12 Z581 12),Z3827,Z7515,(R u12 Z581 12)⟩,⟨Z1401,(R Z4834 u72 72),Z1401,Z1401⟩,⟨Z2049,Z5858,Z2049,Z2049⟩,⟨(R (R Z2865 u24 24) u64 64),Z6801,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z971,Z4132,(R (R (R Z7659 u24 24) u64 64) u128 128),Z971⟩,⟨(R u93 Z1498 93),Z5134,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u60 Z2250 60),(R Z6123 u24 24),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3046 u124 124),Z6906,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3451,(R (R Z7157 u64 64) u128 128),(R u12 Z146 12)⟩,⟨Z1137,Z4470,(R (R Z7786 u64 64) u128 128),Z1137⟩,⟨(R Z1791 u39 39),Z5467,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2602 113),(R Z6468 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3651,(R Z7335 u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1304,Z4718,Z1304,Z1304⟩,⟨(R u109 Z1905 109),Z5653,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2773,Z6660,Z2773,Z2773⟩⟩,⟨⟨(R u80 Z709 80),Z3873,Z7535,(R u80 Z709 80)⟩,⟨(R u60 Z1417 60),(R Z4859 u72 72),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2096 45),(R Z5984 u24 24),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2892 u128 128),Z6830,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z1004,Z4183,(R (R (R Z7684 u24 24) u64 64) u128 128),Z1004⟩,⟨(R u93 Z1530 93),Z5188,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2322 109),Z6200,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6955,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39743 ok39743)
