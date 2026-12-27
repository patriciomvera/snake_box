import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s33141 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1008911876090257472) (lf 1368103) (lf 1368103)) (node (lf 1581241) (lf 9298167914032467279916) (lf 1581241) (lf 1581241)) (node (lf 14832804045) (lf 7969741112153366380552) (lf 14832804045) (lf 14832804045))) (node (node (lf 4899282953) (lf 3473729) (lf 4899282953) (lf 4899282953)) (node (lf 61026049810471) (lf 1008892084880736284) (lf 61026049810471) (lf 61026049810471)) (node (lf 119310502125705) (lf 112162400469046) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315693637) (lf 792716007721582612) (lf 7315693637) (lf 7315693637))) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 783713201815928862) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 132506252353741) (lf 16912449614) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057873069) (lf 882802295128490022) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1261056277933637640) (lf 123158389325864) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 94905178124558540946620442) (lf 1135017065582231592) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 118211661586583) (lf 96768164585510) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662515) (lf 1062963874557165638) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 872488965) (lf 3522833) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 1008918479804039244) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747322053) (lf 9298023799943902789678) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827031) (lf 936856483759947784) (lf 1827031) (lf 1827031))) (node (node (lf 7453250302387237781643) (lf 3490125) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 810733700068573212) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443769480) (lf 918839882334961728) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1892455) (lf 8560027923010472411158) (lf 1892455) (lf 1892455))) (node (node (lf 5704687637) (lf 864780749122306076) (lf 5704687637) (lf 5704687637)) (node (lf 93696104703966975552176150) (lf 109961766567966) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8929188018558074372242) (lf 747682759421771784) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298240007368015970476) (lf 882806693846089784) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10537312397) (lf 963864889196724268) (lf 10537312397) (lf 10537312397)) (node (lf 4094074925) (lf 15033172008) (lf 4094074925) (lf 4094074925)) (node (lf 53332287332425) (lf 130853696135278) (lf 53332287332425) (lf 53332287332425)) (lf 134705544077493))) (node (node (node (lf 11074183301) (lf 3490079) (lf 11074183301) (lf 11074183301)) (node (lf 15772000427) (lf 963886881576763476) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821732469624815622) (lf 9298167915131978907694) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101272273) (lf 114361021595660) (lf 15101272273) (lf 15101272273))) (node (node (lf 112711552835717) (lf 3440987) (lf 112711552835717) (lf 112711552835717)) (node (lf 131953275027628) (lf 7822338307344378200092) (lf 131953275027628) (lf 131953275027628)) (node (lf 12249124504285601103884) (lf 7822338331533634011208) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577781959) (lf 7305793441184017317910) (lf 16577781959) (lf 16577781959))) (node (node (lf 2080563219) (lf 89620801191966) (lf 2080563219) (lf 2080563219)) (node (lf 7010591510958326464662) (lf 9298239963929923944478) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510599237781) (lf 114359612325902) (lf 121510599237781) (lf 121510599237781)) (node (lf 16040943791) (lf 130855843790958) (lf 16040943791) (lf 16040943791))) (node (node (lf 14966579343) (lf 1008913530592428078) (lf 14966579343) (lf 14966579343)) (node (lf 9298023808193998979228) (lf 7527091331768779194412) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1007709) (lf 1062958374113345606) (lf 1007709) (lf 1007709)) (lf 16577781943))) (node (node (node (lf 10134560903) (lf 3522861) (lf 10134560903) (lf 10134560903)) (node (lf 95119232770189) (lf 1135030259721961539) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166964745) (lf 12080234548) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925351) (lf 114361021612046) (lf 1925351) (lf 1925351))) (node (node (lf 43433863536647) (lf 3260777) (lf 43433863536647) (lf 43433863536647)) (node (lf 93091568025198314593337380) (lf 123155772080156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898132676) (lf 8855401037858544992332) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131957033566408) (lf 7305739405685070168100) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 963870386419851410) (lf 1080953531370700830) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362543145) (lf 1008905279020367912) (lf 4362543145) (lf 4362543145)) (node (lf 65426781003847) (lf 828747553654112278) (lf 65426781003847) (lf 65426781003847)) (node (lf 16175194289) (lf 1062963873617641528) (lf 16175194289) (lf 16175194289))) (node (node (lf 1368227) (lf 864791194952532022) (lf 1368227) (lf 1368227)) (node (lf 1564847) (lf 8265060173910305767468) (lf 1564847) (lf 1564847)) (node (lf 1663131) (lf 6789068426640514777096) (lf 1663131) (lf 1663131)) (lf 1958111)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 12885426211) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581699) (lf 7527091332868290822190) (lf 581699) (lf 581699)) (node (lf 14832738461) (lf 891809492369981448) (lf 14832738461) (lf 14832738461))) (node (node (lf 109960357789828) (lf 3178821) (lf 109960357789828) (lf 109960357789828)) (node (lf 11142328850567594852390) (lf 6420241642551826022428) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 114912455598217) (lf 12214452278) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 936838892378947604) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161191059) (lf 3441021) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 95668115193886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 131956429430988) (lf 9298239993616737894484) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507057823949) (lf 7305739406784581795878) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 253979) (lf 783720904101576748) (lf 253979) (lf 253979)) (node (lf 1548443) (lf 123151745400872) (lf 1548443) (lf 1548443)) (node (lf 135804116066455) (lf 1044926383417786406) (lf 135804116066455) (lf 135804116066455)) (node (lf 1108019665060905138) (lf 1071975472529522776) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1409392645) (lf 3408153) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 13690830915) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111478853765) (lf 8265060175009817395246) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348696) (lf 7969885227341442498568) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 5167489035) (lf 3457359) (lf 5167489035) (lf 5167489035)) (node (lf 7010555477762724118670) (lf 9297969746852769595420) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5302214667) (lf 9298077853035035983936) (lf 5302214667) (lf 5302214667)) (node (lf 7047274535) (lf 891809493309505558) (lf 7047274535) (lf 7047274535))) (node (node (lf 117108525670547) (lf 918841536836894748) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669491) (lf 963857187447881758) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327403610181) (lf 891797947497889800) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856929839) (lf 1044936280431722552) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14832345229) (lf 11544059948) (lf 14832345229) (lf 14832345229)) (node (lf 8389107757) (lf 16912449576) (lf 8389107757) (lf 8389107757)) (node (lf 12691792317210438565960) (lf 114361558589496) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 1103514964915290292))) (node (node (node (lf 1105927) (lf 3309861) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 14228676692) (lf 1417261) (lf 1417261)) (node (lf 127007083520135) (lf 100067638165556) (lf 127007083520135) (lf 127007083520135)) (node (lf 876645) (lf 936849886958518284) (lf 876645) (lf 876645))) (node (node (lf 918828891447050372) (lf 3408225) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466419) (lf 9298077833243826683932) (lf 1466419) (lf 1466419)) (node (lf 130305886871749) (lf 1135017065582280776) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129453998121) (lf 1044949472826425366) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5838725143) (lf 783715955963707422) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361651826838) (lf 900814488306286632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510330671253) (lf 738675560972320788) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856946281) (lf 1108004267401068632) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15101075615) (lf 1135002774548742190) (lf 15101075615) (lf 15101075615)) (node (lf 4362592287) (lf 100067101294636) (lf 4362592287) (lf 4362592287)) (node (lf 1007711) (lf 1044953871208480856) (lf 1007711) (lf 1007711)) (lf 1024123))) (node (node (node (lf 11208351879) (lf 3522863) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577765) (lf 1135039055815114787) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259970569) (lf 117659824472116) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990891) (lf 1071953477867782158) (lf 1990891) (lf 1990891))) (node (node (lf 783713206178758790) (lf 3309935) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025331) (lf 138548935098396) (lf 134702591025331) (lf 134702591025331)) (node (lf 8707854107422429315212) (lf 9298167931624653324364) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 9002839860469435924516) (lf 15906726059) (lf 15906726059))) (node (node (lf 1543675913) (lf 13087522846) (lf 1543675913) (lf 1543675913)) (node (lf 12416630964) (lf 100060793061416) (lf 12416630964) (lf 12416630964)) (node (lf 103367511432038939215151174) (lf 1062934734277804054) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175177937) (lf 9003056044246666379320) (lf 16175177937) (lf 16175177937))) (node (node (lf 29140078370853) (lf 1080963977066709046) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 963864884029276204) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321741) (lf 6789077433839769534472) (lf 6510321741) (lf 6510321741)) (lf 2072801)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 127005338427527) (lf 1135012670153392192) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630403) (lf 8264961095818015064110) (lf 1630403) (lf 1630403)) (node (lf 6510338127) (lf 1071953477465128968) (lf 6510338127) (lf 6510338127))) (node (node (lf 1006739467) (lf 3162439) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510375) (lf 8264916049926136627228) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107668971721) (lf 8855446061760190873654) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241445) (lf 936849887495389204) (lf 15638241445) (lf 15638241445))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 98966650126366) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167571) (lf 138552827412566) (lf 5839167571) (lf 5839167571)) (node (lf 132507057627309) (lf 9002839861568947552294) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1302683) (lf 878307491996762156) (lf 1302683) (lf 1302683)) (node (lf 1466539) (lf 963886874261880872) (lf 1466539) (lf 1466539)) (node (lf 9076770979996205891734) (lf 101166882185272) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 68727329169461))) (node (node (node (lf 4630814725) (lf 3440925) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999369) (lf 117660831105102) (lf 57728185999369) (lf 57728185999369)) (node (lf 7822338331541218279556) (lf 1080959575597367342) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 193520556818520) (lf 1062963870396416008) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 5167620109) (lf 3359063) (lf 5167620109) (lf 5167620109)) (node (lf 8781505959783715618958) (lf 100066027552796) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1053954476615417994) (lf 1135012667535769664) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 6912794663) (lf 1062946279149895702) (lf 6912794663) (lf 6912794663))) (node (node (lf 117110136348821) (lf 1008892084880957468) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107859607) (lf 1134993975838097438) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 1062934733338279944) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 61029808201775) (lf 1107986675215024184) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 34636696838159) (lf 878301994572759086) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953559197) (lf 7822203208151649861676) (lf 12953559197) (lf 12953559197)) (node (lf 123709622493385) (lf 891820488761327684) (lf 123709622493385) (lf 123709622493385)) (lf 1684411689229533238))) (node (node (node (lf 4764803079) (lf 3260711) (lf 4764803079) (lf 4764803079)) (node (lf 11068316684945203691532) (lf 14362001475) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1035937878814244998) (lf 109963242962996) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 942183) (lf 792716007318929422) (lf 942183) (lf 942183))) (node (node (lf 1171471) (lf 3514795) (lf 1171471) (lf 1171471)) (node (lf 16308936883) (lf 10469621788) (lf 16308936883) (lf 16308936883)) (node (lf 114912724033677) (lf 131954818023496) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282128667113555558440) (lf 7305658340891777351716) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 118208171532435) (lf 864780749256523806) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772813353) (lf 1080958476085461032) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002018649834406036) (lf 882790749048438804) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107241) (lf 9002893914660080746552) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 123158188507292) (lf 954862087988478004) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953575607) (lf 864785691690139692) (lf 12953575607) (lf 12953575607)) (node (lf 1810643) (lf 1071986464089030764) (lf 1810643) (lf 1810643)) (lf 14020088513050675216444))) (node (node (node (lf 13356032135) (lf 3424567) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 16913031292) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614661) (lf 138550545711156) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990819) (lf 8781532962685419290638) (lf 1990819) (lf 1990819))) (node (node (lf 95668115988614) (lf 3457393) (lf 95668115988614) (lf 95668115988614)) (node (lf 103916265447589) (lf 1008893184392364062) (lf 103916265447589) (lf 103916265447589)) (node (lf 61028197523471) (lf 14227767374) (lf 61028197523471) (lf 61028197523471)) (node (lf 1071986469458493610) (lf 972891879727890468) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5972877321) (lf 94568939094056) (lf 5972877321) (lf 5972877321)) (node (lf 499755) (lf 1008911876090232872) (lf 499755) (lf 499755)) (node (lf 119311441748167) (lf 891802896575283236) (lf 119311441748167) (lf 119311441748167)) (node (lf 132506789224625) (lf 9076689904751377694788) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 99517413499013) (lf 1135007172595253302) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926223011896) (lf 1135001672419491884) (lf 175926223011896) (lf 175926223011896)) (node (lf 8389369941) (lf 792723703497785352) (lf 8389369941) (lf 8389369941)) (lf 1843393)))) (node (node (node (node (lf 1597579) (lf 3375377) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 13422362691) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 46734412161093) (lf 864786791201767470) (lf 46734412161093) (lf 46734412161093)) (node (lf 6375989279) (lf 8560117987306438590472) (lf 6375989279) (lf 6375989279))) (node (node (lf 13624254603) (lf 3375433) (lf 13624254603) (lf 13624254603)) (node (lf 97318524477583) (lf 8264925057125391384604) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560262142083443769540) (lf 138550679928886) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547845) (lf 972891878654148628) (lf 16443547845) (lf 16443547845))) (node (node (lf 29139004465171) (lf 89620666974236) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633159703) (lf 100066161770526) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309199059) (lf 138554572243056) (lf 16309199059) (lf 16309199059)) (node (lf 139104127393965) (lf 1044949473900167206) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10478020865789331144716) (lf 918841537910636588) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575925) (lf 1135023662652096552) (lf 4362575925) (lf 4362575925)) (node (lf 53332287348821) (lf 13960085659) (lf 53332287348821) (lf 53332287348821)) (lf 134706483601589))) (node (node (node (lf 13221568645) (lf 3359007) (lf 13221568645) (lf 13221568645)) (node (lf 7181017131) (lf 1597518) (lf 7181017131) (lf 7181017131)) (node (lf 1630279) (lf 116559910174766) (lf 1630279) (lf 1630279)) (node (lf 15101305049) (lf 936838891842076684) (lf 15101305049) (lf 15101305049))) (node (node (lf 112710479093899) (lf 3211609) (lf 112710479093899) (lf 112710479093899)) (node (lf 132504104607919) (lf 7822320292945868685340) (lf 132504104607919) (lf 132504104607919)) (node (lf 12249124504285601153092) (lf 123158187999296) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15638257831) (lf 7969822184643240591382) (lf 15638257831) (lf 15638257831))) (node (node (lf 954862087519248530) (lf 10469531676) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135801968418983) (lf 117658348077086) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311307530437) (lf 738675560569667598) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192090799) (lf 1107994371796418630) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10551960982613777399822) (lf 107214061289518) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091061) (lf 8264952087519248678956) (lf 16980091061) (lf 16980091061)) (node (lf 123159866671304) (lf 972885279906660420) (lf 123159866671304) (lf 123159866671304)) (lf 16577880279))) (node (node (node (lf 2617434119) (lf 3162411) (lf 2617434119) (lf 2617434119)) (node (lf 11068532865973856010252) (lf 15033720928) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 48933166964805) (lf 8265060178308352278580) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925349) (lf 792724803412082702) (lf 1925349) (lf 1925349))) (node (node (lf 3154370575) (lf 3309923) (lf 3154370575) (lf 3154370575)) (node (lf 1482805) (lf 9298113862040845713436) (lf 1482805) (lf 1482805)) (node (lf 130306960629957) (lf 13690847308) (lf 130306960629957) (lf 130306960629957)) (node (lf 131957033582820) (lf 828759099465728036) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 118209782210711) (lf 107212987547678) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655849) (lf 954858784151683112) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 1062934734143586324) (lf 1761367) (lf 1761367)) (node (lf 16175194345) (lf 9002902921859335503928) (lf 16175194345) (lf 16175194345))) (node (node (lf 303139) (lf 1008913530995081268) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 7822320301741961707564) (lf 12819292335) (lf 12819292335)) (node (lf 1827019) (lf 6124958618387998687240) (lf 1827019) (lf 1827019)) (lf 139104664527037))) (node (node (node (lf 2751537159) (lf 3350935) (lf 2751537159) (lf 2751537159)) (node (lf 8707709976289488486540) (lf 810733698323644444) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311039013063) (lf 109963377180726) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315726437) (lf 1044949472289554446) (lf 7315726437) (lf 7315726437))) (node (node (lf 149534520999944) (lf 3309943) (lf 149534520999944) (lf 149534520999944)) (node (lf 134702591025317) (lf 774706002561171486) (lf 134702591025317) (lf 134702591025317)) (node (lf 12322920488879339913230) (lf 15033172046) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727060930605) (lf 1098992669294493732) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5973155861) (lf 112163272884264) (lf 5973155861) (lf 5973155861)) (node (lf 516139) (lf 963880277192015912) (lf 516139) (lf 516139)) (node (lf 135804250415303) (lf 972867689868099620) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986913395) (lf 8560262135479863541828) (lf 7986913395) (lf 7986913395))) (node (node (lf 1026919682631049378) (lf 954868679756505152) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115557171377) (lf 8855401020266358947884) (lf 106115557171377) (lf 106115557171377)) (node (lf 8389369885) (lf 8560027915313891016712) (lf 8389369885) (lf 8389369885)) (lf 138554573062336))))) (node (node (node (node (node (lf 1106053) (lf 3293443) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 1008913531800387648) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581233) (lf 131952938975276) (lf 1581233) (lf 1581233)) (node (lf 16980353237) (lf 8560036922513145774088) (lf 16980353237) (lf 16980353237))) (node (node (lf 9195012228) (lf 3506497) (lf 9195012228) (lf 9195012228)) (node (lf 61027123585063) (lf 1080949679992406044) (lf 61027123585063) (lf 61027123585063)) (node (lf 128106595147913) (lf 9298077847537477845046) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693605) (lf 6789077440436839301140) (lf 7315693605) (lf 7315693605))) (node (node (lf 82814444134824463330082835) (lf 3375485) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002857885867424759956) (lf 7895990176750040891422) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 132506252353737) (lf 117661971955796) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104127639757) (lf 114361021808678) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1261056277933621256) (lf 1335336) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1564861) (lf 1008918473160097832) (lf 1564861) (lf 1564861)) (node (lf 135804653068487) (lf 828753601303609382) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880275) (lf 8560262136579375169606) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1409359877) (lf 3358995) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 1080976068271767619) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907840344261) (lf 109962840309806) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967038111) (lf 7969876220142187741192) (lf 14967038111) (lf 14967038111))) (node (node (lf 1155085) (lf 3539277) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 8264952078723155656732) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262142083443753096) (lf 8265060184905422045248) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449944167) (lf 6789149499130388987926) (lf 7449944167) (lf 7449944167))) (node (node (lf 29139004465157) (lf 878307490923020316) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730989123407757334) (lf 918821190637289502) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 96767426232328) (lf 1744981) (lf 1744981)) (node (lf 9298226494919463764140) (lf 891813893100847160) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12684861589) (lf 1008900885470511148) (lf 12684861589) (lf 12684861589)) (node (lf 4094074909) (lf 1135030259721961512) (lf 4094074909) (lf 4094074909)) (node (lf 6510288981) (lf 134152231018612) (lf 6510288981) (lf 6510288981)) (lf 1135041812513980628))) (node (node (node (lf 13221666949) (lf 3522847) (lf 13221666949) (lf 13221666949)) (node (lf 11745452171) (lf 1080980471888609364) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821735768159698950) (lf 131953073193006) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1843417) (lf 972874285931233292) (lf 1843417) (lf 1843417))) (node (node (lf 112711552966797) (lf 3473755) (lf 112711552966797) (lf 112711552966797)) (node (lf 1080969475564880044) (lf 7896125283639350624284) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 114912724082885) (lf 112163608428616) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781927) (lf 7969876227838769135638) (lf 16577781927) (lf 16577781927))) (node (node (lf 3691175955) (lf 86865915215902) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651925158) (lf 138549069316126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771141) (lf 972862741193359374) (lf 134704738771141) (lf 134704738771141)) (node (lf 16040911023) (lf 134154378674292) (lf 16040911023) (lf 16040911023))) (node (node (lf 8191210140077751713934) (lf 11678277678) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 819749695416352812) (lf 1564735) (lf 1564735)) (node (lf 761883) (lf 118761215713368) (lf 761883) (lf 761883)) (lf 16577650871))) (node (node (node (lf 11208302727) (lf 3359023) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125925) (lf 16107462768) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259986953) (lf 1135006070466002996) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990887) (lf 972874286065451022) (lf 1990887) (lf 1990887))) (node (node (lf 43433863667727) (lf 3309929) (lf 43433863667727) (lf 43433863667727)) (node (lf 93091568025198314593337364) (lf 9298167905236374257692) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8117504253868195217548) (lf 117661435084876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976939) (lf 936849888569131044) (lf 7449976939) (lf 7449976939))) (node (node (lf 963870385950048390) (lf 1080971123556745246) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115288719541) (lf 12080021544) (lf 106115288719541) (lf 106115288719541)) (node (lf 47834326425623) (lf 882790749182656534) (lf 47834326425623) (lf 47834326425623)) (node (lf 16175177961) (lf 1071971072872398904) (lf 16175177961) (lf 16175177961))) (node (node (lf 1400995) (lf 864791188510081078) (lf 1400995) (lf 1400995)) (node (lf 1564831) (lf 112161729380396) (lf 1564831) (lf 1564831)) (node (lf 999920077649821850) (lf 936830095480487944) (lf 999920077649821850) (lf 999920077649821850)) (lf 16577847519)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 12886237248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 614467) (lf 819750794927980590) (lf 614467) (lf 614467)) (node (lf 16980353181) (lf 114361021562888) (lf 16980353181) (lf 16980353181))) (node (node (lf 13422895238) (lf 3195205) (lf 13422895238) (lf 13422895238)) (node (lf 11142328842320922066958) (lf 6715389547731715719196) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107668906181) (lf 1135007169977630774) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906709733) (lf 828759098391986196) (lf 15906709733) (lf 15906709733))) (node (node (lf 12013723795) (lf 3473789) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 9297942726354516951070) (lf 1499191) (lf 1499191)) (node (lf 131956429430984) (lf 138552693194836) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507057823917) (lf 936849888703348774) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 221203) (lf 878297596391964716) (lf 221203) (lf 221203)) (node (lf 1564851) (lf 131948912164904) (lf 1564851) (lf 1564851)) (node (lf 9076798002144061571270) (lf 1062940781927301158) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 1062977069367787624) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483134469) (lf 3424537) (lf 2483134469) (lf 2483134469)) (node (lf 31338833158153) (lf 13691805772) (lf 31338833158153) (lf 31338833158153)) (node (lf 125908377247941) (lf 112161863598126) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348696) (lf 8560181037701221892104) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 24740957888523) (lf 3539279) (lf 24740957888523) (lf 24740957888523)) (node (lf 8781505959783715651750) (lf 7527091322972686172188) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772262603) (lf 1008911876090347584) (lf 15772262603) (lf 15772262603)) (node (lf 7449927751) (lf 114361021677590) (lf 7449927751) (lf 7449927751))) (node (node (lf 117110136283283) (lf 85767142006812) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091751) (lf 1008893184392675358) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972254741) (lf 114359612276744) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856897103) (lf 1062950678941237304) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14832607389) (lf 13087637548) (lf 14832607389) (lf 14832607389)) (node (lf 8389107741) (lf 6715398563727063498796) (lf 8389107741) (lf 8389107741)) (node (lf 123709622509781) (lf 972878684984377400) (lf 123709622509781) (lf 123709622509781)) (lf 1135041811574325428))) (node (node (node (lf 1006706695) (lf 3326245) (lf 1006706695) (lf 1006706695)) (node (lf 24741897609229) (lf 1135023665269669972) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023044231) (lf 8265006135112823734324) (lf 127008023044231) (lf 127008023044231)) (node (lf 942181) (lf 7969822179145682452492) (lf 942181) (lf 942181))) (node (node (lf 918828892453707914) (lf 3440993) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3691421747) (lf 954848888547295260) (lf 3691421747) (lf 3691421747)) (node (lf 112713566560397) (lf 116561655005256) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282160193960349040712) (lf 1062963871335940118) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5838921751) (lf 878297595452440606) (lf 5838921751) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 94563234840616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 747682760227078164) (lf 134704470204565) (lf 134704470204565)) (node (lf 202317723713644) (lf 1071984266475061352) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 15101075613) (lf 819754099167117364) (lf 15101075613) (lf 15101075613)) (node (lf 4228309039) (lf 9297978762848117375020) (lf 4228309039) (lf 4228309039)) (node (lf 680011) (lf 1062968269717995608) (lf 680011) (lf 680011)) (lf 2072701))) (node (node (node (lf 13355835527) (lf 3391797) (lf 13355835527) (lf 13355835527)) (node (lf 103915728511117) (lf 1135039060579942512) (lf 103915728511117) (lf 103915728511117)) (node (lf 57730333745161) (lf 123157382692916) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925315) (lf 1107982274886811662) (lf 1925315) (lf 1925315))) (node (node (lf 86871016292486) (lf 3342703) (lf 86871016292486) (lf 86871016292486)) (node (lf 99517816152213) (lf 774706000279437342) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707854109071898083468) (lf 131955086458956) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943819) (lf 936856485638996004) (lf 16040943819) (lf 16040943819))) (node (node (lf 3825393685) (lf 1134996726899245086) (lf 3825393685) (lf 3825393685)) (node (lf 12886417590) (lf 1008906378532012072) (lf 12886417590) (lf 12886417590)) (node (lf 103366625961301253300994070) (lf 747687708499165220) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175177905) (lf 936857587298123844) (lf 16175177905) (lf 16175177905))) (node (node (lf 88255274378863047984037892) (lf 12215148598) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702584) (lf 1008900880974069804) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389402717) (lf 936831194992132104) (lf 8389402717) (lf 8389402717)) (lf 2072769)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 127005875298439) (lf 918844280247222307) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663171) (lf 100067235512366) (lf 1663171) (lf 1663171)) (node (lf 6510338079) (lf 1107982274484158472) (lf 6510338079) (lf 6510338079))) (node (node (lf 80396297311661228071944203) (lf 3211591) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 97318524510351) (lf 94568469331996) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311039013001) (lf 123157516910646) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443613413) (lf 7969822183543728963604) (lf 16443613413) (lf 16443613413))) (node (node (lf 1220629) (lf 109962102112323) (lf 1220629) (lf 1220629)) (node (lf 65424767508503) (lf 9297969747952281223198) (lf 65424767508503) (lf 65424767508503)) (node (lf 7718232147) (lf 131956428636256) (lf 7718232147) (lf 7718232147)) (node (lf 139104127590605) (lf 936857585284857894) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1269907) (lf 900814494413422636) (lf 1269907) (lf 1269907)) (node (lf 1466523) (lf 1008922871206674472) (lf 1466523) (lf 1466523)) (node (lf 9076798002144061472918) (lf 101166881923128) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 13724904574675183108148))) (node (node (node (lf 9463472261) (lf 3473693) (lf 9463472261) (lf 9463472261)) (node (lf 10920724715757726105608) (lf 123156241842254) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8412634141899923931268) (lf 11677581358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 193520556802136) (lf 1071971069651173384) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 5167751181) (lf 3408215) (lf 5167751181) (lf 5167751181)) (node (lf 8781505959233624260750) (lf 9297978754052024352796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679437) (lf 116561118134336) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 1107982275423682582) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136283269) (lf 1080949679992627228) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669479) (lf 7896161313535881281566) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762089264516544363790356) (lf 96767426265100) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 110620845065368920025317422) (lf 114362498285638) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10551816850382935736334) (lf 864786796906020910) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980123837) (lf 8264925065921484406828) (lf 16980123837) (lf 16980123837)) (node (lf 123159866687700) (lf 114362363895876) (lf 123159866687700) (lf 123159866687700)) (lf 13798700558169410289718))) (node (node (node (lf 1543626759) (lf 3309863) (lf 1543626759) (lf 1543626759)) (node (lf 11068532865973856059428) (lf 14362894422) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8486466154191170060422) (lf 9298059832039456702516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 942115) (lf 936831195394785294) (lf 942115) (lf 942115))) (node (node (lf 3154239499) (lf 3539297) (lf 3154239499) (lf 3154239499)) (node (lf 12282388627) (lf 1134992876326469660) (lf 12282388627) (lf 12282388627)) (node (lf 130306960662733) (lf 138551887888456) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789404873) (lf 936839992964333604) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 118209782145171) (lf 900809546275553310) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655861) (lf 11543085096) (lf 3825655861) (lf 3825655861)) (node (lf 9002984002601856041108) (lf 891797948303196180) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175194349) (lf 936857586492817464) (lf 16175194349) (lf 16175194349))) (node (node (lf 123158188507292) (lf 954870335466537012) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953575599) (lf 8265006130714777223212) (lf 12953575599) (lf 12953575599)) (node (lf 1810635) (lf 1099008061853302892) (lf 1810635) (lf 1810635)) (lf 14020088513050138345532))) (node (node (node (lf 7305658333200028598407) (lf 3359035) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6936768500368374268044) (lf 86871887822876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119310502125765) (lf 7527136373262611120182) (lf 119310502125765) (lf 119310502125765)) (node (lf 1597603) (lf 936857583674245134) (lf 1597603) (lf 1597603))) (node (node (lf 783713206178758790) (lf 3482023) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103916265447573) (lf 1080950779504033822) (lf 103916265447573) (lf 103916265447573)) (node (lf 12322920488879339946054) (lf 1135023662652096590) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1941613) (lf 1044949473765949476) (lf 1941613) (lf 1941613))) (node (node (lf 5973155863) (lf 98966985670696) (lf 5973155863) (lf 5973155863)) (node (lf 499739) (lf 12885426216) (lf 499739) (lf 499739)) (node (lf 119311441748119) (lf 114360215437339) (lf 119311441748119) (lf 119311441748119)) (node (lf 16174948529) (lf 972891881875374148) (lf 16174948529) (lf 16174948529))) (node (node (lf 125906229502117) (lf 918841539252813888) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575609) (lf 7896161321232462676012) (lf 12953575609) (lf 12953575609)) (node (lf 6241820701) (lf 6789140484234552836104) (lf 6241820701) (lf 6241820701)) (lf 16980517089)))) (node (node (node (node (lf 1335443) (lf 3408145) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 13423370312) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926090784102505085681668) (lf 8265006131814288850990) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321431) (lf 9002839845076273135624) (lf 15101321431) (lf 15101321431))) (node (node (lf 11476787339) (lf 3457353) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221927) (lf 8855220867485170778140) (lf 131403519221927) (lf 131403519221927)) (node (lf 7969930299079227113608) (lf 7527172407557188288576) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547813) (lf 6125057705276382412822) (lf 16443547813) (lf 16443547813))) (node (node (lf 1946329093) (lf 878296495806578716) (lf 1946329093) (lf 1946329093)) (node (lf 93694038668630720082395158) (lf 8265006123018195828766) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14295916691) (lf 11812429947) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368016167116) (lf 1071971071664439334) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10478164980977407000588) (lf 94568939372588) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575917) (lf 1008923970718318632) (lf 4362575917) (lf 4362575917)) (node (lf 5973401685) (lf 118759068229720) (lf 5973401685) (lf 5973401685)) (lf 139104664461525))) (node (node (node (lf 10000375941) (lf 3408159) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 138549404860494) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 47834058006599) (lf 8855401021365870575662) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101305049) (lf 792724803277864972) (lf 15101305049) (lf 15101305049))) (node (node (lf 112711552835723) (lf 3277145) (lf 112711552835723) (lf 112711552835723)) (node (lf 132504104607917) (lf 109961632350236) (lf 132504104607917) (lf 132504104607917)) (node (lf 12249052438445024641036) (lf 9298167925027583557696) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577847527) (lf 8560117995003019984918) (lf 16577847527) (lf 16577847527))) (node (node (lf 954862087049461892) (lf 13087506460) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135801968418967) (lf 123155906297886) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311307530389) (lf 747682759824424974) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175194343) (lf 118761215885400) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671546511) (lf 954870335063883822) (lf 10671546511) (lf 10671546511)) (node (lf 12684992669) (lf 8855247897879028072492) (lf 12684992669) (lf 12684992669)) (node (lf 778333) (lf 1062957274601717828) (lf 778333) (lf 778333)) (lf 16577880247))) (node (node (node (lf 4764917767) (lf 3375405) (lf 4764917767) (lf 4764917767)) (node (lf 97318390292645) (lf 15033172035) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259987013) (lf 112162266251316) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990885) (lf 936839991487938574) (lf 1990885) (lf 1990885))) (node (node (lf 5301854223) (lf 3342691) (lf 5301854223) (lf 5301854223)) (node (lf 31339638464533) (lf 8855401011470265925660) (lf 31339638464533) (lf 31339638464533)) (node (lf 121509793800333) (lf 8265096220299510841420) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080992019110461640) (lf 114361021792292) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 118209782145159) (lf 954849988058832926) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953542185) (lf 1008901980485435432) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426915254343) (lf 738675561106538518) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192074449) (lf 9076689898154307928120) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 319523) (lf 12080930868) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 109962706092076) (lf 12819292319) (lf 12819292319)) (node (lf 1826971) (lf 792711608869699592) (lf 1826971) (lf 1826971)) (lf 1139544861982818492))) (node (node (node (lf 73733) (lf 3375425) (lf 73733) (lf 73733)) (node (lf 8707709974640019669132) (lf 900805692213231644) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035271) (lf 918834384776822838) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852597349) (lf 1062963870799069198) (lf 7852597349) (lf 7852597349))) (node (node (lf 18253725708) (lf 3342711) (lf 18253725708) (lf 18253725708)) (node (lf 134702591025301) (lf 8855211861385427648542) (lf 134702591025301) (lf 134702591025301)) (node (lf 100949364644899552838074382) (lf 1135030259721961550) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722466349) (lf 1107999868549251108) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5973155849) (lf 10939383848) (lf 5973155849) (lf 5973155849)) (node (lf 516123) (lf 1008916274136809512) (lf 516123) (lf 516123)) (node (lf 119311441649815) (lf 1044925283906158628) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852679219) (lf 9076770969544670511172) (lf 7852679219) (lf 7852679219))) (node (node (lf 1026915284114751620) (lf 954870336271843392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1581245) (lf 117659287601196) (lf 1581245) (lf 1581245)) (node (lf 15101305045) (lf 792724803009429512) (lf 15101305045) (lf 15101305045)) (lf 3162371))))) (node (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952419553314) (lf 1080969474624847936) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1597507) (lf 138550008840236) (lf 1597507) (lf 1597507)) (node (lf 14832803997) (lf 828759097586679816) (lf 14832803997) (lf 14832803997))) (node (node (lf 109960357789828) (lf 3522881) (lf 109960357789828) (lf 109960357789828)) (node (lf 61026049777679) (lf 10469310492) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311039013061) (lf 1008906378532208694) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852564549) (lf 936831195797438484) (lf 7852564549) (lf 7852564549))) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 8264925058224903012382) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159329734856) (lf 123159530176596) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127639725) (lf 972874287676063782) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1269787) (lf 548904) (lf 1269787) (lf 1269787)) (node (lf 1548467) (lf 1080976068271767592) (lf 1548467) (lf 1548467)) (node (lf 122609976533143) (lf 891803996086911014) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880243) (lf 1044953874765250648) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483101701) (lf 3424531) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174537) (lf 1080976073842098252) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713432342661) (lf 7822338317239982850094) (lf 112713432342661) (lf 112713432342661)) (node (lf 1826975) (lf 8560172030501967134728) (lf 1826975) (lf 1826975))) (node (node (lf 1946263563) (lf 3359055) (lf 1946263563) (lf 1946263563)) (node (lf 131403384971407) (lf 8855247889082935050268) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663051) (lf 8855355995265201438784) (lf 1663051) (lf 1663051)) (node (lf 7986815079) (lf 8560036930209727168534) (lf 7986815079) (lf 7986815079))) (node (node (lf 46732801187861) (lf 900809546141335580) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 7896125284738862252062) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135158341) (lf 828747552714588168) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298240007367613317292) (lf 114361558761528) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14832345237) (lf 1008913530458210348) (lf 14832345237) (lf 14832345237)) (node (lf 8389107765) (lf 16107044904) (lf 8389107765) (lf 8389107765)) (node (lf 5973385289) (lf 135251742646390) (lf 5973385289) (lf 5973385289)) (lf 1135041812513980596))) (node (node (node (lf 13221798021) (lf 3178789) (lf 13221798021) (lf 13221798021)) (node (lf 15772016811) (lf 14228414548) (lf 15772016811) (lf 15772016811)) (node (lf 127008023060679) (lf 138550143057966) (lf 127008023060679) (lf 127008023060679)) (node (lf 1843409) (lf 1044931879969292300) (lf 1843409) (lf 1843409))) (node (node (lf 774704907278172292) (lf 3318163) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131954281685166) (lf 8855355975473992138780) (lf 131954281685166) (lf 131954281685166)) (node (lf 130306155323595) (lf 9298077857433082495048) (lf 130306155323595) (lf 130306155323595)) (node (lf 15503777959) (lf 9076680872263355498518) (lf 15503777959) (lf 15503777959))) (node (node (lf 5838659603) (lf 774708756708950046) (lf 5838659603) (lf 5838659603)) (node (lf 9076653869361651925142) (lf 819749693805658152) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307415701) (lf 1062934733740933134) (lf 119311307415701) (lf 119311307415701)) (node (lf 1080995317913796782) (lf 1044953872617767000) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12953313437) (lf 11677491246) (lf 12953313437) (lf 12953313437)) (node (lf 4362592311) (lf 7822239236948668891180) (lf 4362592311) (lf 4362592311)) (node (lf 778323) (lf 127557308735592) (lf 778323) (lf 778323)) (lf 135805189939383))) (node (node (node (lf 13355786375) (lf 3457327) (lf 13355786375) (lf 13355786375)) (node (lf 103915728511141) (lf 16107044931) (lf 103915728511141) (lf 103915728511141)) (node (lf 57730333745221) (lf 8265096207105371308084) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892547) (lf 1044931880103510030) (lf 1892547) (lf 1892547))) (node (node (lf 96217938911371) (lf 3342697) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740197) (lf 131951865233436) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707800064226900869260) (lf 8855446073854818779212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 7969822192339821985828) (lf 16040960235) (lf 16040960235))) (node (node (lf 963870386419851398) (lf 10940039198) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105565532897460) (lf 900819985864507432) (lf 105565532897460) (lf 105565532897460)) (node (lf 65427317907527) (lf 972862741730230294) (lf 65427317907527) (lf 65427317907527)) (node (lf 132507057856721) (lf 8560262128882793775160) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1466531) (lf 100066497511478) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 9298077842039919706156) (lf 1581121) (lf 1581121)) (node (lf 1810525) (lf 7969660047360073564168) (lf 1810525) (lf 1810525)) (lf 135255903944894)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 100617059360903) (lf 12885450816) (lf 100617059360903) (lf 100617059360903)) (node (lf 680003) (lf 7822239238048180518958) (lf 680003) (lf 680003)) (node (lf 9298167940976408625308) (lf 972874285662797832) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 13422895236) (lf 3293509) (lf 13422895236) (lf 13422895236)) (node (lf 11142328850567594852366) (lf 7379472334386467536924) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119310502109321) (lf 116560447045686) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443580645) (lf 114361021661204) (lf 16443580645) (lf 16443580645))) (node (node (lf 14161207443) (lf 3506557) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 810734799580200990) (lf 31339772796967) (lf 31339772796967)) (node (lf 1080987069898653896) (lf 123159664394326) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 139104396091597) (lf 7969822193439333613606) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 221195) (lf 819749701120606252) (lf 221195) (lf 221195)) (node (lf 1564843) (lf 639016) (lf 1564843) (lf 1564843)) (node (lf 8191327264458147414166) (lf 1071947981182058534) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 68727329415221))) (node (node (node (lf 4630618117) (lf 3375389) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999397) (lf 1135019269370642508) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747289221) (lf 963865983540903982) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457348696) (lf 972891877848842248) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1946263557) (lf 3391829) (lf 1946263557) (lf 1946263557)) (node (lf 8781442908838841073806) (lf 819740899323330588) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758980235) (lf 1080969471202017344) (lf 13758980235) (lf 13758980235)) (node (lf 7986798663) (lf 972874286602321942) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516339626117) (lf 107212853329948) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091735) (lf 1080950779504345118) (lf 105015777091735) (lf 105015777091735)) (node (lf 51132995510293) (lf 972862740790706184) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856700463) (lf 1071957878195994680) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 8117414155484147122316) (lf 1135001675037114412) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 7084333445201925619756) (lf 12953559221) (lf 12953559221)) (node (lf 119311441764553) (lf 1044936279022436408) (lf 119311441764553) (lf 119311441764553)) (lf 2023543))) (node (node (node (lf 1543577607) (lf 3162407) (lf 1543577607) (lf 1543577607)) (node (lf 59926403964965) (lf 1135023667417153620) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035945575462789314) (lf 8855301945472603127860) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 827459) (lf 972891878117277708) (lf 827459) (lf 827459))) (node (node (lf 7527046286980775231620) (lf 3473761) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282405043) (lf 963856087936253980) (lf 12282405043) (lf 12282405043)) (node (lf 130305886871693) (lf 117661166649416) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282160193960349040680) (lf 792724804888477732) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 47832447049751) (lf 810734798842003486) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 954857684640038952) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406084) (lf 96767426330644) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 202317723713640) (lf 1108013063494090856) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 12886196380) (lf 864790095440904244) (lf 12886196380) (lf 12886196380)) (node (lf 4228309023) (lf 7379562415175108132908) (lf 4228309023) (lf 4228309023)) (node (lf 104576584825608356753915930) (lf 1071975468972752984) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14020088513050675347548))) (node (node (node (lf 11208417415) (lf 3424565) (lf 11208417415) (lf 11208417415)) (node (lf 130304007577741) (lf 16912769148) (lf 130304007577741) (lf 130304007577741)) (node (lf 12101460469257547055112) (lf 9298167918430513791028) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1925283) (lf 936849887092736014) (lf 1925283) (lf 1925283))) (node (node (lf 95667109314694) (lf 3375473) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702322573477) (lf 783713199668396062) (lf 134702322573477) (lf 134702322573477)) (node (lf 61028197556295) (lf 138552156323916) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943787) (lf 936857585150640164) (lf 16040943787) (lf 16040943787))) (node (node (lf 5972877333) (lf 1134993975838007326) (lf 5972877333) (lf 5972877333)) (node (lf 12886417588) (lf 12214255656) (lf 12886417588) (lf 12886417588)) (node (lf 103367511432038939215151126) (lf 96768030367780) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175145169) (lf 7969885260326791331908) (lf 16175145169) (lf 16175145169))) (node (node (lf 88255274414891845003001860) (lf 12214362166) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926223028284) (lf 1080958476085739564) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510321693) (lf 7969669054559328321544) (lf 6510321693) (lf 6510321693)) (lf 1974497)))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 918844288233209928) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1728707) (lf 9297978763947629002798) (lf 1728707) (lf 1728707)) (node (lf 6376054863) (lf 936849886690082824) (lf 6376054863) (lf 6376054863))) (node (node (lf 9597722763) (lf 3293511) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221931) (lf 7822203199355556839452) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107132035209) (lf 9298167919530025418806) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676933) (lf 9002839851673342902292) (lf 15906676933) (lf 15906676933))) (node (node (lf 1946329107) (lf 116561319460899) (lf 1946329107) (lf 1946329107)) (node (lf 30239992635415) (lf 7896026205547059920926) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839151123) (lf 9298240000213807661152) (lf 5839151123) (lf 5839151123)) (node (lf 139104127590573) (lf 8560181054193896308774) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1269899) (lf 900827139401121836) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 1080980466318344232) (lf 1400987) (lf 1400987)) (node (lf 9076798001593970114710) (lf 107763951951940) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104664576213))) (node (node (node (lf 10000343173) (lf 3490077) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 1335374) (lf 1400875) (lf 1400875)) (node (lf 8412670170696942895236) (lf 1135002771931119662) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101321425) (lf 8560262102494514708488) (lf 15101321425) (lf 15101321425))) (node (node (lf 42334217805837) (lf 3424599) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751783085) (lf 105563585773596) (lf 106114751783085) (lf 106114751783085)) (node (lf 42336231399437) (lf 9298113881832055013440) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577798375) (lf 7305739397988488773654) (lf 16577798375) (lf 16577798375))) (node (node (lf 810733704834072708) (lf 1080971123422527516) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669463) (lf 116558836432926) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400632852) (lf 114359612309516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13503516619794991923246) (lf 972886382975057990) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10551960965571011592206) (lf 918829992434565166) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685058221) (lf 95669054717996) (lf 12685058221) (lf 12685058221)) (node (lf 119311374647496) (lf 972885277557686299) (lf 119311374647496) (lf 119311374647496)) (lf 1684411688424226870))) (node (node (node (lf 2617368583) (lf 3326247) (lf 2617368583) (lf 2617368583)) (node (lf 11068532857727317475340) (lf 1135024766928781398) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1035945575395639430) (lf 7822338320538517733428) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 106994141370981130044981282) (lf 792723703900438542) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5301723147) (lf 3162467) (lf 5301723147) (lf 5301723147)) (node (lf 16308953267) (lf 8265096193911231774748) (lf 16308953267) (lf 16308953267)) (node (lf 121510062301325) (lf 963882476215320652) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789388489) (lf 7969741127546529169444) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 100615985488007) (lf 918841536971112478) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558569) (lf 1135001672419213352) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002017000365523092) (lf 972862741596012564) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107217) (lf 7969885253729721565240) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15033958558) (lf 963869287243235380) (lf 15033958558) (lf 15033958558)) (node (lf 12953575583) (lf 8855301941074556616748) (lf 12953575583) (lf 12953575583)) (node (lf 1810587) (lf 792710509358055432) (lf 1810587) (lf 1810587)) (lf 114852565098911132447113276))) (node (node (node (lf 1122313) (lf 3391803) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486564) (lf 9297870667660967264284) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147973) (lf 8265006136212335362102) (lf 128106595147973) (lf 128106595147973)) (node (lf 8929278100447367282850) (lf 9076689875064563744782) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1006739465) (lf 3309941) (lf 1006739465) (lf 1006739465)) (node (lf 134702859493557) (lf 10603528222) (lf 134702859493557) (lf 134702859493557)) (node (lf 12322848423038629232654) (lf 1080981565829988430) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68727060930667) (lf 1062963872275464228) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3825377289) (lf 105564055535656) (lf 3825377289) (lf 3825377289)) (node (lf 1007677) (lf 918844280247222312) (lf 1007677) (lf 1007677)) (node (lf 122610110881991) (lf 114360216412196) (lf 122610110881991) (lf 122610110881991)) (node (lf 8892402629997261095088) (lf 1044949475913433156) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 125906229436549) (lf 105564055650368) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575601) (lf 116559775957036) (lf 12953575601) (lf 12953575601)) (node (lf 8389369933) (lf 936838891573641224) (lf 8389369933) (lf 8389369933)) (lf 16980517057)))) (node (node (node (node (lf 7158066364012550996100) (lf 3457297) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 1135017070347386952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681079912863791333380) (lf 8855301942174068244526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843423) (lf 9076626821371245559816) (lf 1843423) (lf 1843423))) (node (node (lf 13624270987) (lf 3391821) (lf 13624270987) (lf 13624270987)) (node (lf 131404458762415) (lf 95667980976156) (lf 131404458762415) (lf 131404458762415)) (node (lf 8560226109437932765320) (lf 900825483825446976) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15369543845) (lf 6789140491931134230550) (lf 15369543845) (lf 15369543845))) (node (node (lf 3557007381) (lf 783715955829489692) (lf 3557007381) (lf 3557007381)) (node (lf 93696104730989123407855654) (lf 105563719991326) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309215443) (lf 698139315229851656) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007368016167084) (lf 8560262118987189125158) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10478164998020038606868) (lf 107213927071788) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575901) (lf 14362001448) (lf 4362575901) (lf 4362575901)) (node (lf 6510288983) (lf 127555161251944) (lf 6510288983) (lf 6510288983)) (lf 139104664461493))) (node (node (node (lf 11074117765) (lf 3440927) (lf 11074117765) (lf 11074117765)) (node (lf 11745468587) (lf 138546787237955) (lf 11745468587) (lf 11745468587)) (node (lf 56630151012359) (lf 117659421818926) (lf 56630151012359) (lf 56630151012359)) (node (lf 15101305041) (lf 828759097855115276) (lf 15101305041) (lf 15101305041))) (node (node (lf 95118293049477) (lf 3359067) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995961004) (lf 9298059818845317169180) (lf 105564995961004) (lf 105564995961004)) (node (lf 12249124496039062568972) (lf 131954281152576) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040911047) (lf 9002839852772854530070) (lf 16040911047) (lf 16040911047))) (node (node (lf 954862087519248516) (lf 1134992876326379548) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135802505322663) (lf 9298167906335885885470) (lf 135802505322663) (lf 135802505322663)) (node (lf 117112149942421) (lf 96767426281486) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192058031) (lf 127557308907624) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12819095703) (lf 963877534318641198) (lf 12819095703) (lf 12819095703)) (node (lf 16980091053) (lf 98967589650476) (lf 16980091053) (lf 16980091053)) (node (lf 761939) (lf 114362498113606) (lf 761939) (lf 761939)) (lf 135805995245751))) (node (node (node (lf 4765048839) (lf 3391789) (lf 4765048839) (lf 4765048839)) (node (lf 97318390292621) (lf 15033983072) (lf 97318390292621) (lf 97318390292621)) (node (lf 40136939708425) (lf 963869282075787316) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876163) (lf 828759097989333006) (lf 1876163) (lf 1876163))) (node (node (lf 5301985295) (lf 3178857) (lf 5301985295) (lf 5301985295)) (node (lf 64325255864357) (lf 117658213859356) (lf 64325255864357) (lf 64325255864357)) (node (lf 130305886822541) (lf 116561923440716) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108541542600) (lf 972874287541846052) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 819742003734659206) (lf 963877533244899358) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362543157) (lf 11677319208) (lf 4362543157) (lf 4362543157)) (node (lf 48934106488855) (lf 747682760361295894) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192074417) (lf 972891881070067768) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 352291) (lf 12080144436) (lf 352291) (lf 352291)) (node (lf 1564855) (lf 918828887218683948) (lf 1564855) (lf 1564855)) (node (lf 1728715) (lf 5534689829625983565832) (lf 1728715) (lf 1728715)) (lf 2023663))) (node (node (node (lf 335881) (lf 3408193) (lf 335881) (lf 335881)) (node (lf 8707709976289488437388) (lf 85767141785628) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912455614601) (lf 7896125297933001785398) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258181) (lf 1071971070053826574) (lf 7047258181) (lf 7047258181))) (node (node (lf 18253725704) (lf 3449251) (lf 18253725704) (lf 18253725704)) (node (lf 134702322458773) (lf 94568603549726) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556937) (lf 16107044942) (lf 123709085556937) (lf 123709085556937)) (node (lf 68726792233005) (lf 8560262117887677497380) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1261038683465875464) (lf 116561319460904) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1007679) (lf 1080973869248479272) (lf 1007679) (lf 1007679)) (node (lf 135804250415255) (lf 1062939682415673380) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577896691) (lf 972891882009591878) (lf 16577896691) (lf 16577896691))) (node (node (lf 1026919682161262724) (lf 963875879145463872) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953526449) (lf 8855446056262632734764) (lf 12953526449) (lf 12953526449)) (node (lf 15101305037) (lf 6789149491433807593480) (lf 15101305037) (lf 15101305037)) (lf 3187075))))) (node (node (node (node (node (lf 1204357) (lf 3326211) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1080971125838446656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 565315) (lf 98967723868206) (lf 565315) (lf 565315)) (node (lf 16980353229) (lf 882802293115224072) (lf 16980353229) (lf 16980353229))) (node (node (lf 109960357789828) (lf 3547567) (lf 109960357789828) (lf 109960357789828)) (node (lf 11142112669538808283150) (lf 1134992876326158364) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128107132035269) (lf 1080963973643878454) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564517) (lf 7969669061156398088212) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 8855220868584682405918) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 131955422757064) (lf 131955623329876) (lf 131955422757064) (lf 131955422757064)) (node (lf 130307900154029) (lf 1044931881714122790) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 237595) (lf 138549404860456) (lf 237595) (lf 237595)) (node (lf 1548459) (lf 13690830888) (lf 1548459) (lf 1548459)) (node (lf 135804653068439) (lf 972868789379727398) (lf 135804653068439) (lf 135804653068439)) (node (lf 16309182643) (lf 1062968273274765400) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 4630585349) (lf 3375385) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999399) (lf 13691543628) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377215173) (lf 7896125293534955274286) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843297) (lf 936857583271591944) (lf 1843297) (lf 1843297))) (node (node (lf 3020005387) (lf 3408207) (lf 3020005387) (lf 3020005387)) (node (lf 131403384938639) (lf 98966515908636) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302231115) (lf 112163071557696) (lf 5302231115) (lf 5302231115)) (node (lf 7047274567) (lf 828759098526203926) (lf 7047274567) (lf 7047274567))) (node (node (lf 99516339626131) (lf 918820090991370268) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107957911) (lf 112160789856286) (lf 101717107957911) (lf 101717107957911)) (node (lf 46734814781461) (lf 882790748243132424) (lf 46734814781461) (lf 46734814781461)) (node (lf 1957999) (lf 972878686393663544) (lf 1957999) (lf 1957999))) (node (node (lf 12684861581) (lf 1080971124496269356) (lf 12684861581) (lf 12684861581)) (node (lf 4094009373) (lf 1135039055815114792) (lf 4094009373) (lf 4094009373)) (node (lf 6510288969) (lf 114361557778459) (lf 6510288969) (lf 6510288969)) (lf 1135041812513849524))) (node (node (node (lf 7231862348606289805445) (lf 3195173) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633859947400709554314) (lf 14227767363) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118210990497927) (lf 8264961099116549947444) (lf 118210990497927) (lf 118210990497927)) (node (lf 843877) (lf 1062946278478807052) (lf 843877) (lf 843877))) (node (node (lf 918820095354028164) (lf 3375457) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 131954281685164) (lf 112160655638556) (lf 131954281685164) (lf 131954281685164)) (node (lf 114912724082829) (lf 13422411848) (lf 114912724082829) (lf 114912724082829)) (node (lf 1908841) (lf 972891878788366358) (lf 1908841) (lf 1908841))) (node (node (lf 3691241495) (lf 878296495940796446) (lf 3691241495) (lf 3691241495)) (node (lf 9076626847213796245654) (lf 864785690750451752) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771093) (lf 698140415546802196) (lf 134704738771093) (lf 134704738771093)) (node (lf 1974385) (lf 1071975470382039128) (lf 1974385) (lf 1974385))) (node (node (lf 15100797085) (lf 13087653934) (lf 15100797085) (lf 15100797085)) (node (lf 4362592303) (lf 8264961094718503436332) (lf 4362592303) (lf 4362592303)) (node (lf 778315) (lf 129756331991148) (lf 778315) (lf 778315)) (lf 1112522164304265398))) (node (node (node (lf 10134610055) (lf 3506479) (lf 10134610055) (lf 10134610055)) (node (lf 97318390243469) (lf 16107724912) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166948361) (lf 116560312827956) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892515) (lf 1062946278613024782) (lf 1892515) (lf 1892515))) (node (node (lf 96217938911367) (lf 3285391) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973740181) (lf 9298239962830412316700) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854109071898132620) (lf 123158993305676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 8560118002699601379364) (lf 15906726091) (lf 15906726091))) (node (node (lf 7896026205551422750854) (lf 10603749406) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105565532897460) (lf 918834384642424872) (lf 105565532897460) (lf 105565532897460)) (node (lf 65426780905495) (lf 1044920335768289302) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507057856689) (lf 9076770962947600744504) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1351717) (lf 954870335600754742) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 954857684640317484) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321749) (lf 792716006916276232) (lf 6510321749) (lf 6510321749)) (lf 2072817)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 13087801408) (lf 127005875364007) (lf 127005875364007)) (node (lf 1614019) (lf 7896026214343152943150) (lf 1614019) (lf 1614019)) (node (lf 6510338135) (lf 1044931879700856840) (lf 6510338135) (lf 6510338135))) (node (node (lf 1138699) (lf 3342661) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594819598) (lf 7895981168451274506268) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128106595131529) (lf 117659958689846) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241477) (lf 972874286468104212) (lf 15638241477) (lf 15638241477))) (node (node (lf 14161436819) (lf 3539325) (lf 14161436819) (lf 14161436819)) (node (lf 31339772698647) (lf 8855247890182446678046) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728595) (lf 131955757547606) (lf 1728595) (lf 1728595)) (node (lf 139104396091565) (lf 8560118003799113007142) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1286299) (lf 864785697394393132) (lf 1286299) (lf 1286299)) (node (lf 1564827) (lf 138546787237928) (lf 1564827) (lf 1564827)) (node (lf 9076798002144061571222) (lf 101166881374235) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 64329148440629))) (node (node (node (lf 4630683653) (lf 3391773) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 116561319460942) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172896167502018) (lf 1008901980485697582) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 193520556818524) (lf 1044949471886901256) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 3020136461) (lf 3424597) (lf 3020136461) (lf 3020136461)) (node (lf 8781505959783715651726) (lf 8264961085922410414108) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15772246155) (lf 12885540928) (lf 15772246155) (lf 15772246155)) (node (lf 7986798631) (lf 1044931880640380950) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108525670533) (lf 954852741669879836) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505339063) (lf 10603839518) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135043605) (lf 1044920334828765192) (lf 64327135043605) (lf 64327135043605)) (node (lf 61030076637231) (lf 1098979475960266808) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1302559) (lf 1135014320024813612) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 783720898397323308) (lf 12953559213) (lf 12953559213)) (node (lf 123709622509769) (lf 1062950677531951160) (lf 123709622509769) (lf 123709622509769)) (lf 1684411689229664310))) (node (node (node (lf 2617319431) (lf 3211559) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 1080981569252753494) (lf 59926403915789) (lf 59926403915789)) (node (lf 963880284776317062) (lf 105565196386356) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 827427) (lf 1062963870664851468) (lf 827427) (lf 827427))) (node (node (lf 918828892453707908) (lf 3490145) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12148170899) (lf 1008892084881047580) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323589) (lf 123158724870216) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807456308923179341512744) (lf 6789149506826970382372) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 100615985488019) (lf 819744752982736926) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558581) (lf 1008900880973791272) (lf 35737953558581) (lf 35737953558581)) (node (lf 8117540287063797563540) (lf 828747553519894548) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 202317723697256) (lf 936856486981173304) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 15033680028) (lf 107214463942708) (lf 15033680028) (lf 15033680028)) (node (lf 4228243487) (lf 7527136367765052981292) (lf 4228243487) (lf 4228243487)) (node (lf 1827037) (lf 1062977065811017832) (lf 1827037) (lf 1827037)) (lf 14020088513050675347516))) (node (node (node (lf 13355901063) (lf 3359031) (lf 13355901063) (lf 13355901063)) (node (lf 130304812884133) (lf 16912449603) (lf 130304812884133) (lf 130304812884133)) (node (lf 12101532526851584983048) (lf 131953475846196) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1990851) (lf 7969822180245194080270) (lf 1990851) (lf 1990851))) (node (node (lf 95668115988618) (lf 3408241) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702322573461) (lf 918821190502776862) (lf 134702322573461) (lf 134702322573461)) (node (lf 43435743043599) (lf 1080980466318344270) (lf 43435743043599) (lf 43435743043599)) (node (lf 15772246187) (lf 8560181053094384680996) (lf 15772246187) (lf 15772246187))) (node (node (lf 3825393673) (lf 1135014319085289502) (lf 3825393673) (lf 3825393673)) (node (lf 516157) (lf 1135007169977434152) (lf 516157) (lf 516157)) (node (lf 103367511432038939215052822) (lf 828752501791981604) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16175145137) (lf 8560181070686570725444) (lf 16175145137) (lf 16175145137))) (node (node (lf 88255274414894044026257412) (lf 13087719478) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223028280) (lf 11543363628) (lf 175926223028280) (lf 175926223028280)) (node (lf 6241820749) (lf 6125057697579801018376) (lf 6241820749) (lf 6241820749)) (lf 1974465)))) (node (node (node (node (lf 1335435) (lf 3522827) (lf 1335435) (lf 1335435)) (node (lf 1035927981531652258) (lf 1080973874818842696) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1613893) (lf 7527136368864564609070) (lf 1613893) (lf 1613893)) (node (lf 6376054815) (lf 7969822176946659196936) (lf 6376054815) (lf 6376054815))) (node (node (lf 11476770955) (lf 3342663) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155303) (lf 7895990175650529263644) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107668906121) (lf 131953610063926) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676901) (lf 936856484565254164) (lf 15906676901) (lf 15906676901))) (node (node (lf 5704425491) (lf 711654507528044572) (lf 5704425491) (lf 5704425491)) (node (lf 34638307581975) (lf 8264961087021922041886) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430150867) (lf 138553498501216) (lf 14430150867) (lf 14430150867)) (node (lf 130307497500845) (lf 972891879862108198) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1286173) (lf 918828892922937388) (lf 1286173) (lf 1286173)) (node (lf 855787295240175770) (lf 14227767336) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1777753) (lf 108863463579718) (lf 1777753) (lf 1777753)) (lf 139104664576181))) (node (node (node (lf 11074084997) (lf 3522845) (lf 11074084997) (lf 11074084997)) (node (lf 3154485291) (lf 639043) (lf 3154485291) (lf 3154485291)) (node (lf 8412670172895966150788) (lf 7896161322331974303790) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1843423) (lf 936826797213990924) (lf 1843423) (lf 1843423))) (node (node (lf 95118293049483) (lf 3539287) (lf 95118293049483) (lf 95118293049483)) (node (lf 132503030849709) (lf 7527172387765978988572) (lf 132503030849709) (lf 132503030849709)) (node (lf 59928551661581) (lf 117660629778496) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257863) (lf 936849887629606934) (lf 15638257863) (lf 15638257863))) (node (node (lf 954848892909928580) (lf 10940022812) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 100617327796375) (lf 8855401012569777553438) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726246480931749908) (lf 1062934733606715404) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175194347) (lf 1044943977013116998) (lf 16175194347) (lf 16175194347))) (node (node (lf 10551960982613777399830) (lf 95668451000366) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058205) (lf 9297942734051098345516) (lf 12685058205) (lf 12685058205)) (node (lf 123159866687688) (lf 972885282054144068) (lf 123159866687688) (lf 123159866687688)) (lf 13798700558169410289718))) (node (node (node (lf 4764852231) (lf 3457321) (lf 4764852231) (lf 4764852231)) (node (lf 11068532865973856059404) (lf 1080987068958376032) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1646665) (lf 7896125296833490157620) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 936838891976294414) (lf 1892581) (lf 1892581))) (node (node (lf 5301723143) (lf 3195235) (lf 5301723143) (lf 5301723143)) (node (lf 8929043885775664726162) (lf 116558702215196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306155323533) (lf 1080976068271784012) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080992019110461640) (lf 8560036937906308562980) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 118208171532423) (lf 89620801503262) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543159) (lf 900815587817930792) (lf 4362543159) (lf 4362543159)) (node (lf 9003002018649834291348) (lf 1044920335634071572) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507192107185) (lf 8560181064089500958776) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 15033958556) (lf 1008905279020490804) (lf 15033958556) (lf 15033958556)) (node (lf 1581247) (lf 105564659515436) (lf 1581247) (lf 1581247)) (node (lf 1827027) (lf 936825697433911304) (lf 1827027) (lf 1827027)) (lf 16980549869))) (node (node (node (lf 73735) (lf 3522875) (lf 73735) (lf 73735)) (node (lf 8707655931444491223180) (lf 774704900767809564) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 110514274869385) (lf 105565330604086) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876069) (lf 972891878251495438) (lf 1876069) (lf 1876069))) (node (node (lf 149534520999944) (lf 3277175) (lf 149534520999944) (lf 149534520999944)) (node (lf 101716973625493) (lf 1134993975837786142) (lf 101716973625493) (lf 101716973625493)) (node (lf 12322920488879339945998) (lf 14362001486) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727060930637) (lf 1071971071530221604) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5972860937) (lf 109962102112296) (lf 5972860937) (lf 5972860937)) (node (lf 516147) (lf 109956397858856) (lf 516147) (lf 516147)) (node (lf 122610110881943) (lf 114360216150052) (lf 122610110881943) (lf 122610110881943)) (node (lf 1990771) (lf 1062963874422947908) (lf 1990771) (lf 1990771))) (node (node (lf 810742502000967812) (lf 105558351306816) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1581247) (lf 9298113870836938735660) (lf 1581247) (lf 1581247)) (node (lf 6241755165) (lf 7969732104954111623176) (lf 6241755165) (lf 6241755165)) (lf 16175079617)))) (node (node (node (node (lf 1089541) (lf 3490065) (lf 1089541) (lf 1089541)) (node (lf 31338833174565) (lf 954875284275494988) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115941660810297348) (lf 105564793733166) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321375) (lf 7305793433487435923464) (lf 15101321375) (lf 15101321375))) (node (node (lf 13624500363) (lf 3457357) (lf 13624500363) (lf 13624500363)) (node (lf 131403519221903) (lf 9297942725255005323292) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262138234951729288) (lf 109964048269376) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9003074085041038983332) (lf 936838892513165334) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5704491029) (lf 810737553593761820) (lf 5704491029) (lf 5704491029)) (node (lf 93696104730989123407855638) (lf 7896107270340352737310) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 738675560167014408) (lf 14430134419) (lf 14430134419)) (node (lf 8855504637150434525356) (lf 9076843010646034153510) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10478164998020038606860) (lf 954870334929666092) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389140541) (lf 1080987063388209192) (lf 8389140541) (lf 8389140541)) (node (lf 5973401673) (lf 129754184507500) (lf 5973401673) (lf 5973401673)) (lf 139104664330421))) (node (node (node (lf 13221601413) (lf 3473695) (lf 13221601413) (lf 13221601413)) (node (lf 11611234443) (lf 138551552344142) (lf 11611234443) (lf 11611234443)) (node (lf 98531217785703672605851654) (lf 123156980039726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1843421) (lf 891809492638416908) (lf 1843421) (lf 1843421))) (node (node (lf 112710479093893) (lf 3391835) (lf 112710479093893) (lf 112710479093893)) (node (lf 1080969475564880044) (lf 918820091125661724) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12249124504285601153036) (lf 138551351017536) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040911015) (lf 9076626829067826954262) (lf 16040911015) (lf 16040911015))) (node (node (lf 1237015) (lf 1135014318951071772) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 131951999451166) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510599237829) (lf 114358738968590) (lf 121510599237829) (lf 121510599237829)) (node (lf 16175194287) (lf 129756332163180) (lf 16175194287) (lf 16175194287))) (node (node (lf 14966579351) (lf 1008901984982138926) (lf 14966579351) (lf 14966579351)) (node (lf 16980091037) (lf 9297969755648862617644) (lf 16980091037) (lf 16980091037)) (node (lf 761931) (lf 972886381565771846) (lf 761931) (lf 761931)) (lf 16577781975))) (node (node (node (lf 9597689991) (lf 3457325) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577771) (lf 1135030262339436640) (lf 130304007577771) (lf 130304007577771)) (node (lf 57730333745223) (lf 1080962874132250676) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876131) (lf 891809492772634638) (lf 1876131) (lf 1876131))) (node (node (lf 43433863536651) (lf 3211625) (lf 43433863536651) (lf 43433863536651)) (node (lf 93089501971846011145191444) (lf 8855446047466539712540) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130306960629901) (lf 9298113888429124780108) (lf 130306960629901) (lf 130306960629901)) (node (lf 131957033582792) (lf 1044931881579905060) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 963857191810515078) (lf 1008895937332641822) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3825639465) (lf 954862082686615592) (lf 3825639465) (lf 3825639465)) (node (lf 65426915254295) (lf 96767426347030) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175194321) (lf 1044949475108126776) (lf 16175194321) (lf 16175194321))) (node (node (lf 1351843) (lf 13087703092) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 7896125292435443646508) (lf 12819226783) (lf 12819226783)) (node (lf 1728667) (lf 792714907404632072) (lf 1728667) (lf 1728667)) (lf 2023647))) (node (node (node (lf 598025) (lf 3440961) (lf 598025) (lf 598025)) (node (lf 1433647) (lf 954848888546983964) (lf 1433647) (lf 1433647)) (node (lf 128107668906183) (lf 8265060179407863906358) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047258149) (lf 1107999867072856078) (lf 7047258149) (lf 7047258149))) (node (node (lf 18253709320) (lf 3187075) (lf 18253709320) (lf 18253709320)) (node (lf 6936804533563976614036) (lf 9297933719155262193694) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 132505178579145) (lf 1135039055815114830) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057873101) (lf 828759099599945766) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1261056277933637652) (lf 123156241842216) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 417835) (lf 13422362664) (lf 417835) (lf 417835)) (node (lf 135804116164807) (lf 1071946881670430756) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662547) (lf 1044949476047650886) (lf 16443662547) (lf 16443662547))) (node (node (lf 8412526040113556504708) (lf 1008911880586788928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953526449) (lf 123156845821996) (lf 12953526449) (lf 12953526449)) (node (lf 15101304989) (lf 936839991085285384) (lf 15101304989) (lf 15101304989)) (lf 3195139))))))
set_option maxRecDepth 524288 in
private def p33141 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4342888c3192201443e22b84730da219f4775510d87fa0732885c025004238e2884c6ad0ace11021a4c1bf21c10d1e1a3838b0691014e0298091000144060ed9100a20f15ec2295105800e000c0ae51038006057a880c6a900b2082287fc411089943f624b808c861301ac228430586120e141824fff80e23ffa0b2c03301060034064416182ca003c0b050fb86b62bb287cc1df007a07da576c361189d1eae06d80dd15d91e9e08281348e4b1eac32d87a68e431c9432c8720a1ef13f42fe84eaa1eb1f242fa80b321161bf412b90f39216217e479885e90c3221c43050f18d4e1b42860c84d1122081c06e90c0a1df08dc146453d8a7a178a876c095018943ae3be87a4a1d31df434c87a4a1cf053c085830706cd393e0598e4ea1cb0f641a050e38ce20072870c10502bd437e06e872d1cf93e267c48f850e923e1a7f6c6951fd9437635386a91e2507ae0ec802b049e07aa86dc105027543660988302a1af025407450d5812a03227a0cf3f1e821d2479e421d8d860872260c3d30981434e076823f012a09ea43bc381110e21da438c8fd10e1434604a80c6a19f06540c780c6a19b14643c450cb812a03aa864c2e70269431e0f1823f003943161888208a187004433a50c18d6242fe204843ea17b102402e8440a1770b341cb50b9808604da85bc1e10d7e19d285ac10d0ae61482859c0f111b941a60079068a16308f415450af8a622424457c8fd115d3eb63e48faca15b103c2468039086942ae24586d6920b1acc36c43e9878e0fa2405c9051016232431650a9873e1f3a853c4070839429647f8890a14707640f547cf8f921f3a850c0610109427e3a2823d072d427612f83968eff1dfc2f1509b8cfa11943685099847a026c0745097820a04da84ac4a70bd212ea065c0cb000a033a842d0850c59424e300842109c542460c483cd028e06da847c189079e038c0dc505d878e4172846c79b0f2a19d2845c3a90dfa1f4a844c39f0bd6183c843c62f210b0fb4841c8cf11a2220a260c23d056a0aba25ec4bd0b7e130209ec80d107904e609c8007027942060ef80370d360be40fe408d811a000c0454801800220043ff507f8dd612c222ac06f08a920ae47e882aa0cf19042bd906688ab10442c486c108a941f61f087e4a0f71a3c21750798cfe07aa83bc1e120ed41062089040a0ef0cc410d50758af2114a839c1e10d720862838c09b054203a2837c7b30c961b42836c1bb20d7057c834c01501d5419e23c85b68a7314e429f85e2a0cb0b541cb50638c02139a830c2cd0685417e021813aa0bb0e7c1f6505b8086152c09d505991fe23727cacf95158e02cc5495057820a058a82ac4030c8a0752829c40f03be011400e50518a2e178a827c69509b210da402c80511e94136462888ca09706ec0ae801501d1211e4808846a09306ec07750478efa1f1a822c47b20871adc81b50418af611e4229503f820e0e5a817c04105fa04ea425c1bb205d2026404884a81430654050503d852e0a441cb503b9fe6107a81cc09d01d5113e208844ea06f104422850358d7a40a636282aaa03f10448144839a03e20e2819c4f52063203c41f4815902a20e23e6c7c90f9940be075801502b940b62008ea6a057087435f86c30fc940a63628450a04f1b0c10d502582160572811c10502b940860cb81d6914b229480fc911118d407609781290039406e11e82aea03318042a750178822115280acffb0c5d404e20886c508a940460f086c50439403e2fe84fd09c5403628b8554a0171fac6765009a0121fc43f68ca4a01333943f78ca2a00f244445250058efa1e8a801c5fd09c54006480888a9fff1b1410d4ffd918e22c648888b09153207c464480f901e22a242ec90710b9205640a88c70c5d3fee7d588c89ff31f9c65f480d901a22d27fbc88d118a21227fac3af1fbd22e6445890111713fce445890111bd3fc60c8819501d53fbe06d88ee9fdb1b9438e486d90da23f448446e1847a0aaa36fc6df0cae1b827f5c83512193fa605186f31fbd3f9e099842d0aad23c640788f09f8b0e9c7e24fe586963f8e1c882b29fc3078c0f283969fbf08f413c4fdd895a178a7edc3bd0e321f6a7dac7c91f693f6600280ea9faf019c0754fb7878a3eda7eacfb907d52166407881d01f520be43e881f920e20ba408c88301f61ff6408881e84771ff442c823a9fa70b8c43e886b920e21aa7e8c413082a178a7e7c4c70bc53f36288856c9f9703040f8827a9f93044c3c585509f8f1be412b4fc58bf21be43e94fc3859a3efa7e0c0db0c323e9a7dfc23d076a0e5a7dec1870bf206727ddc11302fd3ee67d5887c91df1f241d486f90e9623b447788151016229448287d31f3f16ec7cf4fb785960c7a7dac5f90fa13ece34c8434910b2114078c8ff109903be077800d01e1204e409888490d3204c43448d58ffa235432a486591e62192431c91110c53ec6082801c9f5f145c2a84fad8e961f4c4778fab920e24127d4c05f01d53e9e0c483c907da06e47d2c87b1f47244441c484191a221027d0c0a304f13e7e2df84f69f3b0ed413a4f9b8c22184c5974835902220d27ccc187015e067c07d8f97905e241c40d4f95815e02c45f143f18c2218ba1f7c3f106de0fba7c9c1870bda0e740ce4f918e5a1d32319c4ab09c118c631985bb0c613e3e1ab83c507dd3e3637883950bc5) (ReplayFast.packedGroup 6 0x44840b151a1881e10d28c9cee3011a125c8a4cef102f244c6744912b806a020a83ad167218a0c2c8958efaa0d71b64475c6590e8923a635a86d88f6f17742ec858a8e6700cc04140cf80660212047cef3011e1adc067867723263b6a327c30f0411193626e84368c93103c01f90748c8f193432586470ace442418987b6811f3bb43248ef102f6023a324d131011f3b8c76d807d00f60144067864f0c9a191c32483fd06d60db418587331c7203d48a48e571da6459c42a8879112e11040478e9f037641aa047c30b00a2459c42789010ffe0b346ba915f02d2051477d8e8900020cbc179808f072e0a4c076473387fa0db41b582cd061601446ba91811d1205a474f918506620cb477d8ed304d623a48b382bd058e395c42a827f0e8e1d7443c8ef711d613c4399513180fa033c0b781751d3e3a240829191229a38e407a91491cae3b4c0dd913102be15f477d51918a8a151c8c88eeaa33715f419a8160a30b0cd41b5518187fa46040d081cd06da0dac1ed916b85e60b9c1cb50c583b64312898c04f0622457c8b38e9f10aa44c48ca510b8eba3bda5b2c76f05891cd636c86df0d1e126a194c68f0db1033e03e8077019e3bb41948efb0e6a3b4c5b28e39221603d476d8e5723363a7c8838ef122d6213c480888b02f605dc7718e8907fa461c1b68eeb05f646128b5c6af03b6081c8b58208a33705c4778847f22d12d9639a80cf1dda0ca46ba8edb16ca441c778817b02ee3b8c74483fd00760684082918106d60db4864832d05e60e5a5b2cefb1da63a7c18c817102d205bc7788e891dc611fc0d083fd16ca0db40e683db05ce0d2a8ccc1a10399441e35b8411220d1cd60678eed0d6e104439a90771dc605ec778910788fe441a8b6c1bb01d5452607a8edb04da395a39ace9f019e3bb435b841102e245b4778426d853241ca067c7352292007c013802322163bac7448edb09ba068413680cea3131994333801ca2930ca477d8051231245228cac1bb0d5a014483551898e6a1a2c35c91888e6b01ec77a83291df6014439a91499da6457c74f81db0d5a452471c80f51cae06ec8358895118a214c8b3820722d70c2c13f904aa0d71024220855920d5457e20483192212459c894d129112945261948efb1db61ab402888e91cae430447f888922923bc48a5817b112a3b8c46283fd10a60dac1859166a2933bec35680510812466c77183fd06d60c2c8b3885510f2225c22085590c86457a474c1db0d5a466444a88c510a6459c103830b063209fc8258e9e8e6b0ca477d86ad00a23b6c839914904fe45ac8ca8ef7112a1b8c46288e90e69466620491091d3e06ec86543298d6a0ca43459189a31e3b6a83ac4dd08650ca61948eed20ea3b6a8b7c4db0996178a83ad0751de245bc8c48ee2a2df41d42c9515b8afe178a194d15b1da60ca47788edb009e05ec77183fd23320daa895c57d02c50ca68ad8ed31dea3b6c35a916f1dc60ca4895516fa2b63b4c0b781751d3e3a242be916f21c2467e71c81bb01ea395a8b7d1590812013c8ce916706160c3c8b7519d909e2404445919b82de05d474f8e89020a00ec0d09161026d4666358840906160cd48b38e9f10aa157443c88970881465e2978ef8a0eb104435a847f20e944ce8998ee2a32b45248b58ef70d5642fa8c9d1870db23bac3b386811de946463428ef8867b13242f1433986720cf41cb518f8ece1b628c6ce5702ea3a240dd90e091af240446b8654a13b1c6c38f87d92139462e35684092212159c3dbc8950f6e231447c4805900a22328c4c1711d3e0cd489551878d6e11d434786dca30b447477c51698ede1b7a194c30b22b21ac40ed8051081235d419a8329065e3a7c0b48e8907fa0db41798397230238e48b4868f1dd612dc20e888d1112231447f88530ff62244105844104fe05140008053011e460e0768e56a30300ec0d0809704ba03128bfc1711de145f620181d4a2f71a2c36c50c58d5e431210dc333043545e62038027083d45de3728744a2eb1d443598744a2e715641858162a2af103c8ab51718d161ae43b186d8a2df05d474f8e890afa415a3dac77d0fae1e8a3d8c245072d19463da86510f6145b623f8450a2bf16cc2db85230916457a8b5d14905323bdc2788e56a2af010c8ab51698ede1b628b3c1db0d6208228b2c6b920ed458e89e91618a4615148afc41f1dd5456e8ad8e9f22be0ccc0b78ee2a2bf1ae48aec1e10435456e35c81e1067e086a8acc01f004e008c7448eeb0a8a103c3479157891610d28aac27f01e5454e44a9129040d45460b88e9ea29f05ec771514d834200ec84b514b88121ab42ad8440a2930a6c8395147853608628a1c3ff228545163bc87b2a287076c3a382c504fe082c185836aa183076c860514182d23a2289fc57d226544f632185b284d709ac12e8396a277190c2db513982ee3a2289bc14b0881034e0698000a26b4004449513382de3a7a898c879112d44be001800f0a8e44b617d813aa2570ff41b55129918a214a893c8c510a6238c10586cb04fe1d1c1625125a2461b4477a867d04da3bac26e80c8a24719e436845778aee15cc2f15121866a3bea88fc71d0cd21e8a88ec4070d0a14a420f459382f63bc22c8c5910bae164a80fc071203d446e28b858ea2331df434c8674a22f14ac20f51158d32150c8564fb3881e3eca889c03b0342)) (q (ReplayFast.packedGroup 6 0x9740b48e890d82022c354913b08e63bac203867d004e114c367913c88a7022c35481db22c6223446288d910a6081c880830b0f8e1f743bb8ef70e5219521a4cdf5009609742088edb1aea078403886c508a63ffc10c847302d20ccc192903d1dd63a2477d8027034640ec1798138809737d4771834900920134025918d1d3d0d260458ee306923bec352825d0b26150c3628ed3218a215443c88e5221e2dfa2a1c25d00de0d2477d84111bea114c0ba84731d123bac8708027037640ec29d8e5686933b6c6fa8349009e01340258ed31d3e395c14c821c869309743608df5011605d40b78e891d3e01bc8b6810521c211cc0b181bb1dd60c2c19f8e57080e19f40138ed3237a076c354919d04110c460ed8208852b076c354864e84bb37d47768051052a022c3538409062215642208895118a238c4298edb1aea0d248d38ef907fe191c76981db0412081c185827f06ce0bd4174864303aa06ec0de8e57072e0a148de825d1dee1d8416143499bea3bb4028829501161a9c20483110ab2110444a88c511c63b6c74f91a71df20ffc1b682fb22810c467768df500a20c4477d83491d3e4494769864b1bea05843268895118a238c2a1919e8c9b37d4028808b0d4e2de472b91bd0a86237447f90c08a87022c8d390f11df219f47758543007e1932325c08b0d4e0c2c8b3885510f2239447d90f10c961eba892ceed052a0d2474f8edb03c20cc40369077042a1afc14c8ef71cae13c45c64b7980ce4652323c33106d50d261888efb1dda37d4028840901161b1c8848567112a23145bc88e323521272188ceed06220a5419a918a865f076c890828522a50c468cb8e9e852b37d4028808b1dc60cbc76982951d3e0d242be85591df60c448dc43499dc60cbc76982951d3e37d4028808b0d4e3b6c0ba8e890692003400180671cae43048de905922490d26082808b20ea438442a81bb10f2395c47291bd21e246448a6432f9dc637d4028808b0d4e102476d81e1065e15642208895118a238c47c83491df6469c8788ef90c9619f432387b31dd63a7c185854300da085414c81751cae3a2429dd14d23790d266fa832f227e3b8a197cee31bea3b6c6ba832f1d3e01b40ba8e89020a43841a4816307b606ec19b8e57237a00ec13581a1229a03142a0853b235946f607a8e38843b01b40f0833f043946ee14c829b1cae448477b464d881e022c35390f1224619dc3268ef48f6b1a4c3da51b98d52076c104885510f241be47288fb20dd45468d79150a36f068409a505ba1361b44775867b1df20bec82d51af83c246ba8a7d14f1be946d62ae8440a363013c8d881e11da522d645a88fd118146ce200836ca363013c0268ed31d3e46be1988ffea35b02642f151ab80d6405a8d4d1a71df2150c89e51a78cf643c210dc6c30435465e6fa808b0d8e05a4744913b093a151489e51938dce178a8b0c4210b65404e0389012a077022c35284731dd6101c22b9161111a2314471910e8d9f022c291854523223bac3678407004e40ea8adcff321e1160e2c1915aa20f01bc883517f8a76178a8b6c41100de1624229515f8c0215428acc54b0869455e3ae86daa28b0f940e64ef38d0a14bc3c94b6596ca3baa045cedb1de6022c22b9168a2673a240b48e9ea25f150c2da48738d1e21ca885c1bb02bd41d602e9074a15b00148b64b6580720212439c54522ad213e48888730701164e74f832f9dc60a560b78df481173bcc045829500ca37d40378e9f22fe11fc8b48eda852b022c0248ef31dda10242c9829500c2018c02f8e9f1da6395c3588edb21fa3bc42ae8441112a231442981db07fa0dac185820b04fe0a1488582c485cf46448568eea852b3bcc0458eed225e3b4c3588df50b26012417380671cae3b6c14a8ef1065e05dc44a8e89118a0ff447c836d06d6461417d830b1df63be42ad9144857f198436c42959de637d48ac808b0b2644bc7698eed0d620b9c76d80671cae076c0248d7507fa0db41b582cd06160cb415f82f3072e213c105885510f2225c8908ef70eba0a54162484f9db63bcc13f82851dee1acc3ae86ed0e890afe35881db08123a2415f820b109e215448088791116225c8908ef70d661d7436c86770d1e3bac899841e857f09fc1428ef70d661d7436c82bf0d1a1cd61da8306865f3bc4776914b22423bec77b86b50eba1cd2173d12f1da637d42c98eed009235d474f807302d23a2403e915f1df63b6c1fe836d06d60b9c1978b6501ce0a4c0e683b7072d44ce347868d232e3baa897cdf500da3a7c8bf806d1d3e164c776804902d23a24897913323170dac1fe8edaa2673be418583331df61de48c545938b263b8c0308e9f21fa469a2c9cee31bea3bb42c98ee3009244cc03680671da6395c358822522b210240ba8e8901ea430471c88ff229a22248b0d19122c1448635584f1217d023e334874481173bcc0478df508a2022a2abc0350109022e0478df51de63bb4204919321fa022c0418ef1091e001c00f803500663bac7448e390a5646a48b291211da6017435884411db6224c480888b0aae106c20f8ef9096612dc33b8ef50ece1b6433087d70e3546a60478df51de6020c01a8e8921fa3bc40b68e9e88a3104435b848308a144760f08ffe8aaf007c01c911d1dd5154e2a985d10aad469e0b98ef0a34b0ebc13951a382da44c2890c5590ab6) (ReplayFast.packedGroup 6 0x22c77680531de2117c353840900461b1c2ae816d02e611047448ee3112a00d4462808d0106238c24c800f00521b2c33d8ef90a9644b2014c0531de23b6c0458eed0d4e102422f855d08822254462885302e63b8c8a1802882031a5432440538046014c06fc4570119014e011807500a606ac1a685970302209c48888bd1db60ff414a8e891d3e193c775802f116a022c77686a7081235d46bb8d7306d646141b6832d064e3bec32987470d96237c46e890111fe222c448841f083a110421f852d0a4e129c2b285cc80a70a5474481ab116a00a40458eed0d4e008c6ba81011db60ff4046836b06da123418582cd1dd600bc02986cb0e8e0b141ec865280a7076c0458eed0d4e102401188df11ba240447f87ff109a2244000820b087e09fc06f808b1dda1a9c0118083000a00cc71c80532305194e1628fbf058d192e0ed86a7081243c446e88ff109a224489b8208852b008c01a82951d3e16d60308082852b008c0d58edb011a1234775829500be395c7768029116a076c04586a71aea0ff48c0836b06da38e401680530d961d1c16282c70b0b0f647e14295a256008a029c40911be237448088ff0ffe22440298145088106ae0d584570467023401141ab811600a47718227116a165c77686a7004635dc6b982950b0a43c474488dd02d623fc74f85b5109a018483a8eeb000e1234042402981163bb40118ed300c600a422b845b16c900a6769802900463a2401a80a980c6020a014c0231da6018c0458eed0d4e02a40d58893112a2404462888b11c608cc77887331c7200a43268eeb07ff00e40414233869a008c03a808b0b2e22d43688edb04660ffc42b88f31102233431883ef0c8632e20d5c02310aa3bec031808b1dda1a9c20484412212156474f83310c9502a601180631dc605ac74f853d1dc605e477888b502d63a7c011806301163bb435384091df63b6c3278733011a020c7758e39003e06ac2ac85af088222b4449889506b22404462888b0ffe23e420f841d0f66045c32980a9000122d6011808b0cf619f477c91151dd522b60458eed0d4e102401190f111be237448088ff1116224422085590b6616dc291848d1dd600bc20f485580c6034a428c87910a91f661ef81d48cef076c204884d112208248b98440864b12b427342e7864a0e5a14ac2e70046022c35382270da2237447f884d052a3a7c030810520e90b9e011808b0cee19f417347af88020752394c0830d9f001407640df81be017c72b464f80721234850464b8046191e0b18007010518ee017909b1fe619322dac02f0812237c46e890111fe222c448841d083e110421f852d0a4e185425385cd116a15b22c2c227218a152685986d08a7b078419f90268357008c0308083000e002c3998e39005e022c33e86a7081235d40af816307b606fc0dd83371cae14f444988951202231444588e3083a107c36584b3096e148c29787471dea3be4349909d0cd21ba437390b5072e178c3ec863b0356183229ec1e12376448410c86bf1ded14ee030906c889b3f64041443586660daa011cdf500fa008a10dc09b01d9034e0f0821a804737d4045802308d23bac207846b1de2118c77684571db614ec2a28043086a19dc32f86570d2a1a6477a8ef9089a15642bc857b1df63a7c35280d30ef21ecc47b88e710a2238488086cd1da61d2403891471ded14ee6fa808b004611ac77884631dda115c29d857b227514ee8998df4867b241c45640239bea193c769804f0116193c76986a90c96104429e85b50ab2008c7788edb1bea191c74485491d3e16042c4858500de3bec8dc830b204614ec775833d11c2239c45d83fd0376395c8de914d0342148c0eb86270b5114ee04584070cfa009c84d88df1202222c0dd841f1cae148c29d464f8c9614f40118ef122a237d2326c4070cfa445a325c5b50ab2008c7788df501161b1c77684a108121a9c0288441112a231447191a702ee3be474490f1213619dc775840f0086456219ec043011635d436891230cee19ec77a8ef90a9610dc827833c8b6b008c7788df5011614f42da864b1df61a9432681050c9e01bc8d790571da60c2c0ed804f0412215443c88e520b5193e045864b1df6008c77886c71dda12842ad8ccc8c9b37d401191391de1192e2da853d1db637d46ba83350c8e3a24082905702c200340018067037a395c8de81a1219209ac062464780463bc40bb8df48b6b152474f4593905e0f9a2a4c0231de205c46fa4543881246d229ec023229e3bc21fcc77f0bc6043429043498342100c0eb425d8a9214f2011cedb1bea022c6ba825d004615642ba85790af63bec74f804d02de3b8c06991b91da6078403886c51ffe0864192832b053205a481e81c31d120fe40d181cc81a70c2c18c911d1da5012e352906e804709746fa804b2362012c12e8edb1bea022c1a48e9f0a863bec35285931d12008c037906d1cae0ff40458efb0d4a164c74486471da644ec0ed808b08e6443c77588df11ba101c33e890111fe222c3ff884d083e081c08b80d28b2701bc045905706160cc476981db0412215443c88e50da2443c8c885b48a8709741a48e9f00de012c76d86c123360cd4823905702c60ffc1b390e70c860edc0eb4453880e107a1a4c25d01160d2476986a908a63bec888885510f22394368910f0cf619f477c912f1dd5114e1a48ed31bea))) (q (q (ReplayFast.packedGroup 6 0x1a6c0fc513d8962178a89dc90b10de12fa414c81f105107de02081f6a273207441f5137806e07ea896c68d22593ec60338fb0a2671ac41035131820e0b5a897c067221544b635987590db1449e03580529de314bc77848db80d2236a047c663011d449601e81fa814f1a74053510f8082443a3c0c78105ad41be34e804520dd448e10c858522b94486020869b05fa07f288fc03f0861446634e8045086d445e04c864e8f531bb412345758cd219643d4414585f207f2053c0452341013620481d9009a008446f88dd108e429444f8441028a029c40045718aea15c42f147a7807606848a687a70a460b6483d84528bdf19f42f74d778c821412014c68f090e00a2412c0431aed00a601f80288bdf114c85385ef0a2212fc4378824a22b0684876511180760312887c6910d0f0bdc0fe42dd85ba1a1a884c689214d430635b90c08d0f1a1c0f651018ee243ee24386daa1eb1dc436f50f189561bc2873c2cd068943260dd80672195431624886dea18311ec18450b58d6e11fc36e50b38d721b72856c6c5043142ae12d8396a14300bc16d81eca13b1a6c0fe509b8cae07ea847c3b51fbd422e34881faa0ff00c4344907905b641ee447880903d941e62958452a0ef00cc4605075806e09da838c6b90d2241be8ae821903fa16140fd506d8d3a07f282dc38d04f14166249808ca0af1a740fd504f84ce07ea228c06508a1412e01b81f6a08f00e4247808689d700dc04144e589ca174c27548db854e236a2a0c54122fd410620181d28a87016c2a14e9d8aba3a7281ec62d102e232281dc2cd05fd40ae0d08304a04f0b548665011848a19d27ffc33102c13fe62a584369fe7198438d4fe78dda025c1234fe58c4e07527edc62703a13f66359868b0ea21b6274dc55d1d353f1e1ee83969f8b16141b5420b828e082a7e1c627039d3ede20182c69f6b1af480b4fb385f615327ccc5fb0a9d3bee20081d69df3068409c4ef78bfa138277ac12b02213bc634284529ddb0e0c1a54eeb8d1e10ca771c2cd06013b6e16781109da730b40a68c0a9d3f018c04348e391c63b62744c6011caf153c71cc5dd09c537d603188e09aef152c7d94d7580ca113a6b9c7c707b62de631281c296cb12b4050491187b23f92483c3111203200c42948ff9f4606da47ec6a7217d23e6894867691ef1a2c36b48f58d2a10ca479c4330aa9239e3ac86de91cb214410348e39dbe089c76648e18536236e35f821887f33f441fc48d9874e3e6220ec03b08390cbe355832e91a30ea487a48cf80ce412a425c067109523160f0902a91870ea47e34029881e00a2460c05f010522fe22f91a6917b1acc8ab48bb8d16463a45ac40f223122b6204910891430f9487d489f83b241e244ec7c92115226e34790aa912b1fbc7fc48918c023f9a0cec187033906ce0c481b2837306240dc47d58f921f520f7c1d903dd07b60ec81ec833f061c0cf4199830e06620cdc1870335106e203841a911b0d3c7db41b7831206da0dac1890369082e0ed820a88831024220420783b6081a102c1db0409221e3e48fc48fa31f243e844438812110a3e9c7c90fa5107e232841e8127221c0494843910e210a41bc887106d2086443882091172344467487991a22282403c879100d200e462880290eb231444a486f91e6227a42bc8f311352076479881c8ff723f43fd4817920e205a1c0c90707012136483889c9047244441141039222040a413c91110dd000647f80008cab236c32a45cd91821732412c8c30b99208e45e85cc902f22fc2e6438190ea0e02081c82302051fee41281028127205c04940018ff60002401c8030001201e40380008fff1f5c349911e8f6719a438e47938d7a43fa33dc0610e6519de02e91668613104418441eb8d0607aa327c41320fd193630c908e8c93103c83d463b80da41da2b2c06f2081152603490708223064c088424783c6091a10cc1e10431085e0f082168963104c25841ad831e06b20ffc1df03fd07f60ef81fc83f3077c0fc41fb83be07ea10ac1e1042910c62078430886f103c21b42d783ca0b5a290c4150a4107de0ef81f6838706440e1453d87563ed2219c40f086510be207842e864f01b429e426d80da4592119c06904d9022e038901080af181c7ed402989a210ca011c08b1dda00a4011832700c2015c119443f8a2e162a045c023064e018404591af1dc610fc240914884fb0b643d3408b80460c9c030808b0467395c856808281170c9c22a8efb1da6022c13e8edb044e3b8c011823308ee3bac2408ef108ae018402a9131011619f43548023064e01846ba841f0a561524446830b01060ff4462910506ca238c47a81bd05b21b2c3a3865305d23be43bc87928a93022c33e86a903b6107c44683fd224d09f60458023046611dc77584811de2115c76986a9064e018431d913084131aa40ed8549041109de13b838704f90c9e011832700c61594778864d0c9200a2326c0230aca3bc419380631d3e016c77686498d8a120481b456580460c9c03191a31d3d0c9e74f8ed3064e3bc40b68e8900b200a4011803500ca020a296c4650c99149e3609036864f008c02c8326887f1b140118065206d107e017864c883b068409a801501890c9e01484810119014e35e90368053008c04586c700a600a474f8061011a020c01c8498852b00d42da41ab8d4e19dc82c90f08053) (ReplayFast.packedGroup 6 0x51c48344cf88ae11946ca8d990d2a133a4c5c98b0eed2ade23584651a462a5601c8d94951b088c1148d6d006e348a4c5cd5f131600d4509c16d1a99262e6af81711a45107e01c80351b2a107c6a64875832606442bd815e90a719f433f8d95008a35b2352c6a50da1200e118822f1b221a1c6b647779b3248846cd475b8326065433790e2899f133c21941eb9b3207ac36680790d161d9436c46e382f6348a0b3c7630e3d03c60f08d8100ba1ac40ef8d6d0326064407890a50a86452c2208d5f1b4a15640b383350616364410f86768d9b064c0ca918883d707ac03c868b0bc20e541c485d50d9a1d4437286b30dc6348c01b82730e3e138c24a86da8dc71aac6cd8d331b3205dc3ad8d4c8d9b366435586cd1a4634cc371875b9b36064c2ed85df032203d469e817b02e243046c88d5f2216408c19a858a8dc71aac6cd86cd1a4605dc6a646cd8d56366c0f58d9500f21a2c6998395071217542ef8037006a09cc6a6854f0a5636643b28495234636841ca818f071e360415589971a7a0a145d880af15291aae9108d988acb1a2c3b284910dad07ae03c868b008a00e40218d6d1a4635340f58a13091615943b186d68acb35346918395071e06540c886a10d661ae435b8da11b020aac6cb804f02d2357c2b28559220a0c2c33b885310ea110c278921c8acb064c0c8815e83d708ac1108d911b0209b435c8d5f03d605b46cd41eb89161b7203cc98b00f2365402280391ada348c50981eb045e08846ce8d810d1e122c85941eb87120e5413c898b1b3e34cc03c8d95142601140218d4d0072007c3558d991b3a35b40f58849049e0764691818f090a1b342b28d97081201442318a8d022a029440145658aca2ada366cd9d1ada07ac42388df0d06348c35086e308c6365c9128da10e921b32371cd6d049e2d22355c0451ada367c69981eb108a03c40218d4d0072348c004800b0322366456086ab1b2e1ae46c0867702d20c2c8828d5e8d571a3c6b68d9f03d6211434181d91a9a2b046cb875b0812367c2f085db0baa177c7c68da10cea1b8c35587769583441c55bc1691abd284e01c8d23008607e46a640799a66367c4c58389072a09e42f085d5082e1a0425b84e9245a093c6b680370082348c6a6807903f305dc6cd40798082353420b818f0baa177c03c81f90d36368c2aa852f18aa04745604079806e348c0fa807908d211746ce90b51b2d01e60208d4d006e348c203801f031e429c444922f14262dd455b80790156487a917c0411a9a00dc6918193031e06440b481751abe3644882815f06c616bc0e8522d8baa178420b84e91a66367c25b8389072a09e45f1522ba442372a914d2211b8d489e07a8d44a44b11e4029522382ee372a910c18f0322226e32081ce8eb71d6c44d521f822a00023bbc77711a9486e1989104a1f7063c0c8864503a5262e1c4839504f2486c4c54997832a0644079498ba1f60e241ca82790bc2064c1c785d5032a06446cf8d331b4235b44cb824f09d2103c00e81e1055636044c58285243b03cc69e50fb87120e5413c85e1032617540ca8d9f1a6648746b6824f132e139c274840f003a07846c086670cbe25c41118d9d0eb643ea4cbcd6d049e064c0ca8997096e36646ca840f003a078432f8d8108661224691822112e148766998d9f07120e5413c85e10326063c2ea819503be414c00e84e91b2a12dc4cc80af1251486e0c9819503f6077c32e801ca4330f241f54997832606544cb89990039485e7f882a89317064c0ca898b1312007290ac149036941be362807120dd484e05a819ea4231bfc3848674a41f1a54349854ca41b0fac438887ea4171bac2f1520983c6078415452078bda453a902c15102ae0072901c5910b2a145c2dc52018a2e16b42a741ff85fa07fa8ffc243055d47f6207841309c147ee2f491baa3f31e5c3ce8674a3ef01f407f51f58946126c35b9016a3e717b48ef51f18bda477c454862ca3df18448f6c5ed23be22a431751eb81b606e48f4c8390c61479e31880fb1043208446951e5835a209427251e3817e06b28f0c5dd0bb2163a12cc8390c59095612c837104a9477e1d380af033d47767ba8e2f08ba3dfa8edc5110b3614d244ed1170bc50ac61cd91be83ff1a6c0ff42ad85620e34156480b8bd2202c44e51d98a22208a8ebc86f107d44fe797913f1db147563618216a3a708dc46851d18a3e04428d8c069042924268d88908a39f3cac3eb8f2ea39b1a5c0fd4869851a21a427b5165822645928e5c5f50fa547263c2913090830a344208866a38f12fc2e38628a38b1f741a151c390c60a328e0c1f90d361a5c3ed51bf846e095a3eac6fd0bea1f528dec5f5113946ee25384bea37317c43e851b58c3a1f928d8c8af0a69439610690e4a35f1eec3e091a98e161c0433a51a7874a1e443e851a38d721b5a8cfc2cd060546762ec84e6a3371a548d051979f721f4a8cac5dd09cd464643c84b890db0e9443687d0a31f1a64219518d8d7e085a8c5c73f07c20aac03482aea3070884783518184e645fe34b81fca2e70eac2fc86f30fa545b6478874ca2cf145c2c651658f160c0a8b1c2030639456625384f6a2af01a400e515380de408a8a8c6c121fd453e08e819c90db21b41715149872209d28a3c3d3055d450e8a084ba90d321a44554829905205f28a0c86f106521e643c890ca27f)) (q (ReplayFast.packedGroup 6 0xa46e385d50bbe0154698849303a615340558dc70052015469884931b96074c6e980211b7614a42ef85d50a9a11f46e086a70cfa077c22b8193032a35640179079111242942a18d6900c2292400e41d38052371c02a8d310926372c8408daf03a605e46ac41d38326063c17e813480ab077c0148dc70326065402a8dc1082211e400e8dcb00de2a520a2c69b0289015601480750d8e008421c9229093d00866e387711b8e00a42448d31090a372c010804d82ee3562010c0211afa01146e38029091234c42428dcb0326063c0bd813505ee36ba010c0551ab2010c6e38029091234c401080551ab2121c6e7822f0cfe11c46e086a7090a372c22b818f03a6374c45f88df009a211c6b4827d03d9074e02a8d590326063c2a5813680ab371c01484891a6212149114029805201546dd81d304163514035805f00ce133a105c2c104151dc662a8d36899f37046988d6908c611846e788731b95074e0e98d310052133c6a280671ad205c444d44cf83a634c4160c0551b76371c62a8c0e83a7074c0c880290092371c2ed85df00be018c0328061244235146c58dc11ad2372c2c686b10aba150c58f889701b223920e9c1d30417023469841d383a6082c6e741d380aa36ec01480031b8e063c2ea85df032208bc1188d7d1b5e367c34e81fd028a0ff48d082f703a619042a8420b9b8e43d46cf40559b3e064402a80290092371c2ed85df058234c402f806300ca01849108d451b1637046b48dcb0b1a1ac42ae8543163e225c06c885104150b061608dcb099e14b60bd8dae899f133c6e342c19b8e06440c78641208101566e380551a6211a42338dcf1b960b046cf4055805201946e08459113500a66e380291b9e14b46dd805508ca48aa02ac0551a6e3fc46a2877101ea34c23b8c7710a5a36ec2ea85e100aa13a469b8dc7072a0e240c785df244200d401b8dcb0a9e356413d852b1572330405a8bd88ee33fc46a280551a6e03d40428d308a5b14b469887710109303e07a8d36913748a46e54771807234c4296c0550a1b34dc7f8922680ab00a46e78dc7031e064462a8dbb0cfa015400f8033007a00ec6988d7d1ab211a41178771214e14b42598dcb0196239c320850d0576074a3b8cdc718aa36ec44788090ee236bc6cf84cf87fa43ea02ac0291b9e371c44d8dc100a63744351841118aa36ec33e8193031e065436680c51652007418482491b16077c6a28d7d00aa0a140188223099d221644290a2913700a46e78dc718aa36ec33e818f032a367c6998d510966226c062824904ce35f40189109111e2024851822f181d226e6e3818f032200cc01d8d311ab205dc44d8dca9aa3371c0c78195018e00cc01d8d311ab205dc6bb8dca98ab00fc62a4d339b8e118c22d8d311b7600cc62ac4d1219d303e0678d3091cf0e541c4818f032a031c065803d04e900a66e38029208a37047f88d4509e2239c6e847718d12063c0ca90a3214209248888d5885831dc486240299b3e371c3b88c0f1a6241146e08ff10a0e0b040148dbb08ba01f45bb42c18ee217841ca819307120e3c2ea819509d2414c347910104f61acc35c82b30581303e2f085d5019e01e43b8904709d2141a594c193032a0784038801c899f133c8514ac184ea2ade2f0818f0baa065406580c5007e1382439c87302d23562079c29901e52a560b88d6881e706540c8806901e52a362fc83ab0fa5284e32689979f4a0faa4c9c46908d636da4c5c071215925de42f888092e3350469a80f51a55254e0c78191039924966c082291b39241e35e9176896b12d441146ab831e0644483414182da352a048c02b00920e540c785db071e177c0c88d330d5634f407a8d231b32018403180652442357c6c082a91b2e366c2c681db0d6215740488b0301ba2ca2048c4090122036c06c8443152e224c0a080ad1001244e6c08d5f071e0e4c0c88d9106820c3c58a80d9181d1aae02f80671a46357c35581711b35241e20081cc90eb1b948ba4777872a0e3c3bb46db88f61b6a3bbc2ab132d1b8e0c78191039d1a9635c86d8899f2214103441f883e118422e8db6883f36c42338dbe83ff01040ff41d18fd21fac0e842059a5611a46d941eb872a0e3c0ca819101e640a418440f19aa221d40b48d628157064c0c78041026d012e37290b680571ddc0258d910dc607ac6ce8777009636446998079072a0e24102841f03be07841398d6d1b0200ac33f822d0d5202ac4bb86d112e2237c46e80b5200203c48538d9708ee365220fc1eb1b3a1ddc0258d9100f2081420f85970326063c0ca8191003a103c20884cf093219140e744cf83d636743bb804b1b2201e41028085083f00e401b80351b2a35b46a6822d20fd08162328a95099d02ae0c781df1232088c6b6404b8eee07ac6ce807903260644055815f02ba0c2c19883351b0236940258ab7151a214c10486a5009e237c6919001083d012e2ef85970bb6162c2088da50d5215640c981950322133c00e81df1ada19fc1118209009601544288d3d22aa0812055c777032606546af898b120e103c055801d03c23602483c5971426192e0c9818f0baa177c09b8fb3026902ae6af805903d6367435480790eee262c2678d33072a064c1c48195081e414c00e82731ada00ac33f8223015605c469184770c96365a055c05903b6063c0c88913124a264c4a980ab0282) (q (ReplayFast.packedGroup 6 0xc861918377064117be30c90330369159608387808a97010c7fc44d780621a2422944cf9bb639941148e58890f05240a58b1883d7064c0ca81ea871f1d5c483432fa002150a066c003206d009e01380cd1a4509f66de8db308b2370a066c0cd012103c634480f0819b09f4066802084fb000c019802a81e300c4078420580d2432a0c2c0132185009e0138d9881e3429c7fb90a2804f008401384d70121009e0c280270042000c015803f1b2a03c422e84671b2e36646cd86b70ac903c61028d97004e00840788d98840b000c015800900160084013868b005201448b882051b0236843bb832f1a79081637287510d6619d40fc87dd0a9507e638d80c10e3903c635b868b0eca1b6a013c075004202440138457020236742318469040a264c6d8827d000600ec07841eb83be00f400e40279b3a0244010802700060332013c1f9004e07ac0108395071e366490b848683d707e4013809100520e541c782ab1b0236646d0827d007635340bb8d9b08f207ac2678b5684fb09f401041f9804e02440fc8071072a0e3c7f882af131507e62088b29007601c46a68d99244a07e20c2d0cf0121009e0138090819704840f640279b2e0144010818f032a009c01080cd0d4e346c0518029030a063c01f803d10a636546b6864b0196092444f88451092429482690bf0882429c25386150bdd192e01084d71b31033613e8d98804f007c01380251b2a35b426e82710199152e1c985df0fae1e222a1c67d214d14363e18594899f0a1469e44878dca1af43aa8744846740543e940799ff61f4a014c02100f208cc0148925099e074c015806d090d133e6ce822f1ad900a60148d22890f08cc6af8d9d045e35b434b81d30056000c40181691a990afe6ce82311b2108ce119809103a700f40e94233805245c46c08d6d0442348a03cc02100f21d9c34585db071e23a47ec87e4841701bc2c540ab808a013203cc02100f200a405580f381e6082c26740f39a4a08cc69740ab805202ac026804101e6349468e81791a5903ce0798dc902f636b2079c2311a9e05dc6d540ab805217842ea922100f2121c34b804d04d200f402284e301560b04079850c81571d9c15f80aa85830b046978d21044e3492286d221090e013401e802912e1121e03c8029090e14346928233091234ba286c02900f2121c2868489099d14360148079090e122410544878a1a347c690821f1a490b6e24382db1a5d14b63e1834a88e3201477942c1858211c2286c50d045608946b5450d9b0608846b744cf9b5a08bc6b7420b8462082a243c4871b1208846bd4487845208bc6b544719b5a08a46c142db9a42088c68f42c1846208946c44233845a08c468f420b9a5e08ac6bd41d38d2e09c40fd4029805201840c781910cf6082c01540298d5600a401a81d30466023424a8d988467063c0c8820b88060732014c2c121fa11c435581930bb6177c0ca850d0416125424784830b1a00a40f08063003a121c11985df0baa153c3558d471aca358c2958d5f07120e4c16d44878bbe17542a786ab07120e4c6a98dbf1b6214ac6cb82db8282121c17f82db13a508ce0ca819300c6078400e85df0baa153c35584cf1b3635541c48393028237d4119848705fe37346a182db09e2273a267c1950326018c0f0801d03221574520895d099e08cc51880db1a81133e6a6852b1b29121e0a080228053121c014821f02e6366c0a08d7884171aac238850d0d160e242ed83930bbe3a7c043805f00ca1634243820b1a96361c69d8d850aba36040a088bd05fe35ac6c682db09e23172105c4870bb6177c2c686ab07260e3c1a08395043e082c1548d9b1b2e34f42ae891284171a2c1ca838f0322050445e8d711a720acc1058d7e890f357410f8d5f0282356a238c6ab08e2133c243850d9ac2353c0b68daa899f000c019802b09131ae445d4487806e121c6bc81731ab5121e10f80291ab911c6001803300561d9c24b86de85831aac1608471090e35846a7816d1b5648846d44487806e08b46ad816b1a9111c66b38d5702d636b2160c6ab03a7074c6d68d9d028235ec10f80a91b11074e35582c103a636041138d9083a7018c0e942c18d560504160822d044602a46c142c19ade089c0548d6a84fb135c867420b850a13c47698b0083a71ccc0154141806e0132055c7670d161c7a03cc18f0322443202ac6bb0e89013613491cc805305046c340218322371c0148457004236ec02a8d7d00621a240268d310926125423e8dcb1b9e37043538079044608b46c58daf015635a42a18893200241e46ac80350c9502ae90d85b480f300a46e3804d1a6211f46e084951b9e00846dd80551afa1a2422b915b0052371c0268d310926372c0108dbb00aa35f4344803108ae064c0c7845320f2148c6ac8035026d01360c78191009a372c0e786411b8d013654a804d1a8a019c7f8404d805201d403c80210b2e127c05580f5009a34da055c0551afa08841158d8b04da36ba026c0211b7601546be8689006200a422b87a7009901e60108dbb00aa35f434480310052115c6e3818f032211e423d8dcb1b9e08bc0558d5902e205ec6b48daf039a01bc3d383fd00f102ae6e3802908f2488a02ac055006e34c4001803d0a1901560148dc700aa373c24a84911a62372c055910f0a5902ae01480551b9e371c2488dcb092a013469840558042) (ReplayFast.packedGroup 6 0x16cc3d083029adf35bc5ff504f876e43626b7c2cd0e7e0f8415b823d1f7e35bc8c58ff0a09b3e940dc4d4b8bea1bf46a55047876a0e441758272a08b0ed4180830303e60694820cfd10ce940a609881d6918b0874462901580d2192a475c65711d530a663f8c29202a2e0a80dc235072d405610183551dfd40462118d629af70e441c383951af53fe61c8838706013f56072801c9f670b443c4447188e225727c6c301060601040fd4ef39346269433a4ef186ae2f1a769c4e9090a139a74fc3270565374e1da81310c0a06b413883049ba30b3c00e4dcfa2da22026e6c2eb035921061da8fbf1fc20b4433a40d381a632e2377c601084234842a6469f8c9a0f3c4204315850e0c540d940d398d61fe434f80d30ed61bcc1cf834d0dde1bfc384875307de21f47d587d30bca075c379802703aa0edc31283e31aaa3f447f08d4f06d5372e30481ac9acb0edc3048fe11fa219d41688783072e36ec2f146ef9aca0e7c1a683ef10fa21743774dc9814606b26b2cdab0ed635926e3ca5914ba48426e0c1d3060d359639f87091aca075a6dfc78b060d353e3e08d4e9acb1bcc304802706d635943ef8fd11b4135966b2907c8ffb1ff44414dbd855636941574da1876e063c1668da881a731ac3fc869f01a6368415e4dbb895612b41234db7893a45842504db187c607526d0c73f1b420daa6d7c243056536866d081d6956f17542f08ab709cd368616683e11b4136a61f087c10f7635ea6d0c18f076e0e5c14981d50c4a070c8c2907c9b3f00fc2514d7b9fc240441cb453985920e4418e82010565034e63587f90d3e034c29c4beb9fce091c04f84e68ddf30fc5ff8ce7046e2c0229cc53906d60d3416683dd0d5607540eb8625076e1f947f083970f860cd43dd864b01a2026c6cf8da101da1bbc0078beb0c12178c27084210a412fae1f78881103a35ec6d48beb176636b603e8d4c8a7314e41b54d7f807a43b26becc8501ba30423acc3c71af914e639d8737059a0f743ac875f0fba1f840ea86ab03ae35fc1db864b072e05540ac8247202e001404f80830942127429c85b29b572ffc6d4cd3319cd034e63587f90d3e034c0ea4da580d24572069c73f07c20644312907d230a070c06880e701a60aac0f182451b420daa6d1c82f07dd36861a687c10f76075c6cf87750daa19d47e889a50c1234cc5104d9f89fe35ec6cec3ef110220746cdc07d01f935ee5a78d3317051a7e65c869f0ed635ea6bec3c5182135ee3a981d50c4a0f8c3f28d7b230a192a6bdc6f3004e0f8c31287e50e1635ec6be836a9b2f061433a801901d935f63e08d969af71b8407380d29adf0f8480d4c2f85a20e5a34fcd6f185d109e21387a10d3d35e632d86570f8d35be3b78d6e9ae318140d64d6f8ec207546bd83b5032218941f18d6f0fca1dcc8c281c31af2434c6b8806b06d612743e187c11b2e109c2d94c2f9afa30ba6ccc3971fc2090433a4d59876a35626cbc3b5059a1eec1cb823f048206140764d8d80da2312617cd7b069a0fbc440881d1b1a0752595cb2b185e036c5824d8d8c4a0f8c3f28d8d06d536565c186db150136361f1862503220ed416683350f761f041cb81c3047e090406880ed01f606140518d8b83e609da6c4c07d17412cae06c80dd1655361e4cb90909afb0e7c6bd87271af936167e890c69b0707c48298d81810612726bfc8db20920d2a3d5c7ab171135f61da834d187e33e41e380dd07ce21ec7d188630c9a0a3459d823503220f8c6ac4d7b876a0f8439f82b7047a1b848c5827505ca034c7df85db0fc935e68698d7100d612826bbc5b50c9535c602f90d29adf0ed417290aa9adb00fc21b4d6b802a058a6b4c7830ce9359e02f864a9acb18940ea4d638946126403290169ac3018c10a4d5f884213826aec09b048d356e06d86190371356613a8d5785ca0e5a6aac62507c61f926a9c131035935463a186749a9f1eec33a4d4d81ba03f26a5c0b32375352628c854c96031bf45804d47816603ea6a2c24121e1350e0d084e89a830f147ea4d3d90260faa69dc617037134e61dd80c304f134de3a090f09a670e7c8de88d1121e0de4698c81307d934be1ed83969a4b00f4827414d829a185c0db4d218bba138268fc3b50262030c0d64d1d8dee472a68dc1a109c9330606880e501ce03dc00e80a3025a06b262ec5f923bd315611e8f9c981f221c2fc8feb23bd2f661b083ee96530bac13d4b1f84ee09ec11e82c4960302cc12b4ab983420bfa54ac3b5056e07cc11e82748e731ce439e8674948318248f248bf8c0a22fa3fdc61123d51dde30787768477185c90a418d8746453a0c5c18b0ff5040e0c581028127063404941dd83ba08ea518c3a711c91d5e1d58756939f00c4884499380ba44ca4b8c5f1234d25760178ef08fab0ea43ea48ad8d2207f202dc05b1159159617785648a971a642a5492588222ca2489c04520ad241e2f4862e91cb17dc90948bf83a61a5c0fe88bd825e06b245dc3ab0bf2207c7d5819d22ca14f244fc13f11fd226e2f8811f07560672439c39b07cd214e2f991de8db717dc36d4849859e1dc2422c60f0bda18b2402c1b9227203f2401c617029206da3d3c59d0c611dde2cc8fcc8ee30aac157809522ad1d961da914906011d5e2fc819e8eab010c12e919a8db702c40cf464b87c62de226cc4c909b2178a191c6930095))))) (q (q (q (ReplayFast.packedGroup 6 0xeac4148fbc973f0eac0cb8d951fd62e7a917c2eb072d48b611a828ca453100c914518b876a01848c58082906b20d43ab518b83e2462a915c3b503e204b417f472980be1ca2914d1af1971489e03081c2a44b01840b14d919b2239741cb922380ce42623b2c1f30ec9191e0308646a443083c155521f855e0aa435f921d80c64572721ce431c1a03d473146d188ae1b428d7c3e5235d456e1f0915aa437105c29951afa35e1fe290bd1050b69484e1ef8fbe952b1c2c54a51afa35e075c0c79212a42b02f41395213856e08f42c281d523d70f7c39f91331b793f362cd8fcca3cb04fc0e151cd81ba33ea8e5c159068946e60a3831e9aa718146a951afa2da0fbc61f8881103a2e8403e8d4d19f1469e0018214a3474754045821500da16425bdc07d00fe2dea8d0c3c506ae0faa6dfcfbd0a7a044c6df519d848209d28cdc0db0c3220128c5c03505fd4626167810505fd45d61cf87d0a2e31f0c3f2516d86c22e828b2c87b07dd15060c78541072d1de63bc8250a2c31d0c83e515b8e861d0442050b58e2209da158c2b10736217485a497792ee09428abc7bf0b2117267d180d9062a17240dc5079a0f21b6a8aacc3f16761cec686514f87723cac3ed91f90e863cb46aa87490d6a3ca28a5c6f30fae094c0f38300a2930ee41f0839105a244cc6de87410cea47e438987daa2670f843a182ab22231b0c6aa510f87c218947e886751aca1d0c15948c587c618948c688c51aa944363eb8304a2170e3413d51098fce345a883c39d0db544061e48d5aa1f7111c2c8484987160e4442450f58ba2177427450f183ca37425cfcb9f1a3a2e0a871c4b71e9d43663e98feb0ead434e7d5881f0bf21d5c3e980a30de6423a867c5cf233943161208396862b06247d18863062a213a861c60919cd1ff63fe80fc9b97030c6e550b590fa0fb2859c3b5072e0bfc856c1f1218d216642c883e97672ecc62e8a98a143118c7af4fd5887613d2723c0a320c53736164884e863b0dfc140831c9b8f0f3c0dc4d8383260b3c7df4d7d8bf20eac39b819c9acb039c7ea4d3b8f860d120d4c1a9197130a68de8beb90f2352a55cc12d23c5270672e91b11dfd22d633d81c28ef3079c17f473b81b20f3c69d47379fd614f2213c85f10650d26068864a835307540eb8c6b01a61fe41a4842703520f8c3128191076e1cdc6aa873b072e1de433087bf048e003400a809b21551de61f18c6b01a61fe41a4842703521cdc39d86251aaa0644850865b0cd235946d5473b87c618946aa88c5059241fc1cf875907ce21ec3e48c3f057a3cb46c78eff0502213a39bc8b5076e0f8c31281910e6e1cec3bc8397048e003400a809b013e070c0b185e30a3a36ac27f8dc717d522d63048daa8ef31cec39b839f0eb241fc1f3887b07c606441db8fe10f92115c16482d10ec21f743a98d8f1e62213c45a89c105d61de474549c19e563b641268bfe8ef31a6c34e8f2f1e421de423848b59de619d411b89c08f0702cc72341a983ae41fc1f18191076a3f843128759073e06a41cb82410a822ae46aa88c507d621f47d58783116a195c3698c2905fe0c0409887a29853090411f83b5073e096c13187751e5638f427f84b1185217d425b87d11e421e2c88c825d060522d61cf90450bca1e2c45a870b03e61f4413b85f50ee613946734783848208fc1da877d0f060c0c18081a504b6178c25884ff1e492ae63b0875f1e49179682286750f4618147e84541876a098455c41a9a0fe0f8c0c883b51fc218943ac839f07220b4416781a91aaa0fac43e8fab1afa42046e6904105d606b42f287d30de609e43b787731b061b043df85409b0719d40c280190822360a820c27b0ed609ca2a0c39121020ed40f882eb035a174c2f286090c0a15043e984370de612643b982789b9b0e441da87010de209ec2e98dcc9afb0e7c3ac907f059206a46aa87ad07d621ec440881d104e028c6be831f027e41043254d7d9afa03ea820d07f01a2028c3ac839f10220faa0d4c2d107220f8c0c883b51fc2189439b873b0ec21d4c13a827903e606a482050ab82c6070a840c3b50e1607cc13d489d8352030c44e4427a102109c0ea50a38b363412213cd550f761f041ee82cd084e075c850c191076e3f841cb83b714ba2ffc6998ce709fe48446dd860909ce13840d0842308421e8c18144279aaa1eec3e0862503220f7416683b51fc20e5c12081d7208a1e2c6aa83dd03220ed47f082cd072e09042134d7181da192a213c39f187e297482e8d4f235e21f436a81f3084e3eac8dc8d048a8316cc2a08d70a1031f7439d83dd059a0d0c1a2806d043114e6093812d00390d261a487f901a631ac29c81d4a0ff0d5c6494cc19f4a06ca437c0b110de46ea29cd08103ae1cfc699907f1aaa18941f090a119ce1824851876f03223f441db8fe10f5a324c5d083c51f1e0d5c03e887b110221fc413881d105614e41cb8293038604fc22a818102fa165c089849912260bfa29cc3b7059e330429c50a399260d5c79250a19a6613fc673508197fe41fe15b873f1aaa06441f0823d0dc2462c361912286931fe4069834918d541e641783eca0af3e941f64d6f825a07d417f434983aa0d246b75053884213921a4cd3319ce1cfc6aa87c10f76371c27f8ba114ba1f0c166836107de21f440f8c5d15c20edc6d086d508461dd42728d630692) (ReplayFast.packedGroup 6 0x32466dd83968e1b181c386430f861e075a386c70d0fb50c3e3f5830e9883406c620430f95c2075c68b8c3f0fde0eb41878fbd015e08dc64882cd18830e9c180830303ce044c6204c91846e02bc1d381870f923174416883310be094446181e719220c041e58dcc988331040cc4f97807e43b2701c62303852b8e03e817c95bf185480388b109ee172c2b6430f861e075a567cfb907d92a667dc853c861f1fac1874a91859a472a187c21915321fbc7018ae315222b7c1878acf0e5a23ba701ca990fde3ef40578f971a2a4734701900719f61cb47cf88d89f8b18042704f979f2e3ef610c8bfe9f2f1e2c39b4b0187521f548798b009e9b188c0ac81c28d3f1cb434f4e03903203ea39bc73718b93106213825095331e2c10c8a98976708b47834a9998822a6439b8bb29bfb376c72e822b1ca937be6fe8def045a380a766c13f02fd384e3128fd09b631acc91f4d2381ba03ea2a0c415081e155217ccf9701fd09ae2f98db08433150469186e31f8a086469181d70c1607543718541076a0be4162870f0fb60dac17d82e907b609ac0d642f98432348c0eb860b03aa1b8c2a083b505f21c54382836b059a0f6c1cb8fe106261f5c1838625025a049c7e88d851a9e431c80a834a85fb384c76f91831c1d0be6691821903ae182c0ea86e30a820ed43ed82fd0f2e1e7417c82e9017a0dac13a83db03c609046c286251fa2353c1a590b71aa9384e7098229045e3b326c2c1bf02aa053c6c24f4b879a201274fc5f3073a36c608f819c8a8315046918219076a1b8c0eb81d50c1636c47f08f4b047a360c7df82d10c4a3f4474f87db0e2a1c14134915b0cea0c146aa86c3025a443a74fc60b0c4a3f447df8d83047a0ed47f0879d05de456c0d68d55017a359474f864a9e97086469185410fce0b12540c05f00c60aa22a0cdb11a46086437181d70c162a043eb83b505fa150470ec39105da09d217ec3b504ee0bf40d64a818c160ed43ed8f4b0722387454083049c3b0ed41758e1c9e970ed41cb8263060139ae8b68cb89b63348c6d84e5181ea381270ec27103590c4e1da82e50625384e6f882231bf536fe08f91da9b230ed40f892149a471fac10c4b9fa25600d4007813696b70d646494b1784623d2a10ac00d04292abe058819a8f9b17c43e6486587561b6a10cc21907ae36c241ace1304623d3218cc3ab1f79086610c8319155e219441a81d4960b0c9c6aa4aaf8632086443286e10e7e1fe2432c31904320adc3fc432381b603f218cc40110ca08640e7818f0b0a086443281cf056a0c6419186570cc21afc10884c121961fbc1da8fdf031e1c6c6e590471f7d0c8e0c7823d076a45746de801322b6196c0f9827504e60c8c81542bf857e348a540c1a104e527060b48e9090cb086415a8319106b064411e91330b0a448c6d290ac8fbf116c71343198802086415a83190fde0864370823d05521f7c0098d17076a1d043a18835031e456c0f9827504e61a4c8154835847a0aa403387ab00be004c370883510ca2414160884090cb000c00683b503e609d41398717018d20d65788b6b15022e241e683ab1ab6434c41d47df847a0ed40758ff12196006413981f322b50c662008219047a0ad415481bb06321eae16683408633086415a823d0552039c91b81bb038a064406886e11a2e47ac3ef87ab0fba0d6403e8e1d1bd20c646fe47df847a0ed44c08a8122b62e7c0f9871704e91eae5b58aaf00fa0eac07e90d3103508668d782191971161e1d58dbe8433100410c4549814620d21a2c3ab0bf24362189c263072d0c3e06e8ace84330c3c9148587208a0c4c16683450d72394410c80690db21db45958e60868b161c914830f187e073c8228313059a1524034806d068a27043ef4549839e0ed48228313059a063c10c86c3068a1eac1cb854913811eae09f81cf031e08043d58af1079e06cc41f886520360a1a189c201042e475410a91b10d7201b41898b5b18222c1403e8359028e37a2189c3131b22036491d8b169ca30ed491949c1965617966ed85e51cb90c4e5b587ab1ca227041898e6a8b0f161c61f50ad80da192a2c3d229061e411446282cd215a0d14361821900d22e8403e85871bb542b618783b5118a0b340c8806d029e086433186650cae42cc1cb90c703e204cc3d18300a08b018c91b4e3b80fa38126c8cddb138217961188e648b0f037467c430f987e0c3c166834123160d0c1da9229215a073c3ef85410b0e019c2f28e3b1c0a364407a8e3c9c771f7492145e59bf6396407a8e3a8b0f0ed4166818f218a48ac7f08541072e354c82287bd0f8a054c2c390c70cba1792822c3b502be43848c4830303e640123efc3b5059a063c862898112fe353c3e087bb0fbe15040f992392089490e1128ddb050a3842856c2cd068206440dd814f02aa462c5d082cd076a42b47028eff1cba088407a83971db2098471e50ad859a42b291cc69304ed42b61da8a5d00fa37ec10f8397215a37c2187d229061e48e2920c9050db248fe35a87e4a47b3eac29e5099a132435c13c5239a4722d6c608923b80fa0d647025239992648e45d0430fa45248ec91b806100be2cac6498e5d1ca20c3c72c523ba46e359e0308d66a473080c1ac8efea46f0ed48958733010607c417f9235872209ca68fc6051a3d48ce0f9868d060148c636180690431365629085e29053)) (q (ReplayFast.packedGroup 6 0x86416c82c706d639ac0d487730fb3023470a47a9848602e45b241b38806034a07bc6910d1a0c12069c2d9036603dc1b187a901a503de0d987d906d5034e68b87d903aa09343fc873f1aaa18941ef81d7076e1b8c7f081b3069a0b640698cb907de220440e8fbd1a6628848618b2b1c2233e4461877901ee192c6ed845509e23822461c5051c1503de1db80d11aca03dc0938dc88fb310040d947d58c32036c7a547378cd219843e342c98b5a145c129c421203106ce68b873703660b2412683d9059a0edc0c7821903aa094c3c58625072e08d43ea89a5160228823eac1d50ff20f643ea83b7031e0b343be873f1aaa36a46b788c284a71f54166877d07b20edc0c78303025a049c12988488fab0f640f0920903761eaa3bec15521c90b2616481b30ff10b263ec81b30e6e093410c877d07220b246008c9519760f140ea835710e6220440e87d50e7e0aba3eac2191802093406881c1140633a2164c77d07221d1c3ec81b30e6e093410c81d50e7e18941578a030faa1e2c1648dab195630a480447d5849a280c10c8dab0fa9280e16781e509661de45108d6483eb07d418242c9859e07944d28d65025a0c1401b82c88fab0b3c0f28bd3140632ac6b2877919462fac3ea49038d861f1a3bec7d903661cdc1db818f049a1cfc7f0839704860754312877d060604b409381a51fa2359400e864b00da0ab23bec24d0e7e355431283b7031e0e5c1218fe104321df4481865d0cae34bc3e3812d024e48146b281c292071df448142c99de20b2470247d983661f6412647cf8fba31020d9cd17049a1cdc1db83d3031e06cc16687cf06060c04096812703be0e5c1218a5d003a08348e285408f9f06cc166824d07a61cdc1db818f1df61e2c0d982cd049a0f4c39b83b7031e08643f78397046a3394337865d134a295c3d18d470f9d33961db818f059a0e5c11a8b5b0a8245543ff8bff11a2230c3bc8ce50a121be479f4b5b83c607841554903a2aa1e8a461c3b7031e41440938849803a090c1cb4541841a439403382ac84a719747c641b39a2e1cdc0e287ef1f7a06cc3938b5a8367230c12683d30e6e0edc0c78fe1036618146a98131209e40ac2a0884883671cdc3f7824d07a60edc4618fbd031e07141d4824d1926344c59d8d050df20f340a385f10fa6240c4858fa310be06cc12980d1216d230e39b87ef038a230c3938fbd16b7344c59d8fef19f1230e12683d30e6e0edc3f781c51f7a230c1c882af055601a45ad90cb1aa52d6e1268391055e0aac034902504321ffc7588c9291873ef439b87ef04322d6a3e7c3a90df2230c87987cea2db18843f24eb19a262cec37c8eb096b745543ff8b5a9e573cac76c824f1c792d6e6898ba10df22d6c7955155876e354c098901a840b0abc10282aaa21308bc702505185fe34bc0fd4eb1828e3ac239bc1d70e6e345a77dc7dd072e310615183428e6f3ef477d824d07a60eb40e78191059a1cdc3c58ae1015e310239bc7371f793bee68b8fbd049a0f4c10c90511df6442457051238a2e16b430084210a9944260578e3d16b62e8242cc0db10b242ca86cc155029e0072869cdcd00da0aa285bc391055d42ce1e68d5aa0a31e2c39bc73715c13bee77d902b807600f41824dcd9b9a0aba77dd0ed018a003412191ff1b9b0aa46c7c6bf22b92dee30090508f5337340698b7a861f026c3d442f78e6600cc00680c4859301f45a7424d849a086418783b91b1e0b240c7860b03aa18941f187e705863bec1668397205606b417d82f70fb61ba4123800d013644ac325918506621f947ec82fd174140ae1878d8f03aa0f8c1dc82c9031e3bec1668397049a0864312834d01463f9c3f283350c96034465c881190220fba77dc24d1b1e0daa6c9ce0b1cc203d47204d8f8802093255cc0d123c90c3e68b82c9061e0714126834d05b2034c55c83ef110220748158c3e9a8f028c6a94d3b827e0d22674cd4719d12cae1db87af025a00cc0d64ab985920c3c0e28cb88f5f359c04247798c120edc55c45c9a2561ccc0d6430f8f5e0932164cefb049b2cac10c85c90fce0b0c69d83e3061e182c1db818f049a0b341cb823517fe39ac65c839b07de21f442e8c3f078e1de43ed86f304a509361878d3b031e0edc2e483e3165608643f382c30c162ffc12687db0de632e41cd8759167a41fc43e8d8f1b26217412982c9070208dc61f424d84320c3c2e48b2b0fce0b0c69d8bff07c60edc0c7878b21660e6c3ac8b3d20fe21f48e78779046a09341cb82ed1db142ce5958cb8a08b147c2f147799b261e2c42e860b076e363c8e7838105921de40d68e3d03fe093c76c4ef19de22f4a69dcb2b03a92cf61cd83ec96571fac2e4d0450b921fe242dc82b02fd172610c9045187e0c3c0e285c9167a30022e4c30f038a3ef41d48c3f046e1f241eb9045061e0edc68986f90b92216c48191bf0fa6028c2f88d531a09172659d83cf03122cac7d185c9109e06cc8aa8c93059204fc69d50ad838a1fe2822d109187e1fbc16c81a90fde32e482e8881103a40ae6678cf900fe3532510c18f1fa21824510501b9a5e449417f5015a37a43cc7cf4d2f85fe1a6c1814d1580de058a3bcc3b7014606843bc4cfb859a34ba34fc2370d3d094e180839703ce08d41294b3d967a345411b80d90d3e33ea7f8c3010d2e3e327cfc0b30dfa09526e6c07d1745) (q (ReplayFast.packedGroup 6 0x182c3ed528f893a103c2118674a51b0e441668dbc859f001c167812b20a1354e1db8d529deb146c77a528b80fe0602944c4691ee533ee0c88cfaa50f1c3c5f552818bda23627c1c39d033d3de69408f7908ba3e0a942c1e304e94a0e9408e231c53116c714528188c611a47b64c258bd2179c6124edd9e4e38341158edc949b17ac2f38a4ca49f0edc29c90f1249d49fe3798026a4fb1b14908527b9c16089478152798d1a1a441804cb58bd6179c65a4e1d876a38728fcc3b923f21f6a93bcedd1e0a08847065275859e0b446ca5273876e43c4181830103be14e2270c60909c149c63098815036949be166926d87ba0d0277ac2cf1de944de34b9136a1c70f241f6504d864e0ab2804c5eb0bda17a45644ccd8b3a169c66640e9800a000c0744d99876a366256cc5eb0bda179c56c4f61a1c63d827e3c81f14613c3e7be8f8508c638b2773c3dd0fc935b634a8d6c9daf0f743dd90089d9f20e40db42598c2609640db4df9879241326abcd4f0fc90bc61788d569be70b347e34def9bf238646f98223045e37ba70ccdf90462089c6f74df39be608a47674df99bf2386410f822b1bdd386678782211c3137e67738ed7044a37e2935c5a716fd49a61c88387060d3c1e9348eff1e0e08c46fd5269a4d2383c1138e04a4d308a41128f28a2cb3e8c8b252678b46169c66552658c4e075a3d5c06700d21eaa931c39b073e26b2654c5eb0bd232a2930c16f1c5937461db818f1fc237441cb525f9f720fba92ec6630cae1e8a92dc2031e152b3e1cf8acf22e949662d18b34a4af184c1e492558c5e20e40dc4d5d876e063c3348d5d185d494e2d18cb2a4a30f146094cdf8bd617a42f38cdea49f06b400e85d1022149369228e0d02ea3a3a925cead1c1a05a47475249911618c2923c59d0b46340a922cf271c0a05dc745446d80fe11b23fec7fd07dd490e30785689cdf167465b4e4b9cde385c07a8e4a9ad700346b54427816a1bec213523f832248fc0e152398bee06328c4c78b231121c61e688709f4f0e7c7d35149a29248e433a523f911a0e5a1adc35b16d62d841a78b70a46f18142a74335866a0d9a446c33b246d11361e2888c80bf017c2264901800a240291dc005000603aa6b4cfd11ad2178a91cc185003203a291bc10b24671e1416b522983d22dc26e5c3bb1b9548562fc9170917b18141dd80bd1179483605882f90db548260369024a3cb088c71751cf81b2201256ac11d15a940c68189158a39b188c88d51cba25600d4007813a85c70e6417151c5808209ca8dfc1bb0b1d462e1cf87d290e320f4438918aa37308dc1d08380a35f1c4469c518b85960d4c8dc518982260b8a8c2c17523b5460e05e81aca2e30d746d1818ca29f0ef41cb488d869e223283fc60109d241fc2735149802e004407450f3813a12c2861c7050e2a353a85bc015001e03b283fc4210a150c7e1a9831ea0f319643d241438c02178c26585548207050c0814da187563682829c1691c09413e3c3851f05ad402616a834285c30b2c1704ff187b21b827f7c7910be204844364fe9800e43427dec39d20f12b560908ad49e9b0e9468e4125824a3fac4b84f4b86ba164c0c64f2b88023cb2439c40910e53bee06d823a9de30f748b849938a2214ca480c00301d923961ed8f4c884f46fc21388e48f9f0e443e7487380ba24044c9485b90b620c218dc51b0a320b5a187c3c510e50806152830e8247080418d41198232048c4034eb186fe0942485c20d055121be437890a9cd708f47ef8e5184ea00f44564829845e3ca2147c11d10510a2e14783790515393634686d90cc61e9271ec69104ed376e27f9052911b48344464bfd97fa3a2a6e4c6b91b4904961d185f3024a06726d7c3c507d532ee1d585f9103e3eac65d4dab806a04d26d0c8651fd634720a6c3cd0299354632b87a499771d5c7f487d2992b01148364bfda25600d4007813486b72ff4623835b18e92ff61a8835518952126003800f0105093620a840f0a99086601e803b05fd07fe7248e1501ea39b20d4ce3d1ca23972096c7411aa1034e6d7818f01a60ee41268dab03aa0f7c7f0860b03520b343128fd103fe1f6c6ed81ad025a049c65d884902aa192a0ffc18f0c1618947e883b907be0b343d88fe10f3a47e46d087431aa906a66d582191b920b1c6d7818f01a60ee412681d507be3f8430581a903fe06b4096812719760dac3258e3d1cba16d472841ff8772182c0ff87db06d632520ffc1a9058e063c1dc81d507be3f8430587d706d618947e88e4d035a07fc1778bfd0f62453a726c18f0c1618947e882c707720f7c7f08c41229214247924ddb834237026e4c7e701a536be0eb8dab8fd6034a6c4c003026d35be1dc8ff10fb5351e73b8e4d01ea38b2674d09720a133961818041060132ee0e08fd11ac932560d081d3060907fe0d681ff1e5531060d0901a9803006400580c497d70ee43cf86030fb52cae216813320312c0630084e90bba155252bc77309c9273e01c84e4934b414401b82fe9187115c4e741b38cc61b620d4d07f18ea0d645b840d39a2e093446183d9059a034c10c89a5032206cc0d481d7058e0edc312873f072e355414983350385288633286bb1b5e00720d4c1b301a6086416c82c71cd61dcc0d4808d1742280e03e8e14934b06cc0ea48c39a2e362446145bd8b7a15b2461c1b301a6) (ReplayFast.packedGroup 6 0x349e0dc8d5b137303644dc4a438b7209f2517c35d07d521b6436890f06ee34f2512c40f082a48da50fc3bf035927ee96b8f2693cf063c3058fd0905f20bc0ce49d9873e46824e9c2cd06c60f441a049bb915218c24d3c11f143d25e609f81690386034407c443d922a10f433289790cba1b624cccf1b09e2396a4c0c18f0bfe4bea4bec2b51fe925e62078411122a191424c491584fa286a46ac61b0b1521de43b8a250dfa269a43bc6f70df22662395cf491e6918f630d858c8bab0f4c858427d8baa103c208827d083e18f43b6872a8ef74924486472b881e104413e872b083f3de4230846b08ce3dba13ec63d04fa1db43bd841e8fbf18842f1477b8822103c3ef867388b2117c712463d8ce61dea20fc411081e38a213ec40f0822115c332865d04fa4a0c36b8e3484fb19743328457082209f422c84650dae38aa13ec457081e388c339850b081e09f4339841f08b21184693863c8fbf387c3c6c4651c55107e13e86730822107c694863c883f09f4339840f0822107c31e427d84fa1dec31ec413082a18f23bdce2d0822103c7b9845d1ef909f6208840f083e34b2092c613079a3b3a08cc119024a190c208840f2606191413e463d8c7a18d42f1472b88ae1bd6332865d0dad19ce3958411081e1bd225bc4690fbd049608c84570026002c0448125023212dc33946f59c421164713467388ae199432e8411081e3884713845b0ce512de09281190dea12dc46486310e57119c97c44b78232103c40f8fab096e1d5c54680a30de6139404089788deb04640408980896f046422b86650cba104420784b71ed6118c339c6dd23b904960928a5c8c7f3fac18c45d588ae16820eed2ad1461049609285d503ba232440f875701463eac54686f30632044c207853d0f162c0452441dd8c62165c0ee8a488bab046422b85048b43004c00580848a5f165c294c8c90c6111c61e792e2824b046409285a11b6618c2114c2b7211d046608c822914b9049609289d88453190c31f8673045214a497d86451b8508a600581970032286c8fe80c70452287c23880b10a0634d497d44719b42290a21ec4110026002c20785030106126a114ca1b045216c49684405859a0d8c45d4229823229720eec40f082a406497e8e70823317e46cb92af145619cc50d84050826103c46388c9119a234c4319007103e3eac297881d11e20c643ab853d151a044c05192eb0f161bcc444888f16021394274891509fe17545218a2f181e1bd4052861102321e343bd89d312fa077406e872d051603f4114874c83bb267c1d581870f9226ec0ee92db0b0a21dc4fd83c513cd0466342847111aa046439580d7087a13e2957c673255e232425bc81f1f561d5c25b8a8ca55f17e46cb51438162450a738c601049936ce95788c88ce736cc2fc8a5d1ce2028c3398db314ba02c42fc840f145628e427286110de618bc7fd8a8c8ce719cc6d98a5d0bf239c63ab881f1192365e980862e8ce702c40578db314ba286c2fc87cb0ce619ac332865d0cde103c51584ff0ff2299c51c89ab07e2232496d8d97138e1d1406e872d1ce136ce322840f1b664c0a8fec4fd23f94c1641888af0a6547f62fe91fc93b3034c4ec53038c6e18fc7e853018c2228e2529c59d14a54bfe2d18a489fd73fac546452f903e3eac18c852f0a794b4620784150bf64b442a792fd8f16044c6be52d1881e105496852fb8c3a3f428fec413081e47f427186f30a57028c1a245298a5214ac6be52f98822103c2308f6a9b3f00cc6cf4f499e920cae2b38eac85cf0cac1734b5f8dca1ba41574a7f8242047453f4a7996be047c53c52f787521be42f587d2a5b70ad496d52eb8d024baa8c7c54f231e1542837cf3d045a3c92492c045124a41ba97ac4450b15123e247808ca5e7019427552f18b622e82975c02d25d54bbe1148b7e8d0f0104343487383b621ca8bcc67d08d245e2976cc7906ae327a47cc8f921794bae25b90a6a5d31a647d752e78dee08ca972c2eb2261216e08f885b04d54b8e06c92dca5c30f2430990868d3f038c34f52df87521be411952dd8c2617ac92a52db875e32ea6abc3d91aad495e06d9256a5ab047c18c88a925a94b6625584e6a17b1ac485e41ef806207ba96bcf2f0a523c8296ac59910894b4e40f8318a5a317ec2a652cf843e37fa966c1e906be3b62965c5dd0ba61532964c6010a9936260078d88a58f051c1e68258a41f17fc0d64faf8bf616ac7d746298bf218a47fd853ca327483c8c9871aa58b0e7c37c919716794b0e3a588f111994b061f29264a57f1c4c3cd87da921325c43c88908a0e701a48394aaf8bee2aba69bc2451a6d481e1d19206a57b0e5401386f3071209e20d5c05d03551dc65ad8770846717ac11952bb876e14e48788306a5733d1470682291e094ace1ce92b28ecb1a343b2527d8822078493e52b78b3a2fea412c301104a0bfa95ac3a90fa14ace2c9819ea563382c1108f029f8b15147e252af903e226a956cfeb23794aae1e488029f4322ec3ab83911f414aa616887990f11371e06c8dc6a54f003400180c49d9f3b3c31752a58aa2153c3d0803f086535b626e8d6ca5470c9c2c54f19845e088478c52a19e8a38341188f26a53f3de4714ce231c5238d294ec5dd0ba6154294dc3b90fb54a661c5838306014a5e3189295a1060fba949c2d121994a160ef9284a523)))) (q (q (ReplayFast.packedGroup 6 0x1c72391d1b910f91bd603283fe8cdf0d74711466b8a2e16ac2a64665835a153c2a8803f0d32132c219419b823e066a32ec00b07b208f416685851b06065495e8219003a1eac48545a187ae45b2286c391070e0bfa26ac0451226423c836443d96c60d745b9441594fe29e2209c413172616745c844138b46166c5cd441180161a5c025424d801607ac0154021800e440a009c00b1dae04b2005c91b004224ec00585970026093497f40138016165c00992ff02622892009c00b0cba19bc52987a50c42279a005c00b141e0084313893b002625a41e487fb14710086313800b204100661cc8a2e802729744e3800b0ff218944f3400b887a297400987eb14e217ac00540138fd60714738400b933e002c21e8a5d0042004c00c80eb1b2e1304209841112c6252c4ac872d080639a2208c62f118e3e8c20884151a4e49c41e783cd027e26c411d89bd0c421432209c9551372256203cc3d100f1103e1b1906084fb0f4c15a86e082cf051c09240c9904218aa005c7eb001639c203cc36321cd002e3f5843d0016059c03c89df143613fc51c89ab145630a4538400b880607144d5843d14ba059c52691cf11923eac4638fa30cd6197438e800b003209f4207887701921e0c516440f9a6a188426a427da5ee299a0b3c167087a297403c89c70a11059e3f5899f038a181421e8a5d0cd61974209840f0e3a13a40d08d2d144a1e2c2cb827d240218c446388c91f463eac26a85eb02ce1f444a3899d06de1fea26ac96f147e3bec52a427d80f210f428541678c0a104c20784150bd60ea495a87d30f161bcc6a185548113100c2008edf1c1e08ac794408791c6248c10f8bb280f326ac0438413081e01e427186090c0e39c203cc08902ce299c4c88597010e1fd4209840f0016006406284e10de610f452e8a710bd60ea403c863082cf1d1c26a8089943602244cf86650cba1b5c5214089810e267c0448013019d0226209840f09c63dbc2724087935e1044009800b081e02240b38f811eee021c718845d04f9059e2d0866b0cba059a2d0c66b0cba168439187f50e3d168604489af0822103c7c08f771f16116c13eca15132a002c00c80c91c9d02264d7827d01121fd42d08a06811309f44d78013001602244c0427d935e10f452e86f50fea260413e859713e51bd64d786f4940f265450a86fb142d26be3f5840f082226bc24c8597087a29744f9ca71145626ac980880a935f19744cf86650db1269e2018f3e933f10f44e38a5c93231044009840f0e66126a4c0ca15132a1bf450e495581ba036c4a54935a562008a494c5f10a22048448449239dfe088c79440218042246e52e843d8c8610f22d0c5a1148518e6466881d01fd02260448a4283a326ec9034021938e008208cc3c9167900864c089af03a204642cb87270fc2008431c8a5d1f8e1fe430186070c62232440f8923123624a451889a71f25246e48d899f023e3e4a494c93514d62452491c923132228c44f940218b2e3c6c7e8818f0042300443b87e914ba18c446988131252281c4c886fb13e524a6494895512c61bec4a349558792384c59e891a925324a470989549803063c71a498183a23dbc78d89af180226040ea4c0183a219ac32e871f02323de46008a5c9ef307447b78f1b135e3f6a7b7c66b0cba3dbc38f4d818c2218aa535c9350df624a24d7cd810fd639c243bc87714d626bc37d8a2c980319046004e358016104c2078019018a13a26c0c981023236042dc8981031e18147e886210b6d360626a89811fe907460e8818f130238d46c090b11ef136060c78d810c0a3de63f08fd09b033de43358981023219742d986211fd604644c083bb0cd619943a282b5031e16cc3108d80a16318242844e3583a226047e34d81882a22747ef493f878e0fb226ac6650cba1044009800b081e13520e8c93b0232190c33586650e8a074400c800b018e075c11e866b0cba0ebc15a82790fd61c6a0e8c1d11c6924b631387f883a3181c78d81d0922b4b0c31844d58db2360208cc43d2162075c8588915087a19ac33291fd023224d43a284d51e36073a26ac43d14ba24b430884d509a6181c49f92df12fa246a08cd1fd2162245421e8a5d0cd6199408c92830e8a28fc8f789af075e0ad491b8f1b09aa134c7ef5283a3fa42c43038f1b246f10f40e74427874e109a8fec43d0a1224528e7cd970c5d42c648a843d1feb14243f08d349f8f1f847e34feb93ce1c6a48ac6650cba104420789150db212627e3c9e70ff13de6209840f0c12030c27145d5856a1752600c66b0cba104c2078c0109c613947b7c6070e390936302824c9d0f05d47434ecf873e3472712c39906ba36ba711d2ab1f4a4862709c5ed073a4b82521c411081e290c8ee845b1493118c7104a438822103c7b584b71efd27be2ce814904b1271e3f389c70bd629c24e3ce251d9e271c0c786091c2628e492b8968938f28ac71189c693bf115c52149c794723894767818f138e384c5388969073e4b824e3cecf0c0a1844712862f1192234c7d58813031e29c452491bd12e226ac4ef89d913de161482e89c69e93420c1f54f359f8e232278dc1911c253b3e9608e249ce324ec71ac11914e138ae39384f69c531fbc9324e258fde283a711c5eb0bd228b26cbc6110c26256269ec0dd22b134d60c786091fa134b620784150c021552694c3cf239d) (ReplayFast.packedGroup 6 0xecc13983fa90a706446a147a58602297a3b8c3ab0bb70d541f5452d903e232442243018bb624dc2968a6d0ee21e940f081e510a60c0447f83830f860d0a47fc1df11fe263452287ed13d123fe1ce83c51b5e28bc54c485386c2260a3d2ca6d0bb624dc32f8009003619c44b0477194da176c49b865f0012006c338896114da14b43b889368a5b0d342ed89370cbe002400d867110a61e9409a8faf11fe14b2429c853228914b629685931495214e49b85db069a0644333865f03c619c40f283e313a21fb48b589c705ea25144d68faf10a514b61e483c512d614b44f849a18f1636a24b0c7a5026a3ebc47f4945869a0ed45318a4513511fee2fc839d07da28bc5674771876a0c0239acd55053e192a2edc93714da176c39a89d10bf228ac4d483b522e2276a39ac9d106ba276c1da89a90fda303c53145db8fda006c008815f07ca1cd43fd834d0bb61dc23fdc5f9073a25941e48e231e96275239ac7fb0632044c39a878b0a7a243c40983ef003600440af81e1069a49bc4ec89ea8ff7006c008815f07ca078441b890f151a368c1a6926f06020ed43fd473583be0c1439a834d13420f244b08945148b497c44349a18bf20e741f5887d1f5626847118961258a251247fca4511fe35f239ac1e503be1cd2517c78b10fa28bc182430183ca077c18092fd05fd26864d08887149d28ae2fc8a2a93c30d3c1cf8d410fa11fee4f083571b310dde3fd83771fdd37c630990909ba717ac8ba4a9995320faa4e8c19113a1164e1ce85929ba31b940eb452d87b607840f281590a59253e1e483c5129d371e2f5862c9b53044c7d74d5f850a3c0a497c5a3142d214e6d1892f10a624da497c92f18ba292a697c5eb159d27461f18fe091ff23fc69789d0943f15f42db49cb8c16287a3b8c771139527864c783571319272e4e5835d13c10fee1fb83fa9aaf13fc6af43fb87f6355a6ccc9f10df227a26abc1e303ca355c1cb4a45948a276a6bdced91c0a088477f4a458f2229126abc0090022005c0c780c50055353e0f181e5075e4a1493f83969a870f541d98fe09a5f047449749cd84a6068484942bf82960afa48fc2cb1fdd1fee3fd897091ff047c090891e87470e8c7a547fb921e204c00c477186a60d5c4e646e5831e0efc7f045db83c20794936431f90f616ec47f43039bf20fba15fc2cb063d09c61ec823d055e063c1dd839705a60b5420880b7017a00720f5c73f0fc9012e02592bd07a6360c11e83ad072608643b88d4f06060bfc89681eb1502355c0ef865d0fba0afc697819104e21fc409680d30f322e745b68af5171a2e5c1e685990ff509c62ed85df0b16190c371404b87a6360c11e8d7b00963e740f98d4283f307e46f58eb702ea3a120fcc1f91bc605bc74841f982d605a470a404b8fde0f4c1d68d4f1af609c418287d7047a30bc3498fbf1b32189c02581f91b061dc4060871b0cc24a320fcc271060a1a4c3eb8fe11b061b943a981f90e36267406181ce80970abc02582a89b3335ec6a78d991b5209c48864da987a60eb46cc8d7b0b0a3efc11e8f9d1c3a1f6c01e80570c1643440638dcc9b3308f46cc8f9d03e635ec1e98d831a8700f46a14d999af60f4c11e8d4f1b0609c418286931b3203046a14d999a9e35ec13883050d2636641e98fbf0e361984372928c9b331fdc0694d9781fa20843174d7b87a60eb47f0823d04e607c46c185851af637344ce908f0d2e353c6cc8da50cc21fbc3f587f11b2e1c6a6ccc3ad047a09cc8478697132a09f26bdc3ad047a09cc8478697132a35ea6cbcdcb039d35ee260806904f9353e11e83ad07a6353c82392bd072d355e03580710551353e11e8d4f1f3a0eb41e982eb072e1fc43714d4f8de6009c2c283d3034208f46a786570e2e444c6ab82a89acb19cc70f4d57818e4572044c0891aae08b48844d579be208c476c4d4f87a61bcc013823d0076360c6a1c9950ee12d6e1578b5b1339031e0068003018d265e4cb81b69a6b0b348724d2d8bf6108480785b10bba153a693c5f701624aca600c7c90be2205a5d9c3c920ae371a5cdc615087613e25c8c79f1ba62faa53fc5e925c129e644083ee94e33e943264a6b80fe060a533c82101f929762ce862c94ab183c50b4a538a3e05442c74a4d8f7e1ee433a48458b3a2112521c6131b8d28fe1cf919707d928e61df860b025e478a208c23d05523f7c2088272945f044c9694885903e3eac18c8fc90fa1164e2c9826a809f0094110804f110a0c42137c26304de0e5a516c913226e1392515cda323bd289608e835d1b46066250ec06b089d286e96e836f0465285e2f3862c942b109405f84e2941f1444307856a887f186c21f403f807e35b421b86990fb5281e37380990961002e0058fb093e7002c6ab49e7801649ca4efc00b2575271e0058d98937b002c8fc49b9801643c24d8c00b249d26be0058dd08a73002c29c49ab8016430a4cfc00b21b104b6005812c933b002c6b249958016456a420c00b108126460058d7a9303002c6a7496f801636a23b8c00b0ee107ae00581ea8097002c0254969801646a239cc00b0e71258e005920492b3002c9084955801640724a5c00b218d251e005908c8ceb002c33a401d8016007249dd0370cc212c2491c54520bd246e01d9114921317c4484490b807210c2471c105236d1e0e345878290ef1ae490e47838ec6)) (q (ReplayFast.packedGroup 6 0x22b2490c23d05650e2e1c58fe280371bdc00d491d9d6a3afc2ad8eb88d271a4c373801c801300245264271801209c232ec0090cb9004e0048012801700240054919801227ca429c00913bd1e9600489bc8e730024947471f801226c2372c0091ad114e600485388ceb00244d546718012267a336c009144104b6004812c8ccf00244ce465f8012260226bc0091b5d0fee004896887e7002439c43458012258a0f1c00912b10786004895483bf00244a3401d801219d200bc0090039004626b868920f500260048011068a020c0f181df03c2005c17e87ed1449078e1fd83f306da197c0f181d503ae0edc67d465f87f60fcc1b543fb8cce197c00b81e1068a077c04386d90ec6002400883fb010639c21fdc345002e078c0ef836106be282c4ed8f9d07f50fce00b83f313d10fd60b681791d4d0f060b681771bcd0ece30d901686ab148444e4345868a25d41d983c1126e075c1a28975078227441d9893712fe261c1db897306ba0fbc441888b1e5225ea1a2c1df002e0fec1d781e304ea1bcc1e08853130e0d540518345038a24621e0c3b3130e25041e0897507920e7c1f6887b1f46356c4bd43c1802e0fec1d781df03c609d4379802714890d5600b81e303be46941fd431594e24172127c71f1c3d006e2fa8a3e802f006c12787ed0572075c0f181e10036093c1f0801700221dbc15c800903be26bc041836d1bde260a181c61325bd0c062f582bb8df23eb2127c403049e0ecc3fc424f80360f847db840307660d541808a0a83cb036c30c830280370c5400d82bb049e0ecc1e0840313660c541d9840303ca0ecc12782bb00360c541e084030cda199c32f86712292281433686670e8a27d432290de878324dc4a783c1139225ac4f880d907873e3c0a38cc0878324dc4a7839f07da21ec7d183c10b76259484889ea87830e7c1f6887d1f560c0451f86f31dae030c5318d1d144d0c56127840322fa27441dd81d68037100c18a801b03ad0c5618a824e8037093c1d9801b07fa07940e68315831e0eec1ee8fe080370ecc00d81c903cb24dc505401b83c2004400d81e507ba266a15dc24f05760c545054355831e0eec7f043158766093c1e083bb13a2063c7f083dd06aa1fb40c783bb1fc20f0c1cf83ed1106222c43d8fa313a20c544af8f2907ea26d453f894887eb290c4ab43559392261c4b589f101b20d5418186130fda297a1e0c24f05760ecc517431581861c4476b424f8806093c1d983150782254450889b314863e8c4638f2913e90f061d9824f062a498c1e089c9138625aa1e0c3b324c6093c18a85eb13ca184c92b8bb3136d0c5616183150cda199c32f86710fda3bca18ac2c3049e0ecc3f68a5f13fe0ea44af424f862a093c20182c30fda27fa127c3150782093c48e81c51365093e1e0831508062484519840305861dcc3b5898f0022077c00b80ed049e27d21e0c315032e100c4ea431587ea0ecc3d28937137e417443d8863134608dc1e380d307ca0b0c008801701da1b941f189d10c960a341e08727062a0cd46aa4937838e0c023d2c7a5038e297a1fac40305861dcc3b583b30022077c00b80ed14b20fd44e489ad1476093e06e8e371cf6093c01143f5946a17ac1d992630c22421c1e3898923de0fd449b4a598012005c0628a33834e27424f2c3b312a225ac4a4905d1106222c1f282c30766498c4ab8f290fda257a18ac3b307ea0c524e1c61317650c5600881e10036079418a899b86860d043e1815e862b253c18a495f937e257c519861917650fd61d99263038e29642f58a350c22421c1e389c2862b498c1f6887b07ea3d2451d89b713ca255c4cd87c9046e0c527a4d26307da220c445887b1f46356c4b58f290fda257a794c5eb07e13c6e30c80db1f4d3b7e1da8df29daf078c0ef83bb04f53a4e28b85ab0b1d39c60f081df1af539a688e92a29c9f181c3ed4e3585a64742343c69d0d0d388e15b8fde9c3f0efc948495d800e000c0b1405b80b644d44ae4e1d8752497c3e9431f87922cf418f92c48a5b14b49034e19a0de008a6abce9302d2385a3e7c3dd0f9d283e3008d568b3316645074a158c122852337c3990cdd066e2f9819a9c270644909467388c219ca6fcc0d11b2510fe2d5843e94a7188c52941eb87c207aa207c3d1081d19ae2fd866a91c700ec4714dd18c0e4afa0f7c68903dd26461c68990940f13345034d458e0e3512179c2f3034604e26d7c191221d0c561e5831494431b0c5104d85872a361244ec18f113931061db8c4085630f1c1584da9872649d26ccc38b251911361cc844c9a9f18547ea431d87960c723b2c68b0ec9350e1a68e189a8306bc31381d50fd629b2698c2d50f112a661df80570e32030c6e59121163d29b62f58ba8949f08f48d748ab878e16ec2df84f710d222ac1b88d3094973d243164a4583c607941eb8396945f0c040eb4a2b87c20e5a512c6670cbe1b624f4cd4f07f526361e289618c22421a372c9bf01ba28ca1fac3f501ba036c4a443f5936e03644ab43b387660ef44e887e907ea0f5c4c643f587660ef44e8896087671fa40048017076603140d386e507ea27440ea43f587ea0fea4d4c0dd25010ece4d483e307661fa46e849d59242263c8f789f4935325841d9c7e910a60ecc1fa898d8dca073a4b0c7e903a90bee17d8366928b0f641a548ff873a28921d9c1e303be) (q (ReplayFast.packedGroup 6 0x3872205c40b12ce0714506898707de220c445854a8ad70e7c2f5886d1ba510361f8908313b1102e30987c90bd60624205840d1046231c2a5cf29146d13ee2238980880f181428b84fa8203145c302854b0f3e2fac0988d530202155209ec46d14b604f449c840714de1fac2b548b78c42145c1f183451aaa070c8e688438b2a16b4893454b8c16145c3cf813109f716b42a8440794a206dc27d8407141a07144b34407836e17ac4b3840713ba210c2a54407880e0d341ab89ed11670f8c3e18a90880f101c421c611146d1a560f587f88c2f147c0a881271db513ee30984fa8b9b11b40eb44098812102c298c61109e913ee0c4840b081a1f242f588171192371a09ec13d1271101e2f5839f0a6104f609e81b7080e13ec2b5ca0d130e4a5a2a5c39906ba14c6206840b14960dec1be903c89f705240e2895b0c0a0ec429881ad0226354c4a684fb0c6114c60518821128513ee465882b12fe250a203c1b70c1e1024206856b101a232c318403f877e182c01f89cb0086152c21b86951c3d04f609e846d081a102420584071262245c307861714aa1eb44638d55200e22c4393856b027e192c06884fb1255101e29885cd080e259a30bc40d0812490c7fe8a54880f07142f88927080e103430b8533067a232452a846d13ae11b40694617836e183c50b85f10f921034204840b118e234c4588823102615ac1bd837302d60fac50645cd88da1034204840b14c225b43078a17118e401c458856b0ad204fc3d6864b1aaa034439384fb147914c60db860f0ab2179c1df860b0a4611b4203840d0816285c2d988c711920cf4299853102261e2c0d68e1f1ada36e46da8822836f11b452d413d88da10342058189027a185c0a48983116622dc4068843036e0df42e685e714021fac530446d88da267a49ec4ab003922660ad834690af3eac40f8319134214f229bc61b1d2511be3cf805688db1fb45328899038e11bc51b861f0a6e28644f683db08da294447281590f863bc432191270b2111be1e28537080e10241ab8a19127201fc1ce83e71102215c23786c91309226644c896688db18542364899931228da236c40d0812102c2cf846d1132401c45884f5157215aa499d0ff089e195c0018432924f101c20689710f2242ba2a4c7ad0ad111b6203840908d904f630b8983027a4aaa29bc99b0a6e140c2a4899f09fa288c4c781c7126515263f48548914f052c2264549933e14dc27e88a7127a1524493493d838e266a453c99f1336263c49e839f0bea229a49ec1c7127910a62149200934705643e191cc8a6f14dc3f48a6e933b17cc08f93051d3d14de29b89ab0b62165c4ce8a46914f101c20586f72322347229bc8a71346267c4d6899f0bf226c430d88a7080e10344b38a47023e3a7c418881f115e21f429b879113ba0f8c82e89d9138a27b43e18ef1059a23940ac82a7069526c645389a314a226c4523859b133926c64cf89ad8a5615264c78a288a5710842a4878b0dde4b2c379852b212526ae45389a392ce071c49c499f8fe228324cec5f9080e103408f93051135266e4b388a78fd2229a4c7c4070816441c2fb914293130f2430c84090816036c8198d5a9167185c0c4840d0816166c60088b2914f229c537498786c22612459c8b31305229e4538619146d229e3f8861d0c8606242068409081626244c789f709ea17bc453813f028e052460089e313fa261c4fc498f81b627da4c4cfa701b628da4c3c7c32235260e2068409029215aa4c0c62322cd25fe03e835f030525ee1d690ba92ef25dc06e80d9165925de61880db160d25d60d091c5027525ae06e83c70c2222ac84383f106e2470c463424791ca35ca109c6670385079e1db818f1be6071c06981e712d6354c05183b7038a04c430282470f16084c65785eb1e5223244668fab103a4ad407f807d168d084e1db86050262354c12382cd12ea1e643d08097038e034c0f381c507b6063c05e8d85138e3bd400b821306961f1473749659aa604c41db915504c20bfa123c09707b60b34183803d04c2244c33889650aaa3bd432c85d7002e091c07381c292eb1e643d0878b12d6071c06985eb03ce07146a9897512ee4ad4486888b0c5a183c4bd87c3196d25ee6aa812d1fcd25de0f381c517ad25d63cc87a11aa6025c30283db059a063c05e8d85138e3bd400b82130f820d2a0f3c96b038e25d406983b7059a04c46a9839f01460f6c0c7897b233e0c1c1a681e705e209841f7823512ee2d4a4bdc78b1ba624344458f29171925d64b583b7038e354c098818f06c20e7c05183db059a034c1f7887d110621747d5888b1ba63ca43c5919f060e079c178823504c209445f7496b9aa6028c4b5897b06c225d24bdc3b7059a04c46a98969175125d603e897381fe207453c496b876e0b340988d5312d2071465f48218c6220848fb496997d61e7c6e04965859a44941834963847a0e1416982751c4600f400b495f8c0a07842aa48a1914210f2143c33106664782101c3cb04060a1a4acc40b081a205a484c3ab046515263008d7d0a7a044c48685491cad17162d18971121224342e2888b125d255e1a98357189d25566358d050f22345a018c21f1e050046018801092a3226c2d189ba929f0f1c84349498abe156c75a494782f2377a4a0c9411c2e08847724941843e08946fb49379daa08ac78648ad8082) (ReplayFast.packedGroup 6 0x2cf212bc0b30df6095a4fcc72d21dd24ae0eb892b1a1927d60b783ee936f01f41af818092570c544fc8a99196e27d463489b719c624ac67b49f5831e0b642c2836b13e927f638a8705003927e668689f7996e343c61e862919ed27d663489f51722491c94b49f38c220374481c72d22b11e1619c878512052616432881f13091ece32d87b290df0eac2fc86f710de34724f4c5eb0c5e3fec8de4815903e3e82403c25b04ca0e5a1e1c613102a290a1d1c3c907850c5668889e9062a0e7c1d1887b1f462ce41e488068ddf13f42d886ee900f2ce46ad8cf6862b059c18a8806939317c48c548078fda071c4e48adc874727e41f6431582ce27a418a83a3100d26b61b68f2487470f941d181cd07c2187411e818f0776030c6e58397020e26b476f82d513ee04b44f949f78bfa1c5c13d869b00821a7409d84e521ea19042a649f39a8a24624d6c1fd0de626b41cf89f507d62204478887b1f461fb44fb87270e9627ca0fec3e1047a372c06183bb031e1fec13d865b185e01040fe49f7935a063c11e83e107760e5c6e5861d20fa35146bc8785239221043fd8d1f0d861bcc1598a3f01a216ec2f88fa716651fee0c783bb0186372c1cb92e504f50e8e1d183c5191e08f40c88edf038e2b742fc917118d10e8e0e38191047a1fec1d189f5073e0fb443e81c707ca2b7465d83b506ce191479247fb838e064411e87fb07473b7c4fb8add074631a23fdc1c70ff627de2fc8adc8ff70f941b589f5073e0fb443e881f038e0f8430e87fb053e070c4ae85b515ba3e0c18c80a30c8a190c72581771c291fee51f86f31a6e071c0c883e10bfa08f46aa8d7915ba0e8c63483b5108230bc6c187fb0d8607c426b480793d2201c0b387ed13ee27e61e48b3893ef0e7c1f6887b10fa3e8c7d589f31a3a27da4d6c3c9135927de66a8d5b164927ce67a8d5b166d201e0b3831513d2071c0c8823d15ba17e48b88807078a27cc1f7887d103e441c62b8edf18f927ce4fa858518d1201e7de8ce2862b201c4f4839f02ce27cc18a8c2d1f822c0a18ac9f319ee0c5459c49f3987a071c56e905d10fa207c18c81130bf23e0c0518e9f078e2b3c3c58a3f0de617f432284e71a06190c94e480782ce1fb44f9413d827a201a000c13d0001235e09e88d68cab04f432a4801827a20024fac357191d27ce4f4816713e627d468789f7073e0fb443e8fab1a3a338a4fbc3c9078e2c0a4f9c9f31b42338a4fac9f5038e2b6a4fac9f5073e0fb443e8fab1a3a071c56149f5878e071c54b49f399c211b461d49e993d232da4f8c07f01f927b603e80f893d70f2c1a982cb22c527a63f8816693570f7c0e1422987be064438883b5047a0adc54a8229185e03044d549e580fe03fa4f1c7110186433a4efc4990d82358a4edc72d01ba23ba0b3cd0d1a22276c0b349dd856e293a4edccf71e52234c40983ef13af0d845ce47c7847a0adc1ef81910c4a07ac39f9133072e1b843c283390f8d27163088cf6936f0d7494a416782ce32da4dac2b7047a0eec1ef8191152a30bc6c889ab87e6360c5ad4909818642d225dc0a3082e12ea314c72d12d5104632f8d5482cf34340b38d11138a07144d587ef136e1844794841111922a3c5fc92b7103e368448489510c521d5c18c89d70de62fcc3c580a3022626d44de8b00936f26dc566430187520c024d5c2b51355275e62e886517bd26ae56e89d7075e32ec46489aa93af33dc8f78bfa938b34444e2816693ab1294051907e938b07144e249d1894a13da4e2c7ef138a2b724e4cbfb181e343a4e2ccf71e52232440f8fab0eae226c18c88650a7a2a3405181130f161bcc4e28c37137e309a4e2cf2911923eac54686f3103e1d5c0518865113627143968d0e938b037479488c7200e184427b84a51a0641fc67149c3903e3eac3ab83190a7a2a3405181130f161bcc4dfcb0120fe26f621085b7253926de67a8c0f17d126d65f48bdf1e52232440f87571136028c83f8bf293670d6492d416782ce07524d8c3571b0d26b61e28b1488234b7c8f68ada82cf343437181cf0fde26b46888b39080617ac0b38d0f191e184c2f5862f119a207496f83d307622fec11e839705aa2e7403e80ff01fa028c0688410935b344459c8471187926ae7948cf693432ce40a38c8e933f0fec4b140e38c321cb407190310c9921c6438909093370ebc6f983630cbe07cc7fc49978e2a04b2085c10b00da058a4c7c12904a5262679a8906930f10948fa496d8d8225b24acc4ab095a173600488b6836f0e748d0413d827a06dc0cb85cc836f1fac537813d036e17b40c387c9146e18444ac898591923ca24c1c7c300f1104620884c092db405c22a896780d6192a4adc3dd0f761f924a6c51d1f65210e6aa85170c4a192c421858e92871f0c0f5446d878e3ef209ec46d027a296a1bbc35d06ed24e62af8f70915722ac51f486d8c460d140e1413d827a24e2204c6b5122e1b6209ec13d081221b2498c0b9017e005a48bc68d0d16387a205d2cb09c5102609e840b0c0a063c2cb85a70b3a29bc50c8a510202145c31087eb13ba178c506839906ba245c4b383ef10f6220c803888b126210a432580d1081228da214c60502ae0d140f08428926312b451b8a29125717a41f849278c962604035809d0cce03b248bc6210c260f244cb813f028e446c3e189ec90db168c523454b8df2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39c3808ac28aeb1c142ba8e1e8e0306ec0c783e3047a453c31083bb142e0a7c39a8ef123911a6631888cb105613ec03486990c96239409f8a4f1396044c0c1817e8d33189c03487e709f615c428486cf216e272c1b687008ae31f9c54c44fb8c4e075403486990c2e2b741f1860b0c420eec0c7862709f615c42cb9253145e1d544b587271aaa1ee43df89fd0f4a387c12090c505da1bc413d85dd095e02f4527898f0b1a01ac4364755984a0fc446988130ff60fba34cc6170c421a6405e8a4f04251a661dd818f07c608f46178e130c16272c34c8ab9132e35522b8c62700d21f9c27d85090c2e1d541a685710e03293c0d0898f1ace07e22b8c0690c4e13ec3f385090eaa0f8c4e5857102ae0b1450545718c960344380857124c23b1a2b8c03f0c4e15c42dc475595ba1d541b58f5c8eab00fc30b8add0c4e16e43aa8a4f0342263c6b3836b03f11d5631888cb1056272c2b881131d9a192a2b8c18f0776182c1f189cb0d32355431080d10dd615c42f1851d0e02127448b88750d662ae44e3470180ea2922375c6eb21e51a663dc87bf13fa1e9455c90c489f7185c1f1860b0c420eec0618dcb0e32015c3bc8a5b151e1e7432582410eaa002456640698c4e01a40ea4183962a2422034c18309f6189c03485970c42063c28b86050bc622f43fc8699013a06ec45b89810f7e01ac52a903680d30eec310818307c613ec0c785170c0a178c45e86270ff201a434c809d116e12c43e18659218a43ac8e4840711e51a6638083e30776192c4368a4f14e208fc56d8d5480d31c041f1818309f6063c31085170c0a178c45e80c31b9612b46ed812903c20d1445b886d0f5e249c49180690f86139431888d310261a644abcb1507dd1a661b386989213255c63b46998ee61db47838b7289f722f43138d1f1aa6075405180b707c621b427d80d10b2e479a0c1c9090306494c450818324a61a6466f8a2f14534a541f849b58b4630e2484c18324a61a6466f892d0c4e07544da8add145e0fc4469881316020fba34cc92d0e2227746e580c30306165c31381d50d321b3c514864b02a229c482f804109ca1dcc484469983aa0f8c38889dd1b96030c3108add0ef2049c52d836b0c961d542c887b90f7e1a62512ca2516692c564ab8b149603295c82e87fa952f056c0a980168307189c0ea8183152e22845804b1586ba3122581cc1313b23112514cd550ec21d7c31081eb0c12030c6e58a290d9e05443254a9796022b740c1892d136a1fec1e38a570bd60e7c842861106ae322252bc35719311fee1ab8c128d33063c3fd89c703e62a5c13b869914ad2c0694b818295bb0f8c3108ef10f8623940ac831d91b62a520c1c18306392b6e3b08278863b313c65f85c51965080e6278cbf0f2232ca0c1c183069a22cc63b835916e5060e0c18631118e209c8038863125a26d43108ca7183e32bc30880dd22b21c9c7788d5518ee1eb418e820316e51c06380870b00121d4c6aa41838c2e0f8c31083bb031e189c30480c31b961de40898a5b0c961d543fc871115720e5c862894b1ace01a4566800903e62b6c0c1863095b70d3493c8d4316e52b362ca8591240617747694183919620ac0c1807d16e52b0e4c789ca89f7181430b90291aa6293c27d898e94ab188c03581bb117a18142d68a552236039410981e10c2e4804874840695730e445944a9783e63fe48404a95859a0d2a548c7170e0e007252cca59002d06163e287bd03091d566e581270ef20eec0c78754951f1c6402b902f04f51d560358755129630ba53fc717084643d23aac7791b96030c30483bb031e01ac29c894b095a48bc13d87110e2e1c1c00e844509c7142c271875509cd1fee6e580c30722411c3fd8711058929265338630896f477425b8a491ed5293e05b8a4e94f317ac2f48cec89f7145c27d92a484270f7c1094a29877606b409d8041006a28a43678d928b8b04842e24a718776063c0a88157037a22344a5839694df325484e854c94cb18e43184a638c160eec0c7914f04f60b5c382851d227924ee49d85e28d9f288485b86ce84bf131412f8d9294c3482c6a24a5f88564b2252dc15703760d1452cc94b16c9151e02b8dcb0c12188c0c78517117a151c2f184ad09560d140f081df0896260252ac6050a2e063c03580ed013a178a528c15702a2252c5264a4f817a0d12526c15107760d1409d80b7035a174c0504a47a03e449c3704a458d12013a51ec0bd147700d44e54a378276005c05b89ca8d9f1b3c09d4a35802a147c89e4a3393ba2a624c7c0b7131d28be2d18cf0945308f415b8272944f46348ea85a0944b1e445884a2380d6005a510c00f000604ea50cc7eb1255285e0c7823d12ea041c8a74a11898a1422506c92b0fd60c52505c18f0a72411c11f914e9403491c6864945841e25124ffcda31d3d27de27e84210b62126a495c3150fd224aa4ebc10b055124ae49587e70629263e05e8016925734340eb81d5196e24ac4fb8d0f062a0f8c30583bf17f60e6c25f8ce319ee275c1f7929710f6220c2cb8ccd248e222c51c842107e217042e189ff18d2280450286670a36263a502c64b0f5219c2500c421031e323c1e282cb109e08d41cb831b0a9a263c3c049ffa0521e7c2a944bf873617a405986fb1402241c2e384bf1146204c43089fe94030e6c46488d310ba204c4ffc25706f2) (ReplayFast.packedGroup 6 0xb24139850d026e30ea10bc2170a2e0b24020825e842f04dc7218573173a097a09bc5a3172d00c6018806911ea1fbc0778069038a412420084030e520f540c88901216e0ebc09b8217012a03b403584a10936090419441378b5a04da10bc217048209be36c868b1c79090622286b50b21085e250806b129609e4139826f22fe0bac0fc403180d21fbc01840f1a2ee0902018c6270dc603c410b806907ee100420188f5075e00c40e784830c12372c59b85c9052a188403286390b5a123424b91cb09ca1c6470c46398b22163450585dd08461c5c27044838c4e01a4201840107ee085c078803111ea120c051873300ea29942cb87eb0c4201d45fd8cdf0c722652241c40308020fdc0188483039d1c66823826e890700c41d787190906125c70c84eb00c63cf479282271e05120e3108985090636c42c691670db217443b291cb0359261670c84eb00ca2fec61247198c4216d490b8b15006e3bc443a8e188063188c47281c31ac216d401b802300623c92078c21700d20fdc200840311ea189c4c28b370c4203c45ba44158e32015c890827681e312cc4248457075e09240e281c314b60a5401b8039059203c4139850d082926164c28c2d0bd235045774985930a01a210bc0690802100c5bb8f2517be30dc79e86b90d4a085c32c8745170b18847784b7780d2100c6c98627166e26145bac7eb186126160e287eb13092d5e250849b0d1e24124c2cb8d17522a144c28b86962b19ec83a85b481d306ec0744adb9b621d9436c48f591ea189c28587ef00d123d63138b1501de188c034904918d207142008901011a2b6c3f787eb0dbe3c1c9358c5724d618c4464881f118e401c36f86270b72151c42187b90f7e1f7447a8a0b152210ac7a084b716f923d65c28f4111ea12dc5bb8b5713e62dd2074c0e9075e233c911806712f6426486b918098d3262c9189202970b2e9c54188651709315e7168f5d18a705bc7634b15811a01a43138b150fde142a61ec8e5234e21b25cec1f118752c5603487ef162900f63118b9d0bc6001401e8a07233a12c258ac0690fd62c5456d84011e4a1b7c79e8c371b26189c3718b37186249ac3258f3b0c6215f42dc88c70b42401c88b85770a7e12dc5bb8b7516fa27cc5ab4b1595b601a42008f250dbe3cf461b862724d63cec2bd8b1498772a140e88b62986f08c47054c3194da30b65ae83c315e9021628b854f17f602122a7c039006a153a120c2410e892fee030806522cd2e763118b9d0bc5147628e8bfa843b08742c64917896e2324616881f122d30b640f87571575309e2238072984b446424c4b3781822cda605d23f1586162a600c98f0342054e0a98e34962b2c5459c4b378176030c59b4bfb8f7a34c25fcc7dd0b212fce00a8007216e21b25f4ce5104f108967068f27044a3c125efd27b1e492ca67938f45044e3c124a0c397158648cc2c742218046250470a82211e15250611592ce926f2ca44a0893697673d741128f16973b188c0e18157010a21b404c8d9289a70ad411e83af230225f2078c02301e23a5a12fc27304ee097c2694947a49a49140bd89469723195c7f94b5f8bbe2b0a5adce0d02e6379a5a3c3d3047a0ebc4be8acd16be1c6a59cc1cf07ee380a0c9c193207d2cde0e783f710d92cce7478f2702d63ab2594c9411c012c960bb8e8c962b364c0d081f896033a6471681691d8d2b6e2018068959b09e434b82729587413c1cb4abd802e263c0504a7181ba03645974a6388d611947104a5f9b6624ba09bc13703f1296624c8039094129561da8fca94a30ab48388774949f174469048b782b6054c45b4a0b8fba282a526c7a114bd28f628b858b00de446a51bca911b1528d61e28fbc94570f141e38c0a942f181c3d24a0b9a8a00224c0c611094e13d2298c0d10a6226024cbc6210f863bc44cb859093831f0c1a34531887214c24d1d12325fa0b224cbc727087213e24a1c621128526567cd862e8a8f15e42a3496b994e02c455a4957a0ba25c46034917998a2af491c8c52921348cc3aa48f383264112269c4d30bc501a60349264916f296405d80168483090413c4755847a28aa3a4c0c30e32139239ac7730eda3c1a38ac7af03f11c161778e1e8e032a643fc46eb8ec2355234cc6570cb6196416b909e8aeb019c81145718c2649522a3cd55224e192a27dce2f1c661d2471840f98e8226543a187150f4901a631381d500d213ec2a381010fce189c28480f90b2e268c0c183670ae2293c0d08eb702da3a422b8c9a307c6151c0c786210c16145c2f18101117a0eec4e58e49025215c4493886d1cda29c411f80f50b16453c70a85650f5e11dc2a640f980d21f9c27d85470c4e14241f186210a2e040445e8631119a20742ba80a3016e293c0d0889d10da3bc4068818306ce03e44e08eb68aeb151c0c786210c16145c2f18101117a0eec4e5857111ca060c1b38e491eba39b42d680f50f5e38522b8c3e30c4206ec04e86eb108612c477891c9218913ee31381d507c601a427d85750fce182c310818f0ae208f454c8a350e0115c62b892530b2e01a427d87e70d32192c4728a4f14a2060c1b38a3d058a06a234cc0d10d9e24040dd90b7139628dc051806b01f6164440e87c31102255a2b8c3e300d213ec2ba860b0c42063c2b88a350d3208f4380c7010c9623945268a4f000a272c0208a628e03)) (q (ReplayFast.packedGroup 6 0x401c409809f1f1e2f2a231c9d9175507765f78d0103ba2b421f4c3c70bd2258218bc3c716790a366578ca704020a3401fc443007d0a36654861124a618ac4639007007e027e3118ef111ca1c9c04f4201a4ca0efc3118191000e00fc778844311ca240410090d51be61b3c4e541ab87360fa204fc0d104e102662d389e50bd2206c40e884d119a471a01fc03f000e026407788c501a206ac3f38ca9013e0fc4466881d01f6329c0598bd68357240486a80d10c4e0b0c2848e411e06233c75581ab062e0a3440c88c701fa05c43184317975a02cc60b428da00e218c14689f301662f52146cca5179e31cc3968237062e0a320d5cca101662f4204cc90121aa034431384830fce0b0c2848e41119e3aac0d580990bd233ac3148c2a835733640598bee813f32c404f8c18813318441f88d9711a6204c4fa403f807e001c3f384830132118c6104099807e001c3f384831952189c04c850508ae1db43b4875f0ee613b430880dd1b2e399c732807503aa19e41f188c50c9635545f98e59099e055c2c481ab1cbd13b604f8cb0890729e414083f111a6204c1f787fb078e417459e8c048503340466c8d3317dd026631381d7007e1f9c04c8cbf007e1f9c65480070c4e118c04f861101ba39846cb81d50ec21dbc3758075118a192c73e857d0b1239cc25084ed0501118e60c8bad0906305a140c09f0c220fc406e88c71cf2396c6cb900709ea13dc2318281179a234464d409f9942474c5e840998c4e075401f87e714f2001c2a88099180a0e6c68086110c1a421a04cc64b07c618840c785810c72145c30284291a5e1f7c04c809f0f16354c203818306ce068c792923f0dd5154601f87e70c42001c53c85d5073e160431c8d2f07da1e2c441888b0c62165c28b8605010a15440d082bd1b2518e61e283c714562eac6148c088bab33b460285d50c1b0f141e38c148bab02cc1cd8b3d210e2204308881d13ca33222c0c39f0b0230cc30883f1210e23241e2884d1756352c6044581873e0f1c82e9087110618444458573945e18c2241c61113d100fe0038fe50c4e49943fc864b0a120b0c241803f098216d201fc60b0c96188c0c78d930b0215cc24d803f0a2e46b421445738afa15cc2bb45818c4616042c485e30ae7445c6aa4483800e0b0c3138483020216e49338f3a8a7f14e44e544c1806628ea241c18306ce3c92063c23d018d00f63108ef10f8600f223dcac30fbd110e0ac87c310850f567d583d487ef1cd45ef4215a362085207ac0f500450f568b98814842b239410a8c3c85d708f417342d5884a127213cca711866036c584427384821b62138c61122b109be358844284bf168c66e42179caa39941118e5881eb3c0c1118f3c81e3382407a8e3e81d3399470780f51c89031e10680e9049a0e5a048c6210fba1652018c2b50baa0834138400780d200c43138621000e024477887c30e860f4c15a823d075e100437180c720ca073c5488d388123001c034803107a60ad411e83af0c4e10040258091039e07f46e580c3019f064c4ba88bf04e5024603483af0c4e1b8c018823d07a60ad4200804b158618840e29133012206ec6de86210fba1654421858f148e11e4240813903f102461e982b5047a070c0ab8dcc800f01a4310803107a60ad411e83af0c4e02443aa80071de21f0c83282d3025a2b3420080c7039e263c1068898818f23940ac803d854e0d1a003c069075e00c415a80910eaa1fac3f7862107a608f4313840100962b0c00381cf007a41a416b92330cb619a42d0871b113a25f201ec2b5098222745a3400780d20ebc01882b5012208f41e9840100962b0c3aa87ef0c4e14243f581c52266001c01e80e50376031c2d6860d0fbe12c433486e705ae3fa44be40c7875e0ad4048823d07a6012c56186210b1e1f746de403d847a0ad489981c5075e0f4c0258ac30c4213042ea8b470386445c47187df0c1a16b490e8f251e7605ec0bc8de2800f01a401882b5075e02441e9840100961d543f786270a12188401e8a470376480c91991c9000e1c5201ec0690fd60714018823d056a44cc1d7809107a610040258ac30fde189c2848621098217545a381c3203e028c01e80c702a2302c306853f019e1a642cb86d7122e18c2048c02701221bcc47340e985aa083c4cf403180d21fbc31386e300d2100c01888f50a1203a428b82c92246180489087df0a122844263827681d300c43138509042e01a4200840311ea0ebc31080e901de073c59b8dcb04be1f0c77880f10d7e1acc1a382951e0d097e31083f70802100c1378a2704f2124c23e825e84f30bac310825f234611ec783426fa0460a546c68a2115b63c1a074c0690fd6188401886270a121b8c10b83f70802100c47a81c504de03a439482792362236c778427981a22b643108f07092243046d886d904be1a440518937145e0fc4466881d13d909be0e2862107ee10042018b39166e23940ab88c504f23c1c6d8826e865336c436c8691126d0bae2488f0684f312542758086842f085c07786230322412448090b7006223d403486270fde142413c85170b5a180449385e284f301a43f5821701de071409b86311192207c5d48a8511362e5a12fc5910b1a29fc505421780d21fbc03483f70802100c01888f50c4e142459b8b750c4e1b8c03483af0c4607145f981c302ae296c10b829509d6) (ReplayFast.packedGroup 6 0x27cc5724587875e07c41b18ee2896b2b442a8860f0bd2167431588c9103e2194680433f8c4e07543f5833f0fde1c842f4803f062a1674307862b11923eac3138509096a1f6c36b89a6896b17a42ce860f0c5623247d5885d118e3e8c4f78efb06f20dbc38c825709690cfe3f58587067e158e200804a8ac31e2c03c433f807e1fbc2f485510b3a183c31588c7200e189c284873b067e2cc45a089f316150cfe2f485510b3a183c31588c7200e1f24597833f13e62c2219fc4a701de183c2f48977160e34fc8ac8981207a100c2b185610dfa394c73f833f02c11cee2f4859d0c1e18ac4638fa30e7627bc11d8efb06de25dc9738c348b0f1e043f78587168617a42a8859d0c1e18ac4648fab167e3d345884587856a3f0c3f785e90aa21674307862b118e3e8c11d814d1df603445a380310146325c2c387648f031fbc2a885e90b3a183c31588c7200e3e8c3c08b2f161227cc59f47818e7608ec06d8c328b0f17a42ce860f0c5623247d5884d1e9a4b9c37b836f237627bc586457b827e158c32580d113010c7616681310af6354a0bfc113025e04a40bf813f042509ae7d5881f0b0d07c61da8cfb047e0f741668191218a07cc0f8865f0ce2355418e864a80f30f741da82cd031e0e5c11f90c506c648ac4cd89e700f201b4830425f953e4b9c54d419b830e1444135819b023e097a3b8c24311c512ee30281ad09761552332c59d149519760c7858516b912d69738bf0895f2f5c4058cbe881b1034832870b07f60fcc9104429832604ea206c2b7047a0f6c1dd818f1c4609d405b80c7072e0aa40738962861f22f42d9427182960a0212fc53306ea12d2127c03f1419027e1e789ee807f1dc4206809f007e19941ef827112021f9c1df860b07d2001c0c78c8117c633641e2830f07364a5c308887b0b2e197412f9087200e145c08085bf0b82170c3ef8c5b0596213c11a83970a62054421482d70f0212bc32d824e8a6314c4325412382460aca480c09f0ee209c41f4800719da32045f1830f1106222c7948cd884e319942068271007e2394480803f04e2189c483c9430ff1233e1e489b0912b01f4524477184e2027c65346658c4e09c40ea440d84e2499209ac19302690a0603e8359030109c613881c5013e1fbc675800719b218445f191ed0baa233a138c09f164e027c3f78ceb0c26001c5f192df20150636563818d18b5027e01f8271013e19941f2840d05021dc444a890111c922561cd85e9097e325c4c68cfc8ee30a04206803f04e2001c33283e50bd222543b8890183760efc0c88b85007a0a946f9836c912b001c2f488e50ee32f245f783571451199604f85e9081a1fac33280b3195e184448388c9109a46ec37d8cbc8ccb1fac3b8440d8502027c138862721590a06003809f0c4e075c3f581dd83ba2a4c1408611120e232440f886518090a065f88da117d907760ee861113d21994574409f8bd200fc3f38943013e001c206839b1a660a044c68c98881b001c2f48bef180a10345e4409f920202cc04f889492031fbc3b848f5832223940ac88e78b120a844e94771800e2f5a367c727170913d60f089ca84e3189c0ea82710fd613d4059809f168513d60038afd04e3189c0ea86130bd218bc4638fa32122233447888c9109a001c3b8827101661bec4f491fb0e961c9c5c287eb191509c600387710c2617a431788c7200e09c43f586130bd218bc4638fa321221b3c5e584f501b62f0a138cb850e4e09c45f747718fde17a4309862f118e401c3b88b850fd61c9c1388bed13d233fa138c0db04e1238e1ec90ba91b744ac4d248d186ae2c6245fc00903d510f621e835f15d91dc64638fa30ee119964c48c0486031cb4180442791e6005a064c5a70192279201fc42718561994213803f0fd622662f58cec8ef71dec97b4815981e2b1a332c03f084e0f0c40a86270a12226445f81c519b219944d488cf8fd62b22332c0070cc922fe01f84270786205431385091132071400388bf17c6276c4d48ac4917f335c5ee8c0f157d22660778b2301ba100c73046658fd62f92213c665084e22640598c45013f17a404f4899884e001c5da44278bd200fc3328815078622648e98427038a2d0a213c03f0cca205444c91d31a32109c5744899800e30142f483c31132071457e48a18b462fd244cca931b42300a40dcc45237a2ed240ac7ef007d1f6e5a091bd15f51dc68488c968ecb4b1c645471999fe46f45f647158b4e2c8237ecd5f1cc107d63d0813303e91b5e37b86fb15fd1b3e37b86fb1795087610e858a8ccb1fac01f465d8b4e330a31cc94b157915ee1dc89688113100404444ed8bba13b22a3c57b0a8d18361da8ab88bab184496f45d387ca22822e3c39112c916261e8897a8b03166c4944337866e48222a8c0071419012e15a804a89eb184c50d408988060222276c5d30cc9133e1e2877089070ed432e4463877a1c3c3ed43e986ae3202146c3c707922c22100c3b506d60f5201fc03f1fc9027e4f491bd0dfa171c89d40698b462b5a01fc03f185600fc100828d19b2184467685eb073e253a01fc069051a080401f809f175e34cc61a409f8bd2184431788c711a6401c409809f07d227a423143e9976e30541cd91a0807f01a4146820107d2340424186310b4600fc6998be68907234c409905c87d317a430883e90c5e0e7c1cd88c711a6))) (q (q (ReplayFast.packedGroup 6 0x389a26bc043086512fe037815e82d3386c74a81691d7912ee08290b88783492c1e08e8102e2377a02dcf2f1e423a9c7458f2300b63cc225ad0a3140112be06886710c95103e1dc914a85070a0c81b440d8a2e1f7a204c7dd252604b2202c6072536285c3ce874312310d2e31287030e260d2c48c812d0fae409a1f4c08f12b50e4e38987a483bf374430387410e861f7409681df0a3243343f08e4f0aaa0e4c26c434b8e061c4c32f42a3872e0a8c1a543bd86ba3f4c00c437583d22daa139c2730dbd0dce004894c86e318548ec434f8756221218dc31b21fd06ae1e3834f05961c8c0d540b58bee1bec05a8a31228246ea1aac65f0fc90cfe7ba8f8508ce38ba18ec36d11c60daa18dca1d05050c3e94f841f1ac90a0e35e901f055909ae25186b7093508ee0c783bb0ea900c63158adf118d00460c68031002200fc495859d0476329c1ab9296847731cc1f4823a831b1fac0088ced0c4e00fc0b380110062063464085eb0126234c40989d9194d06360c681c5002200c4313803f02ce09ac2ce90090126232c4158271170d09ae804809311923eac40f859d0c1e320c55591f10eae2a345e080a30de625f46048b6700fa365c06e8c7a831b189c01f818d02cd08ee94b8c72831b00c4008859d164e320444c92c68063004401f803112561e9c46988130506329a09ec5eb231500c601881c5031900c67f287eb00222c9c3f78011031a04f43d388c71f46200c1e7823b01a223247d58ced19d630ac97b803117c50636008803f031a2b1c50c884511a6204c14187eb194d066e16681f1076a09aa0c6d2652012004401f8315012623240c68ac70616066a0c6d009007e00440c6831485e3180c3cf8d6e8513100c816428397b22e1a128c361170d0826121801683370eb467684051901063604988c9103e0632070c5390359032615b83db0776064411e840c813319c410940938c1e2972008c0930132066c3f3803f141a03843d388d3102600445ec84bf16a500463d388d310262324426885d118e183c2f48c0319fa0e6c2538bd901660fb41f7909501920de41bd837d06ba09444118511002103863d388d3102603845ec8f8f16d903863d388d310261f9c14187a711a6204c2ce80e104110a0e0c785850ba60fba104cbd9252e19741ae8c0681c30c2c3d388d31026233447888c7200e218c30785e917b22e945c684a712061cb47c880e109e610ec1e3908706e21d2c14486790411097e2a085388337024c2f4803f03360c54307859d0c5a23244698fab102646f40eecbd91751066e0cd8093007e4adc18a85e90c1e18b4469881317b22d4a0cdc09307ca189c3fc833f0bd204f42ce80930c1e18b4469881301320eec01f87c703362c0c01f85e90126026409e833f03360eec3e385e90b3a183c31688c711a6204c465882b11923eac4269007077630cc62284a70f92374c5ec878b0cba301c4ab835d003230e41bd88170a1e15ec7dd84ba83371674307862d11a6204c5ec905d175104f601f831481f30ed467d4099a582024e049833f007e03e44958e6f027a1f9c04c8d550e4e32f45eb86fb12290266313833f012603e401f892b1cde04f43f3850912da32f45eb8631119a23c4464884d0bd202cc37d84bd0e9e46ec5328099082e1b1c03a849d193904f630784ae81f30cfc0e287eb0fde024c0ee405580aa1d1435f840e8127189c01f8093027a1f9c19f81910a12499430582830336355439380f9061d066e09e833f0126189c01f87e70a12499414182bf04be182c1de83e3032235e439b819b047a1d546c18c2f0f0a135a15fc005000602f429f419b8bd21544307859d0c56231c049813d0fce401c0cd8cbc8507097c31385510b3a1f9c1de85e90c1e18ac465882b0c4a06441b381831eba16cc1418727057e1d540bf831b113a272a15fc5e905e10a0e1de85e90aa21674307862b119620ac466881d0c4a0f8c0c88d551ec61eb4141875502fe22344e58e911d6e028c4bc42838bd215442ce860f0c56231c4139007118a3c2c0cd8c1d189a325c14182be84bf189c2a8859d0fce064412f831d0b0a16cc1628f3a84bf1f9c1de862507c6064412f8727061e08f43aa87430e82419416989fd003a387c34d879b06aa09ea187c5e90aa20bc62ce860f0c56231c803819b195a34f460e425f8c4e15442ce87e7077a17a4307862b118e401c31283e30322355433a8cbd033608f43aa923f05a61024333830f1f11066e60f89f3195d04f6049833f007e24b493283bb0f8e15442f4859d0c1e18ac466881d195e2dcc6d68c1e81271fac19f81c5075e0cfc0498627007e1f1c28485e90aa21674307862b119620ac466881d11920cf4426881f118e18941f1819b0ac617a42ce860f027a18aa0cdc2b5047a06440588aaf10ca48e40cd897918e2012c1a68d5905e24a2c0c086f3004601f400884bc827b2b9457488c91f563d34553411b875e046a049c33f038a1fbc25a8093153a17a42a8859d0c1e18ac46390070dad024e2a8825f06ea167430784a70bd20dcc81e85150a260dc431588c9103e21940498c44823707c41b1903a812717a42ce860f0c56232442680b1212a47ec340881f155e046c43284a7119a2074463900711a627cc69e80dd14d21cbc39880ff0126195403b813c84bf17a42a8859d0c1e18ac464881f118e401c36d825f0daf) (ReplayFast.packedGroup 6 0x86e0e28c4e83b7317c55289a9177504f64b68fb51aa9049e3798a54823710ec5cd8d4f0e4e172c2a48d5480ef2b945688a9306022ba202ac5dd03b5013e02787eb0fde10042018077038a0eb431283e30322004409382cd1dbe0fa408d858700aa431411f8d550cbe1f043d0813d1b1245346b84127918a15442ce80070c4a0f8c10d8d550f5a35e4920857314da024c46388c9150a0f545d38b6f171e052c3968126843723142a8862507c613b42b98a6d0126232454283d51751076e30089bd0aa9040e05288a51b01029606e84f680ef00441fb840108061f743f787ad0c4a1fac0e283ad07c6064403b82cd15ba16246488a0d0c1e167431888c7119222c440f80a50c02178c287856d027e192c3d5821a814b167431385b31e8e16740528c030e5a2fba052c60f23da2b943bd872d0d7d01de3d687dd00ee189c0528a0d0e6e35e4307859d0e3a18c446390070206300c5f780dd0caa1cb44ea84f6822b129483f41038b3a183c8f68ae50ef62ba2052c6010c4a06443138b7b0a2e12ac00487a1149a10ac891900d0afa142c0998eab1e4a1ebc0b78e0a80ef2b6430580a5114218c446388cd10c6401c40e8bef0c22037439689f1051613e479686fd04ee01dc18688f8814b08943968a2f0ef618c445486be80ef2b643058225114218c446388cd10c6401c40e8a9317de184406e865d0caa27c414584f709f201dc03d80a503b6172c47c90bd1126200408a8102844b089451785a313522b5a112c6310ef6232440f91f30d7e19d41e58224882b1e8481580c487ef1fac0e281911aaa1fbc200840307ee015602a86ed0b110fde6aa8727082a28342ce8631119a23c41fb874d0d8e183c2ce88c50ae62a148f88b5287ef231431283e309da15cc1fb4415918a1052305cc030c1633fc4d48ae68c17300c5728951135233ba20acd550c4a0f8c0c8862709da15cc1fb841516f6210c25681bb10da04cc164850b011a3a3479281751c1515ce78380871ace13aa276cdb120d5105609b86311192207c20a8b550d7e26a454344158ef62d4a1fbcb51150626a45c5427795b2183c2ce8277029619d48f88573179509de307859d0126231c4588777024e2b2c8f88be6824f037456f404f8202189c0eb804f024e10543fc423781a221b2093c62703ae32bc02782c30ff2182c1db862507c6064406e8237125616748f380a31396354c09385b31e76398c2848d5d0a42178c6488a110e0908de31381d7195e0374027862503222b742768631118e218c63b8bd7197a0f2c4fc4225846e184406e90ef10d2219c2df821591163602027c62703ae08541fb8caf0b3a156406e8225061607c40f386270b6609248f38a490146013c13b87691e75013e3b9876b0dd61dbc73b8f87004625b47c292310d0643740278f16844b16742ac862703ae23141b5862723ce292405180751aa616cc3868773044a2dca386c36b17662dca1fbc2150b3a32bc31381d70fce0fdc0f38cb516e61bf603e865c87ef0af4462836b07ed085631381d70fce18941f1819102ce154456e8215057a0dac65784ed07ef03741fb44ed807e0edc2cb925302620b242768b7a87ef292403a83f716e51b6e27785988ceb2acc64b8aad06022a2a32ec0dd14ce360232ac0dd23cd17364dd91f28ae7297c5e244e9885a10ac2e644cf98c21cb4637437998c20de4633440f8c1e27121fcc14f1de90de63088a5e856308fc5b2413d946e0072080c2b1180e0ac409e810107ca189c3f3841503ad04061dc83e50322189c5da839b186618448f78a9d0c16004431287e70586040461c89b50bce24bc94b908511920d343fd837910ba0b344598cfb07d2103c2d98dbb1c3e178c1fc8521024e2cca080c3e50202079c49587fb08c7167494b413d856231146198f291192234c40f833d1f56204c09e855108c62a7432a8bd90cba304a231c19b1826133c5ae413d988a374c3c5813d0de617ac0c88bb5103647cc61583ef153a18241a687fb076e079c6f988b3233e26d461c8dbb062a044c0d0851109d10ac623182b10ae518a631183bf032228e45bd8dd112b115ce63086290fce31ba231c2b108c6234c409905d18e1118e1588c611e5231c215fc5eb0bda2aa2158c2b10cea0f9496082bf082b2a6400842bfa582001c31392870b66004430584630f3a1e5c943870f057e0ee40c880c31b96049c20a860d151e1dbc3b9838d1296278c52089c7089212843949226862f00cc87642b1802219d496082b10db60c5c441888b0ae6179c67886290fce341a36dcbef0c521f9c601457387e215ca158c3b90f3e2fac6a9870d0de6028c1588bef0c52300a36bcbef18ba2b4235fcbf123e62b4a340cc0523e62ba233ad2c10cea154400383c721121a049238d0101ba1a6e524807d175119d61e386270cea059c84483c70cf21a060f38d530146340452b80dd102119d61e383e50322189c01f86230cea17ac82e8d2f11061e2c44583f10ae6145c81481431aa519d61e386750cf330146808d0b073618442f390868ceb00fc3bc86170c460f940c886270a2e40a46a982c9017224c41a28b7b028612ac3cc87a1003a112c3df920289d3486c27446658b4e18c232ac3570c1e0f141cf85eb0cc918563798e468bef1394831842b127917a62a08e2c8af70e14776429b85362c122a0ca63067d144e7178f0f08be)) (q (ReplayFast.packedGroup 6 0x192c00f82d900f2100c0258559248e189c2d983ad07be071402382cd0efa045a023c95d19d200fe1c889d6803f066c00f823f007e01a416c8079040e0394073812b0336023402381bb1dea1004333813303f1011e01f82d900f2081c072806901ce04ac0cd808d0322188c5bd8601003e1fd400383ad038a0f7c26184c703763bd4200866702660bbc806804705da0e5c1508735065614ba103c03f00d218040cd801f0fea0b6403c8007075a071431182b907be064470188e5080204fc5bd84ad10da04cc177842d201a165c3c587a10f320fcc8a383910c62232c41588c906560de410385eb05022aca103cfab103e081a1bcc8cb1056232440f91f311760a045e5432b903e2a14127d1f311762d52103c681256a2a4a034c2d900f2066c00f803f000e081c12781c500d21fd415c8627033a0cac2dc8f3a865723d415c8f3b01ce0ae419587630da6122c24b84e522ba35fc49a432b81ce0ae42008e1909d6244c1bc83f6849f0b6403c819b000e071400f803f00d21fd415c862709fe1db42dc808d033a1004950420785b201e40cd8007075a071400f87f505720f7c70188e50802055c6e6839119d2086467288db24ba4574156875f1b25007e1278a0d0aa2066c16c8079038a0cac00f820707aa0394073812b0a2e2b741f48493011a1b7c13f84b707ee2e0453d8b7d181e2d22249c6230a8e0c2436091be87ef10042018bde87d3145c0c886010fbe12ac27443d581a20714034889504ed081e0cd83ad05b201e431383d5040e180428b83df1c0606443ef84ad10da04cc177842d201a287c3d08799025a35521eac19b003e154416c807907be380c0ab88e5075a071420084031b9a0e44674821919ca1ffc27284bb09aa0bfa00fc32b0336154416c80790c4e007c07280e70a160f54095c5ad05920bbc09543d5838a0b6403c80690c4e2b74285862304ee09fc1ea840106530f7c2018573092a0ca21eac491092610041e5c4031e0d09fe15391111b4909de03486311192207c1e583d5150a47cc44d8b54840f145c1ef8e0302a2055c31181910b5a09dc89182ef149a1ec43cc801d0cda4bd20cec6311192207c56c819c803f066c19583ad038a188c259855105b201e41ef81910802100c00f820716f60bbc256886c840f0b6403c806907be380c0ab88e51b9a0e4408bc8db19d20864721401f8c4e142c22b82d900f20f7c701815711ca066c1d681c50b2e419c2488485092615f42d68d550e4e1d0c31888c9067a207c463900715b2154416c807904fe37348ae83911e0e33a400f821919ca1e2c1e58611040e13e472e84f70b9612a41ea853502ea045c4398dd887ab2e645ca85d51699081e1e580f109de081c1e5c6d70d7d081e308820709e61ab435886a71e3d04ae095801686f3447424e43639e562c5c708420781ae09fc156872709e6110444988972002214410380e90a863c02195c7eb033501a64508a2f23de01a20ceca85033a047c5cb419d950a06741d38b52861b0dac828430180de04f20cdc2d900f2189c495803f0336075a177c5171655066e1ef86170ef2199c3d4886c82033a1c6f64079833604040a6804f00f216741e791e9100501e63f78078844b07ec182407980f2089417780111a3e3f0a177c5eb012623247d58b3f25ee2bf2112c0790022189c1128d1f039d08963f5859d044a1fac6a980a30caa2cc203cc7ef00220eb417785eb0126232419e8fab06020c34166836311762bf45398dcb00f2044c3c591db16690c362ac86270b6605842f58093118e22c459a859d0c1e121c7e6859908060caa180d2f7167d0bbe3f58b42847f1fd418a419b941a08fc0cd42e985d2301212cc5eb0c260964316813f1192260c7d592f7258e321a174cd190d3e340211fc101029a013c3f7823e84ef0b241779122847f001c01f8627039e1b8c31083d7079e184c1d6823f0a2e2dec6a98131095636ec2658143185e40643d085970012007431885a10d7a231c44f8090847f1fac2388007079e184c06c81b91f46231c4978d0919e61a7c5fb422595fe173453a421b965a1dec57c419b8202053402787ef1f86001c57e862107ae1fac0c78007007e0eb40cd85171aa604c45bd8143059212ac2638c910f421e6438a8009003a0ba417686310806168435988c91c323eac57981dba5ee2bda0cdd2591686066c3bd8b2c83370c0459f408b811608720b3c59d02cd05360a68c0682cf059c77d414d809e05340804167907236020a6c7ef00223f0c3f58b091886311430992df0bd618bc5da88c71192154468f8dcb1f460cf461c8113029a476c2b08c1282033f94027c04f180e0404112804f031a189c3f581db02ce16740e2823f04ee17ac04988c91196207c7d5882b153a4b540cd875706322a3429e80a302261bcc3c589bf043509de3f58c44847f189c0b3859d0c1e31142f5823f01264b548f888c913862ec211fca9b0ef62a22112c7ef0201086e606827116b1076e0e28007153a2ed48f78c328203013c0808c1e822b198c6a841038f0e0b5a027c1db009e040410d8225061a15443f5823f11923eac40f8c710aa21674008860f0bd6189c5538c61099e1d5c54683790206028c3798114847f024c42285eb1551076e11f804f24ca1fac1868bbd03b609dc554830115410c3611f8e2884ef47bc630423f838a08960278101189d) (q (ReplayFast.packedGroup 6 0xb346f9905104861f3c12f402d805a189c00f81cf0ef2075420087eb007e283407480f111824a84845804681e3007c31381d508021fac016803f141a03a40e7877901e202a4950908b1db903c600f862703aa10043f5802d007e283407483ad05b201e41f082ad05521f841c8812b165103a63078a6d0c5a231c4648fa31f5607040a481da807f189c00f81cf0ef2075420087eb075a0b6403c83e10c4206c401f88c1254236c48458da524ed00fe07887790f5200fc07440f1811a1b7c950403f8c420f8488e81bf015200fc2c892a104221f746cc812a81d318841f082ad05521f741c89051025614e49508447242e1642016c2d900f20f84313801f039e075420085b90b66188407487790fd606c401688c11e0e04cc04440e981d24902016c627003e07540e784010fd616cc0d887790b72079c05481f905b201e41f083ad037e00fc1088049223a00b2074c491091603dc3458d1a81233c8c70482311e6d00b620087790436115c06d820908021de410d84b305b201e404481fb0d2e1a740488d99188206a407480f1046223f46ea8e07112600b4197409183ea02420fcc627003e073c3bc85b30b72079c05481d50fd606c410382d900f20f843bc8401003e0eb40df803f042207e410dc5e5211637f20fcc40103f20826352849101ee06846fc41f9803e0eb43bc8401037e447416c8079011207ec34b869d03f21f746cc8363188213c4078420784362cc20fcc6210b2a07d687a80a3104106e675582891bce12441188eae8363007c5368631118e23247d18fab0382184c0ed81b103720f3464b8b4525ee2dba0d8c0db03622d2c12c8b8e83cf189c00f81cf05b201e43d486210ef218240ea84010fd60eb41f082ad05521f741c88c4120a204ac29c844703ce29b431888c711923e8c7d581c103b604fc613859520b2123471c41e79e0e021c82c8a2c83b7184c0928b6901b606d20e0caf303b62baa0dfc06d066e408c828419d8dee46ea0b1d29f061e107c339878c829f17448ca4133a136369208bd077139d042e4c88dbc80d308246e6401f803e0042023cdc924ed00fe6e683910486310438f401f808e0b6403c862700d200fc15c801f03ce075a00fc62700d2011c16c8079007e0ae431287610452007c2ac836b03ae0f7c1db877922aa171c16786670426042c159403f80d200fc0f3862703ae01a401f83f903ce0b3402382d900f208a400f855907be064431383ad08021ec43be8133022e06ec47341338fea0eb416682d900f216241218017026610b40b182191d11045e16685b709fe045c8288017095a47fc3a98fc4822f0b340fa8ce50f320074107814e807f01a4023801f0ab20b6403c83df033a07146a9803f06d602e407385c7022d067631381d70fde011a0b1c42d05b201e431384ff0eda33342db831b011a4a843188891253e23243c58b81247a29ea0aac06309d63734895850c829f0ab4154875307e6090c20a8dda80d3011c16c807907be189c03480e501ce053c15c8293022e075a0a7c2d900f201a407380e5003e156492386270b66011c1ef81910376053c1db86090ef214e438f8667137204442ee89af0e7e0a840aa8a950b92058c4b787090eea1a3c270416389fe1db4268831b253e4ae45bf415585b201e403480e701ca053c3bc81c5008e0edc4dc853904520c32034c155003e0b6403c804700d21ea43bc83b70ab2192c3b082b904520f7c0df867106d61f9c0f5829b1af20acc80283911f1901a616c8079003e1564023803f8c961ea43bc8609076e0f7c0c881bf0ce200fc034873f055a01b429c8017035a04342f18a070eea294413682fe80d31ea43bc8609076e1d7c156806d0a7201a400b41558c4e011c16c8079029e0ae40eb414f803e053c2ac92470c4e16cc79d414f85b201e431381d70802011c3fa801f0ab2491c2d9822909fe1db40ce808d2541045e3bc89ae80d306b40868fce808f011c008404b825a14640b14047803e156416c8079008e012c31387f90772064408b8293063a01a208bc60707720f7c325829b022e1e7c5f58dd108de10241a582b306d60e446b741178c960a6c31283df0322194c303839105a236a415984ab0e860e4c096404b8c4e011c31287f90772064416c8079009601a41b5831d048a0a942028713123101a607380e503ae1de454c853f13723102025c2d900f2189c02387f90772007c2ac81910c96012c1b5831d029e055412180170ef2075a025c6270c961fe430383b907be012c3cf8beb1ba211bc6b7834b021608fa025c6270ff216cc923864b07be075c3bc8a99140a16d401f8c411c85011e201840105b201e402381f90322239c1038ef50cce07141d6801f07be012c0e087eb04fe07d49208573022e08fc4228069119108fe1c882d1025a0aaa103c01f0ab2491c31385b305b201e402386250fd609fc0e28401009609dc2b98f3b06521b7a0fcc1bb008d066e7bd85671d85058e3ee92a90259011e200864b05b201e41d68191008e37cc3e78403209a3552023c4030336007c2ac82d900f2012c1d68047059e058c0e292a7244a364a0cdc01f0ab20b6403c804b075a011c167816300da489468a8403009607141d683df0c4e0aa40df839105e2142c210812b093e3c1c2cb80690a5104ae93c924080d301a408bca87150629f42ea8a7680d3207c12740478802) (ReplayFast.packedGroup 6 0x232c469900711623eac40e88f11056204c3e987d10de61e2c04c835d07dd026602380111256167431286271966026404887ad195e04640bf8129025e060c3338a048233011c495860f0c12063c3138dcb00aa2f5c2f181190a1e283c2b4843b193d02660238c1f125616743078625002218240c78627195e026464f8421013e32f46ed8a0f0342015208dc0470c4e32fc1cc835d02362d0c0928135188a024448387ad1932340400383c51c4a184443d8883200e222c33c844d210e18c409f85bf0b2e14c209ac047197e0e641ae83c707d6220c445811b168604940038c051a0219e41f884430b82170c0d58c98824b011c65f84631a21046e0238cbf06ba0e6431386130cde233c90c8d11193221ec483815481ef145c1f4895e819f06443108b7b07d24b2c067901881e30f1c92840cf82261e2c2b5409981ba046a03cc0471fc901de932804780ee01e43f58563019e071403b804700f2001c18a860f075e0ad415f862f1192026463840cf803e1fac0238079000e0c542ce863111923eac4638fa3031a01dc11e82b518e217ac0678d390de61f4c1b788031621033e15a83af013332ec55340798fd6033c00f80470fde071403c8099177a17546078aa0819f1fac02380f701e2007c3f780cf177903de02387ef003e31ba078c01f18e1033e18181b88133007c62f8aa523de2eea03cc01f15522efc8f78c62808f1fac02340318b3a18c446388b10c1e0d4c0a585bd0061011e023818d038a01dc312819105b20f5c03c83af0aa208f43aa852d0b3a18c44648fab019e17ac1d285c50fa21f4c56b878b0de625f406080bb0132040c09a814281330b4c04c40cf838a053203cc18d0fde01e418a80cf03a22b9410d861115a1033e57481c1180901e6307852d15ca01e496f8a9280f3167431888c9103e1a02023c7eb008e15442968077031a08f415a83af019e17ac1d2809311923eac3e986f31a7201e40b38ad0819f011c2a8852d00ee08f415a83af031a0b641eb8ae91b96030c0678d38808f1fbc07b804701e217ac30983030c5e233440e8bef01b6366c5a9404784660c547e18b430c26011c64c88711be2051c3d6883f024a168440785bf044a3402023c18d0c12063c3e18d0101b61a6c2cb85a3008e145c685423381ee183c2ce8631119620ac11992df15fa05244db8b528467167431888cb10562d0c2ce8149136e2ea207bcfc30fde08cc18a8b3f0c42063c0c687ef0c2608fc2f585c50c5e33f468388c701b603dc5bd9007079a129427b86cf192d08fe3f78d188467167431887ef167e05242ce88cb105626dc5d2421ba5be07445494079968632ec53940778fd606343f78079009e0714119821b0aa20c540e88077153907462e29207103e20dc464890f0cca08fc44381d11142268c5ed423f9a0e268c668421b80f2013c11985c50bd606340e287ef0a5a024c46388cd200e2074478862503222b9454e8ad715a2180410d809f08422aea119c079038a013c57485ed240e207c46483f11a0105362968ae8813f1cb469180a50e96028c25286f321ea178a03cc09f029a01e463885eb07862c4204fc23f000e0c54307818d0fde189c12085eb074a160404f80930186093c463900704661bcc12c8b35161209e4597907f0e5a274212cc5eb08e2059c6194241800e0c542ce8631118e3e8c5a18a43188908fe3f78241049e08fc2ea8303165d093e2f58c43167e0f3c07b8cfc84831fbc5a182e9188908fe57e84711769027e2f5852d013d079e0f3838a8463078c27f84e6843701fc2d3865c83ef43e40fb81ac8063052c2ce860f0c5600c446388cb01aa086a0dac0db01f644e40da422981ba39b20afc06102bd089606d8e2a8437209c458882b064215b42b782710302145403d887284230adc37040318c1e00c204fca73013e2a72104c7dd0b1d081e1e683c918ed029630880a4840b17cc6df41f9a48e12d20fac5970a81043e32d837280f30b6403c4103821e040a0f6c0bb056104e64ba813883cf0e443c241db869e1bcc0519194838347bc68041b1874207a40d841bf98c225c467841b9961e2c342ea8b1283630d44170410b821644020aacfa3188a193468041378d8246aa099ceab1e761574799413193221bc2095c3a90575046665e92df197d042e7d28118807f18840f5873f0eea1b5401f40f781b615c2078cb2f16862bf42ea8b3e81d306543b840918c4a1a52016c75d0565007e00f862703aa00b416c856300f1016e1078a94805b016c3f7802c80b7189c00f81d4805b00b40084025804a07b2025c7390af2128a01fc3e10fba1ee4085402d805a189c00f81cf0262354c16c807903aa1b8c0958a0d0b3a0b6403c802d0c4e007c0ea86e3039e354c09883ad07a6100420180f10256283405c87792036171c01f89b9150208140b080e90fba012c3d0842b01ee154c78385b7223a115c048805b0372159c41a412b8c02145c31087df028612ac3d08799001204b42d040f18ef204c43cf8dd1044900b600f862722fa00b2023c6210b1e162c3ef813f087212942f7402d8c4e007c0e7877903aa0eb420086e305b201e401f802d026e499c92392590b2e189c0e786e303aa10041d6803f145e036c023884b118203c488e91571b4903c631083e11e0e2f7c120812b21822fe46cc404787c2086c730921702aa11f45fc82ac807f))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc40b341b7874233440b38cc70fd21fc46698c9f036e308c06e872d20ba21ec4408863103a23c414580fd25de3e420dbc3a119a2059c3f88c9f0fd2334c32281910bfa190c0e38abb0bf2303c8b88bdb18a208f476f8c7925da0f140db8593256628fc43e81db1995085610a836106be09c210ac22506ba08fa003c00704ee0852193c43325d210c20aec1c71575022e1938331074a188403688c5011604340ae43a5864e1884198806d02364572193c33100da363c1938d551ffd0e863f68166872b0f848da439381060234032849884fb0ad41d78e6b1fb21a2c13e41f18f16044c0f8409f85e21fc41018393013e31c41cf80f087270bc40e38aa718ce080c74f881f10fa2f641bd438f8bea067443c8ece87170e7c1d4824a85770a841cc827e809f013c15d438980fa02e2171ce5d03763a9a0dcc1b905c50e06251817f0e65077e0ef80dd038106e63f381b880cf019c870403d82b200f4472427d8d4a09f21bdc37b17510df6136835f01710dee5cb879116c50c6e18d81c286f32fd40f48c6686eb2ccc1fa8e8102e63a2a1b9c11d02422b5a1b7cbe3102a33b21b1cf4f1ea6117470a435b8776460a04bc097002d09de08f827686b30e74417893e86ab464c13d426b8db209ac36f43519d6e38540b88f5c867f1c5c19f434b91d6023c1c786bd127a139a19fc42321ed0cf60118f1923ca37fa004c00922a10cde2898f0f08d611847bf432f849a2dca183c307059a0daa195c36b1dbe0db2194c9491eb50c861ee835486370e0c885431186c20d6463b424d86c20d5c5b6406fa30e01bc8fa4241878a176a0f8c1f124d203e211ac5170a3e04ea0bcc24103d209b2091c093038a083a080c23506fe048a015c02b020205ec0bc8ddc805737a475c81771d05009e015824d072a0e2401386f315810c3e069835d061b01dc1364233829208ca181c38524690bfe0e0864d03bd016e1ec87c500b5001e0038ad485e3001c4aa42ef800e4bc2176c00706b50ba6003875885c7001c68b42e1800e339a167c0070b510afe0038c108577001c62342b1800e31fa157c00718e90aae0038cda854b001c58d42a1800e328a140c007177109fe0038c5884ef001c6324271800e312a136c00718d5097e0038c6c84b3001c5e3424f800e2f82125c00717a509060038bfe847f001c5b04237800e2d3a119c00715e108960038b708437001c5d14215800e2a8a107c00715c108260038b9283eb001c5c141e7800e32120efc007195507460038b888383001c60d41bf800e30fa0dcc0071a2506ae0038cf882cf001c667415583ce41f20a6c14d02aa059c1118ebb0aba3d5a0c6c5b10aa505fe6b184470931059e784855d1d4505567b282231e1905367728e9d1dc1050e3388fd6803f1bcc3858027003d04d62c685270b1d049684b8e9880631f0c018411b8f7e458208cc991055d03ee218911f0072375a07bc38320b503c61e483ed10f621f47d18fab220206fc68040e58bd207d4944833e81a7001c65c40cf800e2f4c9148c4a818f188410440b9800e2e82052c75117d1027e5128b428127001c59d4091800e324a03cc5f1258901de00380d2809f001c1ba8bc6808f0b248c49122803f08f41ec906507e60adc11e83d920ca084410780c707f609d2008c8510621001e00f809f0022001c03c804f008e01dc2f5839f012224ac4a18c61131a3122048c0770bd6027c003809311a6204c5ec8b6280ef004400387e718e100c654b858e8023007c0678077000e31bc0238031002228cc04f800701222c4463080a5125618a463385e70ba628a2052c00718c2184431283bf008e2ef43d3859d118e232446688d3252e22c419e881d11e2204c0c18b3d014a02e41bd837d1c9e319c3c585e706e2476c8c2816b0db6365a067c0471259027e0238007189d02460d780788063001c0278078800f011c31381d7008e0244003801100620d7403c862908c624aa04cc4ab0011001e018835d0732004404883bf031e181c16c8047000e01e41f192970b2e168c92388a107de21ec43e8881145e401c435881d0c2228a406780990b82170c646836713960b2c1e2811305c60b7c1c0878b046a092c70f847b098a3922003c35d0c4e001c0fc92968063004404887e7077e063c16c8047197a03c403c86250c5232bc737892b081e18c446388cd1196401c458881d11e220ac04f8c1f017231dc0c1814b02fe272c0ef80a31aaa479c3d6803109e215ba05cca39140a02e407280e709e903c602392531966011c0908631119620ac4bf8b72814b1bcc38987030e961c9c48c409f8c06189c691872d013e028c05284211396129427140b9814602e425780fa819f056447280d1132d026605180bf017208dc07d409185b201dc08d83a50b8a01e404c81190bd6011c31380f10122241c0678c8d131a33c2067c01101e20b641d285c502320d7431285eb031e189c28b8b7b095a033c2cb85ad143e192c07380f70f161f444f0890d042a3222078c2d9074a171408c818f01e230e482e888311163ca467840f186ba18941d280110a2e110c5bd80f1095a0fac06788830b2e492208cc6250bd60044304818f008e32cc28b844316f632bc0c184ad1e520fa446488cb1f5620ac3e8878b224640342a68c9f0226165c535409980f2046c2e283a50bd601dc16c80471256024c46388c9119a) (ReplayFast.packedGroup 6 0x52c0c042ff8cae0bfc006903688b717c42a5442981ca10a42724307860e0db222acf4f1c2a0f347af4429a0061b9c3c140118ca21abc00888fa86871154809834287cf23dc87f833686bf1e4c8a887e4861b186c88e8e690c790c067b08e4885ff196421584b08433086455a411d823a0c320c0c3b900fe0602171c6692262431209ec30112ce04f2152cd37018607f419f865e84e312ac3c1425f847a0f642c28428848f120423f8dee846f18042054225838214120fac2b71e4907063f787730381006600c83e7073e097a0e0c5030356140c1c48503038201dc10a82251c090706281807705c608540e0847d03ea089479184f10ebe3cb2112c07706d907d603b82150ff90706112807704e20d7c03e845b03be070407e88191f46209c17f82a503ea1dcc3d689eb055e1eec3e0836d046e091c3948e0488b701dc3b981d506da03261ef822500fa09c41af818f1c0a116c1dd80c9047a487c1cb83031181116e13882250496412c966433583ce0ac46a5825885c7140c0eb4237827e0cd417141f58ebe35520e8c237043607d461481d088b30f6411e8a8088af19140724453834200aa227ce130399113606181cc88830f7c30f88b488770a3c792441f995e036c58e441d9cee39e41d78e72860700cc01b830283b717ec28b916703b6178a20dc1c700ed0fc60328732859f0b3c45c83f0882b008c32284148833186c5bd441580ee0df48d98ed8881f06846c4432d865a45aa194c91d06523d542b38f6686531574194440981ca010c015439387260392202c3cf0e9d0c461888cb287f70e7490643f98bf6463a0cdc19b1ed90fde22b86ca87eb115c22943f188ae106a1f5c457214d0b3e22b82ce87af115c22043d588ae42fa0aec46702b90f3e364815c879b11a40ae43bd88ca05721dcc59f02b90ece230815c875f117c0ae43ad88ba05721d2c45b02b90e4622c815c870f11ac0ae41b58c3206d206fd03501bd0d8e1b08ae2803f0adc00f40318c4200c20cec5f5033905e63018178821f19a408743538fd201da151c3d905450d461cc83bc868b000c4c3432f86ba284a08dc11b06a10c5e6e7905c862316940ae4309866e0e842d785ab085d0bde395855d0ab63aca16acea90e56157c79c42c9847a0ebc1e983968573191419b407f80fe05720b6c51d0f7a1dfc8f084ad152d00ae015816c82a31b1403883b280570544015428382ba10f41b6808d06c509ae030867b09d62c7a121c28f0b0a10f210cc11f196505b60158d5702da05c46f041798f2a35220bbc26b01c905be5ad817b02de3ab208dc11b02f6314a0b4cb0102d205b40bb8dea82d71b1435c83a082d33a6474281711bc5039607284a302b9055e01f8cb682a305ac0b9816f1bc9046e71681731bd5037e80991ab055101a621d815c80ab27940ae404b8bae146c855403f8b3632ca003c62501be057427f800709ba00fc02581eb0ec6277a025c03f0fde001c26e84cd09be1c4406f815d09fe064402581e30bc614642d983df038e4a9c08d90170386034448d831707421d9c1b5828f02a1012e32186d30e7a06443b581eb00aa178c36183a1055a00cc333851b0b6500fe00387090dfe188c45f4007800e015406f815d000e1114223862309fe06440f58d370f7200fc2bf87330ede45bc02540558c4a25b40f54007800e037c0ae84ff00aa1fb43b783a51b6d0156003806907be015430f81c9038e0dac14782f70236070c068891b02a30b8c8298e8a80ab001c03480df02ba13fc3a38191037201dc1be87cb06d2107431287ef0e7e07ac69b81d70eea35e487586091e5e1b4c372805505e101a615b823d23d500b61ef884b21a5001e10c80df02ba05e427f8747005a109405f803b09360b242d781b900ee1f2c1b4872505e20df40038e94805b0574369874707be05a4425815702a20d148ae8069048600b20b4c15d02f2188c109851f0b1a16bc2d681b900ee1f2c1b48ef90e4a0bc41be81688433037c0ae81790c4613fc0c8833707420b5426584db0aee23cc10941798c460f7c01985b520ee070a08dcd6b12ba031206fc11b01be07241b5411b81be01dc1b440e782f202e206fc0df01ce072414740e780ee02441a9826c81bf037c073807f1c09039e141845704320c24073862302350a0e15c836b051e115c046831081cf1dcc15c8457011a0864073844f051e0dac14143118ee60a0e3b78e1521423d4a10cc7ef043224ac22b808d051e0dac22b859f00fe385c2db85011c29086610c82b905060a3e188832e85070f7c22b8219011a0ae41b58e0302a2055c09f828f0506140403f8e14851f115c04689310ee607fa141c747035e06e403b81d702460244136807f06a60a3a10cc21906d60da40e480768433115c04682190a0201fc03b837d1c0908661ef8e0321a608f41c3839108ae02340a8815700d20a0c1d681c90432060c792421984320ee41d083c38ec613921dcc91310490eb603b837d1e490206040815c866f128419b815c8757405415043a5806641dc6bb43a1893a12dc0ae416382c605721a7c7cb0e8e06e213bc41902b9076e04e8a2281c30edc070419f8c0217e41d5881f1f560d3c0cf8a8d0bba18520dbc42d0689059e37d874a82bb076c0b387ed0fd2334466981b7198636840ae41db9642331c30c80db03b6327c13b8fa719a509de3f4816683b7)) (q (ReplayFast.packedGroup 6 0x24e00c90db020a0a5404881c723320f6411e85b1013644bc04982b2813700641dd85ff031e186c11a8a6f06a9024e00c81c7097e19145ab40918396006203bc4151af6087c1158dfa80cf0ddc59a405181ca244c17e4037992a22b4072402d80063baa010cd3b0ff9006600c802d012500660d781cf03aa006404880210faa06aa00cc40100ee100c1be80191e49008620181cb006e01f4028807700ce071401080d902c2026c05c80190139036611f84130412436c0908e8e813700dc0e2806702c2072c03b8075076218140d68019013502e686480678802014403a802b0342039c0288075017206940b78051006e0ec40e280d900ce06b2073c289039600dc03e87eb062a07141194051839600dc03f807d0fd60c5403b823f04360bbc028409b825206848978d9280a31604104403783961fac03b809b006e0bc439284031e8500de0e5807701361fac01b807f0e4a0bc41be85590032121423c849106d23d447b48f590d4e024402883d7112640048bc807d047e247c10d409b806e16b403f4037806e026c0e58077038a48ec07784d303424324073409b8fd6072c03e807700fe00dc04d80750762071491d906902a6074430481230276039c86481ac8247145c091415380ee0062091c421139a126c0359038806f026c0e584030802027406c81a102a6039c0ad8931006d036603a8e4302f60362073c075080200aa04dc1cb00ee01d41d881c5031e039c91d884b20d203bc1e984010c42250404d80eb00d6163411a802a81cf100c03a840101ce390c0d0894681cf1004201817b01b2068405c40d980ea06a205cc075128d027603a8d931e7606845924037844a142200cc0b9080602741be8019080238ec1be84eb006e230405485b508b2397477f8347037e0a143ee8f2c803302741be8197080200643b680d90245006620083b1031e0224043905900c602a479385c9117a0c0c2e885cf03f20b2400c40d984fa1b7c0df849501b235ec8398e5c813b0df43f580e70762105420081f7227e18141784099a0fa02642c14095813a0254807416580fe20120a5c5110b36267208ec3871c1504066e18dc5070e34aa07ec6410741034e6c48556819f1b1c07240c9878e0cba016c02d080600b40e2840100ee0df408e838917fa3812016c00703ad00664c5821c800f071c03b81c50032071c06980fd058e0d3c15e80cf019200b400389070032001c05f81c70ede281409e90771b6d03f60e281c7005a03f2067c02d038a071c07e81c5003218240e3802d0192034c06781ad070a0e0c080876b058d040619290cf029e139421280fd057a04040dd81110ccd04060e186710b6a052a067c019038e03240808421084a436c09d81a301a600b430481c5031e033c86780fd057a0f7c0c982930385033e210842502760424067414b85da0d940ff4101838a00640e38101005a1394187836d0ed63c92080c1c501a6071c01682c701fb08544d640d3805a071c00c81c50186034c27287490e221fe2069c019005a03246e580c3192a109421090db20be042406989dd0e22278c85b831a81a7006406183bb0c1207140c78b1f019f1324065c6250bc503260e381c5042a01fc04680c9005b071c0e2802d00fe023410a80cb06da3812065c773038e142c016c1c7038200640e28701038e07140e0802d0ff1013e17b82d4805b07040e282c7038e006430483bf2382039c20a40198836006402788e5038e0714016872911821304483402d838a0db40e380cb019e0854501802c819f070428440cb838e071410a808d00fe1414064c36d1c29013e0e381c5042a2834016807d06da0324027808d077216dc70b40c9838e0b82027c1c7038a0854016836d009e070403e80c91c2a359c3998f250ed60c02064ce151ace0ffa027c1c50ff2034c03e87fd07de25cc068887f0146192c41589cb027e044c1b1402d838e02e200cc1c70172071c06781c506ca085403e82250fb2006410a836500fa08940278e151ac226cc0df4019838a071c06482a1042a0d94067807d0032013c13f8e2510fa21ac16582bb0e8e06e4016824f03d206c416f878b0f22044c20382aa805b03241ef81c70032188c03e80cf038a0d9410a818f07760adc11e83ad1c0a00b442489408193071c0e2821506ca033c03e8019009e1d1c0dc83df044a01f43e482151e4a369c70a82b70716032c0b283c50482392443d88810166209c40e828101fa0b2c068884f1c0604fc3b08100809f08943a381b905623c9470a80c903ea0adc4518259009e21847cf40c983ce0afc39482288033071c03e80cf0e8e06e43e581c506ca085450682250192077c1748019110220740a581e71a9a0afa0a5c22500fa052c70a86471d6d077e15781df029639b40dd8eb6819308943a381b9038a08540f580c9056e032a0f5c62503d61eb41f7887d109a07d4453826c83eb1d1c0dc81f50669033e0e28365038e085405c807d019e142470a80d30c8e0d243fe40cf838e07141b280b900fa08540c786230a123c9470a82c701a60b1442483bb0ffa25cc11e83df01a2028c1cb81c305ae0a54135865b0cd2272c38d40cb8496033c1d5402f805e237c800884701960fd208ec11d041d0eb62d782e084df2c6464c8c771e36322202ec05d04dd05760ae8f731c420ecc7b5415d88ba05741d68f7c88bb389c1c88e2c8303) (q (ReplayFast.packedGroup 6 0x70450e8403039a03e41b581ff851e07fa0e0c1c114a60732105c6f5203e0cf2104c6f5203e02ac19e42038dea010c0408e0a823b047479e41f9817a03920fbc1f7082a08ac1168e0e83ef10544148e0482bb126c0ae402b881e00aa012c67f004907d61e0808b128d047608e8f3a801f025c80b801d001e12ac6ca41ef80863cea0f5c0431e4907a655a8cbf040635f20f3c0b105f22aba0efc66920f106ce32d81b283b745ec09b408582460212001c0e500060cda0e2c6df0389075e24389a083ab046c80941d186ba2a9a0e7c67f07ee088c46e90a51e2626641ea41cb81d60732098c1e30261072604b84e6826b04a409a41c79f0a3dfc2ae8ec8838b048c02041c1895612b400e844b002d06fe4618ff703dd068e16389210589066e07c81cc813f0d7404f4105884604da080c36d152a0daa066c0972032153c0828016805b198432b8d550642408a002c19b000a156c2ae8ec4800b24e47604003800600b48214003819a24cc28b8129020e04042f182ff0866135c0018004819b1924217890b0862195c0668336810b04a4083808480d30ee40348f7c812b068c04a4131803a0fcc09841b98fba47820d1c1a31eea0e447bf41a3812a0ebc1de8f6a800b041c0d18101000a24ea0d8ccd91a0233f46d08ad0832b025c0ca8fdc835f10e409d41978a2e065a04acf731efa0e947c24019812a00620d6c6ef003106ae21480188353110400c41a58c7a00620d1c3f90031065e7cc80188327106400c415182a200620c6d0030031060e77b801882df0cfc00c416b831a00620b1c8570031054e29b8018828734b400c413b887e006209cc66b003104de87b8018825f403c00c41298c360062091c5ab003104862d88018823716bc00c41078bf60062081c7f3003103f63f6801881d7187c00c40e78fee006206cc7f1003102de0e48018814b13f400c409b8c6e006204bc5fd003101ce1ca801880db006430e8b8520220c82035c0190bfa1acc43a86330e89019646a8018806f0414196803b012d002e00c85ff031e071c11e83bb0122002c03280370b9201ac9078dcb06b6263c03683d905a60e5a036c01922ba0d940b0865708a619040b584330b6210da035c019006e019400580910776071c0c790e106da02f4035911d030601ca035c019077608f401b818f00160ce405e809106da071c03290e11256404c21e8328806f006401b8a210122002c106818306ca01b4038800f00ca0eec0c78073124616c403540739256029419440378032002c031806d012208341b283bb038e483c321803680cb006400580910776071c2ff8065241e372c1ad80a900e6026c106806d06ca00dc2d78641064e0a0a04dc01900e6263c600851f22ba0c3432b86b90c820c22039d11d00e23002032c01900160194001807100da288411a85ab0c79019600c80650c36002c1dd818f131e01cc04d88e120f9026e1dd823d013604bc09c4073847a1b0c19c915c80cb041c11d4037a33200aa005c019001602441b380bd00ca0eec11e81c7016e0adc01b91050136251c00c81c70016058488282b713ba01942ba902322a608d40394037877600ac02180372332410205bc019001602441b380bd00ca0eec11e81c7031e0f8430e875501b200ac021803703264724898894120fa198c8cc827b0d32241420480b707cd03660818161111a082c81240b7803202440e385ff012602f48cc800b077608f40c783e10eaa0b8c0c985650e3604ec210840a814b47243aa40738032071c2ff818f00e60ab40b091170c36178a032c0bd0032002c04883bb0bfe063c05280b712560d9442485c900ca060c4848328816f006400580a5077617fc30d80b7006a08d42c680650b9102de00c800b014a0eec11e920f0e66019431e83e116bd029600c81c7242d024e3f4801880d71904141401f8c820062005c0190fd200641ec8091077608f40e385ff0016483c1ad80b706da024c10882b7003e0294154827520ee03ac0a18c9508a601ac07e40938032002c048836d0776483c05b85ff06b6024c54b89c0812700641dd800b031e071c04885ff06b60db43aa823d07b2024c1a380bd005623043ee82b2817b190c00c409380320b4c30e85b5097e0cec83e86450c862d5c36f83368087191400c404188ae0062006c14d045a087c752400b8032063c11e83d9077641941858091038e09241b6800b000a000c09780bd008200d4021809304f6003438b80eb00260aca006c72506da2e4421e917b1bde0dec7888ee91ea2386c7b486a91489002e1dd818f04be0064048836d001a063c1dd89dd0186002c04d829f01ce071c094811b068e0a5425f809d0dbe036400c411b8032030c4ee818f047a0f641dd906501221aec3f18a91163e17dc15288ad192a1904046835f02c5039e45b89c0813708f48c08fde801700641b683d9047a0acc460809b020a436c005912f095a106204dc01907b20d1c1a082d304be026c09b809d0dbe036632180b98572006204ec9f70031026e00c861b0b56076a006c01901220db40c7823d07b20eec83281c72332024c00683470fba3fc415988c106da006432190550235024e10883f30e16388a006c01921b60a54048843d06da0f6404986df001a19042a28454801b006486d8105052a02440e39199047a063c04d90e1097e44bc006833702c60acc327863504b9) (ReplayFast.packedGroup 6 0x1dbc22682c68047100c00c400d803221240af8005011a0074007849914b202a401182b5122600345064023801e0064002884902be0074046849914b202a4011808312560b1c0068c95028234d40fe81cc80470adc2018913001a24aa002c019011a007400780bd07fa0014163876f0ec2126452c836b0846244c05488c1010616d41ec8911056601241228991030a1a844958023001e1d1c0e781c6800b006405e83fd011a003c15b800501d60f7c020804d038606a40458038809b007404688c120ee06ec52c816f04e501061ef801d056e0ff4424808d0082230483b912f053229640b788e9020101061ef80eb056e0ff404681c30352191c198803982de04b40d1400580320ff402f8005011a00740e6800b1b96030c14a816f01f2016c1b54005803221240af80bd07fa003c002829d1bea1f740804005803a0ff449582b7049202342598039091e07041b5836d00460f6416c81bf034621540024039803a0ff40468a590152044200cc0190072023405488c1084604b41564019803a02340078019005702f424c4019803a123c00c401d814a023200cc019025a007415688770d720f6408c401da0ee06342ee84ab003a1ad4046849700ca283429d804e80331a2c27290770e66018c156808d00c21a2c0c1849703721f740278a0c802f23a42c8401580323ea2006c14d001a08b41138ed51d363b42006c015001a087c78e855d1e29005677e8eef0aba3a82007c041002e108c015800f002a0134052809700a2007407c84ab09ce1ba437a842108e6022416381f7014a025c27386f3005201bc88e82e70c760bcc0b4406f8dea0302028c041002e1bd4015800f002a01343628def00ee005c37a80410056003c00a804d0d8a37bc35e86610846026c01b403b8136136200bc0410056003c00a804d002e1af436086c50076021c2018073058900ee09785d90956195c200803786420daa018c3ef1f72272200bc041005604bc09b800f002a01345488693002e00c4240824700ee0302018c12f095a029404b8d6302fe3edc043840106d60db456e80e10399005e09784ad0bba02948098071223a046c89180e5050e2e1447080d9006200d41828415087a27ec1bc40158d6e11d40ed400f80560104052800f08ea0f0a007c02b008200dc2118015088a1b140074015812e00742558230801f010407380370dea01346f7836d06d60b6c21084230056040c3d18425014a025c00a90cf064a003c360844910a607341ed86710201005602080e7006e1bd40268def06d60db416682db0842108c01581030f46109426481e30d82112400b80150a42136407584bf020225141c680ef0141005e6f7836d05b6005c429803b0396136201dc36b021a04242bd8306806f0104015804d026e49f409b80a50ed603d2015c3f1008202fc037803b005601340528051057a02f407284210846132c26e83f302622adc36086c50892040c6f787a306d60db41ec8101006e0c1c93483b71f2e0aca028c0bd017e00ec0158041014a039421184dd0eea0fcc4c58050817f0104026802b007601bc05f82c7018a046c80982fc818b0104052803b009a00ac03780bf01ca132c6cf82c703ee025c0608151202601c4362898b0c76029c479821321961ea40e640c1858e0bf205fc0a508ee1204019839280df0fc4037407787fa0bf2037c03b009a022201dc02b009a010405284510d6e11d423f806f01761a2c0c184ad0122100420180c500ee00ec0fa40bb812e02ea037c04108ea1adc015804d014a025c03780bb803a18cc37f86d880df11fc23a8451014a1a3434586d50306293c03782c700ee02ec8fa92a70342069c18340bb814a11fc34586d508ea060c527806f08a20b1c03b84ad017600c41b540bb807602fc1638077078207340ac836a80df12b42289013223a00c401d82c703e900ae0268041014a025c06080bb019603b435b847f1522293c319801d0056404c018911c805711fc0528a4f08a200ac0378401080601da037c0bb01820294018836b044100ae34681ad08fe029422880c300de47d40cd84010055066e09e81cc82230b141f081a281db0fc40658041014a07e2065c0970082029406080bb0dea11d426580a7009a404c19e40a78252111c213404d814e244c0658261008203b40268c950d0e03646e5819b06d5032e05389130082108c05280f9088a112406540f9812e007454892d88197029c02080ed009a109423986f5202e1b3434389131b9632541728425014a025c065814f064a005c2008111039a06f40dd88071b25032e4898687192a109421080ab09920c4c13180cb002a148404d81948197372c00b80cb07a2066a065c097078204340658160814f010407680a5014e112405e84eb01c9029e02080a501da029c00e8697026e02f41c040a7812e029a076c0a5012e1adc23a8691003a029e255863303a60632026d2f3017a029c02080a5012e03944928423084a325448982c11e0e3494026825b029e0c948678a61003a112407089b901da113c16240ed812e038405282b7039a03b407c81fe814f010405e80a6838309a41338136814f4bcc05280e5124a0f2a022cdcb0399010605e80a7008a023402040a78d6e1b74348804322d2114480f8934808b461c02182030dea025c104820b0d3a011464a81fb014e349412d8d53017a17dc27386c10806)))) (q (q (ReplayFast.packedGroup 6 0x943c7835081b30d845d440cd80be02a401c400381fa000a065c0fd0345032607e81b0818f03f4475405b81fa016a04dc09b02a900a607e8028811f03f404740c581fa1eca05fc0fd1a3102ae07e8d06812303f465e407381fa2b92036c0fd19d5014607e800f167e01948808fa310f600665ec806c801f03640e680fd001e024465e400f8032024458e8189003202440078ca7195e186407184a7183e024c65f87c900a217d437b800b015209bc05590b3014620ec6a9884d1f56205c65984b90a4a1f32007c07301260064048800f195e18646948c1f01521f54137400f803202440078b7280e700640488bd7083e32bc30c869f183e024c65f86f9075223bc3938073017e02f402187ad018a01d4063892b0f8609bc859885910e220ec0518c4f1f56354c3e985f11965031e30c81491df606d441e80a3101a06ac7e68421196503163ea832318ee20645c28fa31df624aa060cd0115a2303c5f740a9831e02a205fc61900fe0594191820710322e147d18efb141902ee602810b1685019e0788b1100ce2d0a040cc8106ae1ff403e8b86801f03f403a800f010102e65748a35193102ae07e8caf197a2c740ce91d7216501460288d3317de3c6c57e40a98b0a002a04cd1652555025e13b8043017a3dca043c733026e09c4097406b81fa02140e2405381fa026c36f808301ca02141af403781fa1b7c04180e5010a04f2004c09b0856145c5bd8085032a45bc25583371aa6002451e8036808b03f404d8097085610b400386df00d602e408e813d0586145c01980c7013100b604d813b223628f481b8053005a3554022406b8f5e0732020c04101360f7421080a51a8a1f944ad83210f82277c548868d0359010607e8953084202940498097014e073409e809d093201ac2c280870081029e07e80c31aa608dc005811503be1d12038c05f01ed01a60218068802b026c07e87c3002a046c04b80a501262e143db81cd11e606340e480710c723fb200ac11b02b643ea009c11b0f86004c86490fb2195004e04d811b012e024c5c2923b01de0a9c00a812d00261aac0b64015814a108c0b7801503550236090808c8143026c4d5406180c20332017c689005d012e28b804a812b03f45ab408d814a14aa019c5170065022e1cc80c8811302941a2408781fa3932012c22f0049020e24c809480ef041c2064071814a2852037c12104a501b607e8ba480cb03f467e40638246065a02fc0fd0589017607e865280b7025c1a54035806a2c72028ccaf18522f5a027cad71a4e3372026c07d03cd01266ba8e2c804300840be40418a9a05ac28d8daa806f10840f09037022a457a01acb431a662c9a019c0eb032a06da001c5070005003e052800e805714442cd8532804f055c4c98cb6803b19dc894805c802f48641e48cc0801f00140d9865b0056005c00e8027084a244c64a800f000a0b441da8033090610ea019c36b028a10d417585df0f11009e1d081d502ed007600b802b000a06cc0fb836d06d60cc4168833300660834013801d05460bd428e9013017a0cda019c0050053023c0194017805600140d982c5058e0a5c1488035002e0ed46178029024e1d6c079820d06d500d632d8097038234940558265192a139c2f08c2e805700140d9802b058a0b1c01a81c1192a0734168823a806b08f416d8def039a0eec18e40338136256a015c0bd0056001432d8177084a06cc783836b0cd2198c04b8033011e01b2019c36d076a0cdc1b5823d063a0f6407485e1014e037a015c0050cb605dc0d989130679003e077844d1b25003606180f8800b001405e800f0056029419b815d0d1e03f406c809b16ae1b640068661006d00ae0218005017a003c19b802381fa1b7a00ec09b1dcd005e00581cc801b01f40528005002e003421e8e0b058a0b1c6958584801b00140064017851e001403e800d814a3852002c00d000a1ca4325801d011a003c2da867b084a04dc0c685dd002e046c03284990d6a008c8bd4017803a023400680050b6a109433d818d095604dc0078647017a126443a868b0821003607e800d000a007400780bd1092057c00b801981b2073200bca0d01220b14099400d803a003c006848f0032023401180170d160414527867b0349005e00b88e90cf61edc0c640238da61b5405d4019a1fa0036006811b0119003600e800f011a126452c800d084210040488403173e16d41ba400d803a00140078a590032003416282bd0b6a1c440a781a4801b003c00e8499084629642da85911416003c00e8a590152001439484991226003200cc00f003a126452c800520ee46640e680a91b96244c15e800d84f2085a002c01d001e025c00c808d000a0034094811b0806008c0e6805f005602a404185b517f616440d285dd0066126401a84e7018600e607e82c6806b02ac3b587dd0f6a0b1c0d19299001500ce00e848f00720632015c035084a00cc52c8a150982372c13884e48047023400e8403023604a401188c10376045c52c876b0d16005a011c3df0352070c2da842500822962006c019011a0074007800d01d60f7c01180b70352070c2da84250056010627283c31fb212240d14023801a0f7c075808d003a41dc4608425022e008c1e1868b2481008e00e808d11821094007802a801b017c05e8019003a0034247802300720f0c27282c715223f6435c81108073) (ReplayFast.packedGroup 6 0x1fc659831101f6025a008c009001602dc04880070086004c10c8311017a004474c401380fe064428b8085032602f4035803b004600cc0dc84fa8023034c6c48011097642e428f81348023057482180e4801f17e43e48187023e0dc42528011005500364958043005d002e004800700160194568800d01822fbc05788ff06a63182006c00b0012001c568839d00260fb443e881f1d3e33c400680930086003c6804013801600240038ad103220f1c1e28c331912024c2c28d01242a3182006c0090016001c04980c880170034005887d0031002e006800b012602fc40f9107113601b40558043001f02f40cf400d8126010c00480b7001e02f4005800d0026005400b892b027a00bc04e84211ace021c04140178012002c006800f00260f8c05b8015125604f4017809d0842010403a8d6714ae1ff40688b7903da012c03040158a4612cc1ce8009016e06442ac84430326295c25683ef07d221f401b80632596207c08982fb03323d747a780ad059d004e1f180b70322023405e804300a600bc022842b1256282c016400f80120f8c006800b016e0644021800f181e17e48b8801318ce2fd400a8c8d13b221f41008b9700ba0b44002401597ea319c0048191172e161401480048027003c2fc87c9030e002405b8e9f13fe047c4168d7d0c7e027c379824d15ba24ac1b8814b094a004620b8182801f342c06c89fe801b00240058093001a003c67685f922e2316c0088c2b078e03741ac8acf03e20202008c0090bf245c462d83b507c6001c05b81910b0a384c6c18c81010209441e289d901a2164c027887d10fe2de405e8163105624ac09e9225013606040218094801f024c0068009000e0644437846d01620fec05c8c4511fe01f42c28b62801b00240038f9506de0e3c05a8c0480170024003807300162b1c00683ef10fa3eac7678034801b002400383611509002e0048007006a002c0688009000e037454e80a107be01cc05b8191001a1bcc37c8d37152608f454282430656001403e8bd912e607ac32d8663110221fc051829b108223c441580cb154e0084393811306e61d340a183ce801b0024003800b01a2037454e80a107be003403a807f014a003c1a681d102f605d41ab8ab1007a0b341a180bd01120274092400f814a0024003807307de00c44408ad711e2048421080cf0e9d00360048007150a00240038073000a0d845ec8031110221fc56b88f1105614642028021022601ba005c009000e01cc0498ae900162a4c37c80bd0086003406280051509003673d8f8703763b2c0b881730ff9002e00480b70016017c0048007016e064454282431b39002e004800700e6024c1f18ae9016e064400586f30e0e1c5c0068a9d047a44cc4208aa703a20ddc3fe81eb15ae01fc1b3812108860102006c3c70e5a22aa005c009000e00340058a9d20ba220440e8d9b1509002e1f18191047a34dc899800a801b00240038aa703a20ddc40887fd15ae028c03f8421026d002e62a81f31081002600783e5039a024c00d800f00a20f94012892b001a2d0c0048afd0186002c5c280a9017a010c3938279161203bc730831700b61b1c00a841c801700340048afd0776006c6e580c3001e2d0c1cf8b2f07ca0094495818f00a22c6446883c513b221ec43e886310d63eac0058067166a272437981fd00e2183413c8b09072e1cb4916400b8036003c68f8b1100160b2c023827900fe1ff2004c051001a2cbc5a1800f07ca0094495818f00361be40088b1911a2276422d887d11022cd47d588f1024601dc854874f0f161b1c891813909860022008c6f90f862e14393874b025623b42df85bb0be2401c27981af1669003600783e5004a24ac02883c9002634040068bef063e01e409f814719e209bc3e18152801b003c0098d01073e438c43f882b07ca009400d8dcb022600e4006826f028e0d8c5c6400d801e438c43d886307ca24ac00d830b0f862e1405480430e4e023c13c8c33018e03bc1458005001a005c02c8011003a1af473a403986c22e32009c00f07920f94012892b0036466c78d81e5017601d403f817b14ae030c052811b0026351a012c025001e0f2495580991f460d8443d83ed073e2ea2012c01b00a22cbc0218025007202f40248d1f0842002c0538b0901de437a024c559001e0f9402180bd166a166c0f780cd03ae05847634039817a00be1dc807f0ab20124034402580a2006c5a18afd0df2009479f80c5000a2bd2012c00f07ca00e200dc00f004a00bc00d8c810746036c66c403581262ba200dc00f005e0f24028801b004a024c52b81e51a0100be0078051004a2c6459383c5003600ba012c00f00a20f9401282cd01162c9c0598a7301262d0c01a801b15fa08ec14640b380a23684017408b801e0f2404580510036024c059887b03b902ce0078fa322023402045c00f012633b478d8cd8804b003c059802518b60e64871887b1f46440466c4025801e02cc1e4802500a23ef400d809318e22ba40058c4501163402059c025164e00bc007805100363684146800b14e500960078025164e2bf4699802f81262d0a012c00f004a2f8c0858cd8804b003c1e48051003600940498c04804b0144007839b167a1bec059887d11022174426881d11e2095412b84bd01fe059c3a781d906fe08e433e83cd045e1a8c36888df005e400442388d722f2)) (q (ReplayFast.packedGroup 3 0x236402a80ff01a2037406a80d700f6307c1f580a11112223c09f80011012216c0c582dd1d61004600480b70016001c55a801504320c640084015801202dc0058005194e000c6578007156a004e05e800d0842023400b4005801202dc003800b156a32bc00980908007002405b800b000e2ad40018219000a329c0268b72800b002405b800b0006001c10c8ab5012632fc0f48d7d0f16043c00240038006046c00480b7000e002c55a80151346108400bccbf02f200160028b72802b002405b800b195e02440038ab5194e004e4378011812632fa001c0110026021405e80230005004e0048007001602dc4b58043194e) (q (ReplayFast.packedGroup 2 0x146538001002632ca000c009016e002c6578003000a329c0068011106222bc416892b000e2ad4291811f040a00043c58057197e18fc379800e801b007c052800c8003002400580b7002220c445780031256001c55a8cb3040a08642f980270d0a144401f883310be20740028caf14122f5c05783a723ee) (ReplayFast.packedGroup 0 0x48007016e002c55a8caf0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33141 : (runProg 6 (evenMask 217) (s33141,get4 s33141 0) p33141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h8 h12 h24 h40 h60 h64 h72 h76 h80 h84 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s33141 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3320,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z936,Z4535,Z936,Z936⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5501,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 Z2360 109),Z6811,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u12 Z161 12),Z3617,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1161,(R Z5083 u84 84),Z1161,Z1161⟩,⟨Z1853,(R (R Z5677 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u49 Z2528 49),(R Z7176 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3868,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,(R Z5227 u103 103),Z1355,Z1355⟩,⟨Z2070,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2070,Z2070⟩,⟨Z2764,(R Z7568 u24 24),Z2764,Z2764⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4296 u84 84),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1483 29),(R Z5380 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2230,(R Z6402 u24 24),Z2230,Z2230⟩,⟨(R u113 Z2928 113),(R Z7771 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3399,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z992,Z4604,Z992,Z992⟩,⟨Z1749,Z5540,Z1749,Z1749⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6840 u40 40),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z244,Z3677,Z244,Z244⟩,⟨Z1186,(R Z5119 u103 103),Z1186,Z1186⟩,⟨Z1869,(R Z5717 u103 103),Z1869,Z1869⟩,⟨Z2575,Z7314,Z2575,Z2575⟩⟩,⟨⟨(R u12 Z475 12),Z4146,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1384,(R (R Z5274 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2133,Z5978,Z2133,Z2133⟩,⟨Z2784,(R Z7633 u24 24),Z2784,Z2784⟩⟩,⟨⟨(R u80 Z708 80),Z4346,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1505 29),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2253,(R Z6478 u24 24),Z2253,Z2253⟩,Z2992⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3465,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),Z4652,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1789,Z5579,Z1789,Z1789⟩,⟨(R u80 Z2479 80),(R (R Z6974 u24 24) u40 40),(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z292,Z3737,Z292,Z292⟩,⟨(R (R Z1250 u72 72) u84 84),Z5158,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R Z1950 u40 40),Z5754,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2615 113),Z7353,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4190 u84 84),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1407,Z5308,Z1407,Z1407⟩,⟨Z2175,(R Z6138 u40 40),Z2175,Z2175⟩,⟨(R u127 Z2828 127),(R (R Z7663 u24 24) u40 40),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u80 Z759 80),Z4404,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1552,Z5445,Z1552,Z1552⟩,⟨(R u45 Z2300 45),Z6582,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u127 Z3043 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3534,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1127,Z4703,Z1127,Z1127⟩,⟨Z1827,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2511 113),(R (R Z7110 u24 24) u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z319,Z3797,Z319,Z319⟩,⟨Z1329,(R (R Z5184 u60 60) u124 124),Z1329,Z1329⟩,⟨Z1971,Z5803,Z1971,Z1971⟩,⟨(R (R Z2680 u84 84) u124 124),Z7513,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z561 u76 76),Z4238,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u12 Z1430 12),(R Z5347 u84 84),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2203,Z6250,Z2203,Z2203⟩,⟨(R u128 Z2875 128),(R Z7707 u40 40),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4470,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5476,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2326 109),Z6753,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 (R u127 Z3245 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z960,(R (R Z4541 u60 60) u124 124),Z960,Z960⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5523,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2364 109),(R Z6820 u24 24),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3632,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1170 u24 24),Z5088,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1857,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1857,Z1857⟩,⟨(R u49 Z2532 49),(R Z7207 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3876,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1359,(R (R Z5232 u60 60) u124 124),Z1359,Z1359⟩,⟨(R (R Z2080 u72 72) u103 103),Z5848,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2772,Z7579,Z2772,Z2772⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4314,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1487 93),(R (R Z5392 u84 84) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2235,Z6426,Z2235,Z2235⟩,⟨(R Z2942 u125 125),(R Z7799 u40 40),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3433,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z999,(R (R Z4611 u60 60) u124 124),Z999,Z999⟩,⟨Z1753,Z5554,Z1753,Z1753⟩,⟨(R (R Z2456 u40 40) u64 64),Z6849,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R u8 Z251 8),Z3684,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1195,Z5125,Z1195,Z1195⟩,⟨(R u45 Z1886 45),Z5723,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2579 49),(R Z7334 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z492,Z4156,Z492,Z492⟩,⟨Z1390,(R Z5286 u103 103),Z1390,Z1390⟩,⟨Z2150,Z5994,Z2150,Z2150⟩,⟨Z2791,(R Z7637 u24 24),Z2791,Z2791⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4358 u60 60) u124 124),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1509 29),(R (R (R Z5415 u60 60) u84 84) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2263 u60 60),(R Z6502 u40 40),(R Z2263 u60 60),(R Z2263 u60 60)⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨Z88,Z3495,Z88,Z88⟩,⟨Z1095,(R (R Z4664 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1801,(R (R Z5595 u60 60) u124 124),Z1801,Z1801⟩,⟨(R u49 Z2491 49),(R Z6984 u40 40),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3759,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1254,Z5163,Z1254,Z1254⟩,⟨Z1956,(R Z5766 u103 103),Z1956,Z1956⟩,⟨Z2647,(R Z7371 u40 40),Z2647,Z2647⟩⟩,⟨⟨(R u12 Z519 12),Z4198,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1411,(R Z5317 u84 84),Z1411,Z1411⟩,⟨Z2180,Z6178,Z2180,Z2180⟩,⟨Z2841,(R Z7671 u24 24),Z2841,Z2841⟩⟩,⟨⟨(R u80 Z813 80),Z4414,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1556 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2304 45),Z6630,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3543,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1134,Z4713,Z1134,Z1134⟩,⟨Z1834,(R (R Z5640 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2515 113),(R Z7114 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3824,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1337,(R (R Z5190 u60 60) u124 124),Z1337,Z1337⟩,⟨Z1975,Z5809,Z1975,Z1975⟩,⟨(R u113 Z2714 113),Z7519,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4244 u60 60) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z5355 u84 84) u103 103),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2210,Z6274,Z2210,Z2210⟩,⟨(R u128 Z2880 128),Z7720,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z894,Z4498,Z894,Z894⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5482 u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2331 45),Z6768,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 (R u127 Z3293 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3337,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z981,Z4546,Z981,Z981⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5527,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2384 45),(R Z6825 u24 24),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3642,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1175,Z5097,Z1175,Z1175⟩,⟨Z1861,Z5698,Z1861,Z1861⟩,⟨(R u113 Z2552 113),(R Z7240 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z455,Z3881,Z455,Z455⟩,⟨Z1369,(R (R Z5244 u60 60) u124 124),Z1369,Z1369⟩,⟨(R u45 Z2084 45),(R (R Z5860 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2776,Z7585,Z2776,Z2776⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4328,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),(R Z5397 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2239,(R Z6450 u24 24),Z2239,Z2239⟩,Z2965⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3454,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1009,(R Z4628 u103 103),Z1009,Z1009⟩,⟨Z1760,(R Z5562 u103 103),Z1760,Z1760⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6858 u40 40),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u8 Z262 8),Z3716,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1199,(R (R Z5135 u60 60) u124 124),Z1199,Z1199⟩,⟨(R Z1920 u103 103),(R Z5730 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2591 49),(R Z7338 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z504,Z4171,Z504,Z504⟩,⟨Z1394,(R Z5290 u103 103),Z1394,Z1394⟩,⟨Z2157,Z6010,Z2157,Z2157⟩,⟨Z2806,(R Z7641 u24 24),Z2806,Z2806⟩⟩,⟨⟨Z741,Z4376,Z741,Z741⟩,⟨(R u93 Z1529 93),Z5424,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2279,Z6534,Z2279,Z2279⟩,(R (R Z3022 u60 60) u63 63)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3503,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1116 u24 24),(R (R Z4683 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1814 u103 103),(R (R Z5614 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2496 49),(R Z7056 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z300,Z3763,Z300,Z300⟩,⟨(R u93 Z1287 93),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1963,(R (R Z5783 u60 60) u124 124),Z1963,Z1963⟩,⟨(R Z2652 u60 60),Z7492,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z551,Z4210,Z551,Z551⟩,⟨Z1415,(R Z5323 u84 84),Z1415,Z1415⟩,⟨Z2185,Z6194,Z2185,Z2185⟩,⟨Z2867,Z7694,Z2867,Z2867⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4442,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1580 93),(R Z5456 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2314 109),Z6674,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,(R (R Z4724 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1845,(R (R Z5650 u60 60) u124 124),Z1845,Z1845⟩,⟨(R u113 Z2519 113),Z7133,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3829,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1344,(R Z5203 u84 84),Z1344,Z1344⟩,⟨Z1996,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1996,Z1996⟩,⟨(R Z2731 u125 125),(R Z7539 u40 40),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4254 u84 84),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1470 29),(R Z5368 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2217,Z6366,Z2217,Z2217⟩,⟨Z2885,Z7739,Z2885,Z2885⟩⟩,⟨⟨Z926,Z4506,Z926,Z926⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5486 u103 103),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2335 45),(R Z6794 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 (R u127 Z3300 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3392,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z985 u84 84),(R (R Z4579 u60 60) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1723,(R Z5534 u103 103),Z1723,Z1723⟩,⟨(R u45 Z2397 45),Z6833,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3652,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1180,Z5110,Z1180,Z1180⟩,⟨Z1865,(R (R Z5705 u60 60) u124 124),Z1865,Z1865⟩,⟨(R u113 Z2556 113),(R Z7265 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z465,(R Z4126 u84 84),Z465,Z465⟩,⟨Z1380,(R (R Z5255 u60 60) u124 124),Z1380,Z1380⟩,⟨(R u109 Z2115 109),(R (R Z5869 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2780,(R Z7606 u40 40),Z2780,Z2780⟩⟩,⟨⟨(R Z692 u16 16),Z4336,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5401 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2243,(R (R Z6462 u24 24) u40 40),Z2243,Z2243⟩,Z2982⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1051 29),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1765,(R (R Z5569 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u128 Z2473 128),(R Z6951 u40 40),(R u128 Z2473 128),(R u128 Z2473 128)⟩⟩,⟨⟨Z282,Z3726,Z282,Z282⟩,⟨Z1236,Z5150,Z1236,Z1236⟩,⟨(R Z1945 u40 40),(R (R Z5744 u60 60) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2605 113),Z7346,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4179 u60 60) u124 124),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1401,(R (R Z5300 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2164,Z6114,Z2164,Z2164⟩,⟨Z2817,(R Z7658 u24 24),Z2817,Z2817⟩⟩,⟨⟨(R Z748 u16 16),(R Z4392 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1533 93),Z5438,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6543,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R u127 Z3037 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3517,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1121 u24 24),(R (R Z4698 u60 60) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1820,Z5620,Z1820,Z1820⟩,⟨(R u113 Z2507 113),(R Z7095 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3773,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1307,Z5176,Z1307,Z1307⟩,⟨Z1967,(R (R (R Z5793 u60 60) u103 103) u124 124),Z1967,Z1967⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7501 u24 24),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z557,(R Z4224 u103 103),Z557,Z557⟩,⟨(R u12 Z1421 12),(R Z5333 u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2189,Z6214,Z2189,Z2189⟩,⟨(R u128 Z2871 128),Z7702,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4452,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),Z5466,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2319 109),Z6735,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3202⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3613,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1145,(R Z5075 u84 84),Z1145,Z1145⟩,⟨Z1849,(R (R Z5669 u60 60) u124 124),Z1849,Z1849⟩,⟨(R u49 Z2523 49),(R Z7146 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3856,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1348,(R Z5214 u103 103),Z1348,Z1348⟩,⟨(R Z2002 u40 40),(R (R (R Z5829 u60 60) u103 103) u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2749,(R Z7543 u40 40),Z2749,Z2749⟩⟩,⟨⟨(R u12 Z581 12),(R Z4280 u84 84),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1474 29),(R Z5376 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2223,Z6374,Z2223,Z2223⟩,⟨(R u49 Z2895 49),Z7748,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z931 u84 84),Z4527,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1643,Z5495,Z1643,Z1643⟩,⟨(R u45 Z2339 45),Z6800,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 (R Z3316 u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3325,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,Z4536,Z941,Z941⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R Z5503 u60 60) u124 124),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u109 Z2361 109),Z6812,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3618,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1166,(R Z5084 u84 84),Z1166,Z1166⟩,⟨Z1854,Z5678,Z1854,Z1854⟩,⟨(R u49 Z2529 49),Z7177,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z429,Z3873,Z429,Z429⟩,⟨Z1356,Z5229,Z1356,Z1356⟩,⟨Z2073,(R (R Z5840 u60 60) u124 124),Z2073,Z2073⟩,⟨Z2768,(R (R Z7570 u24 24) u40 40),Z2768,Z2768⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R (R Z4302 u60 60) u84 84) u124 124),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1484 93),(R Z5385 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2232,Z6406,Z2232,Z2232⟩,⟨(R u113 Z2933 113),Z7776,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3401,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z993,Z4607,Z993,Z993⟩,⟨Z1750,(R (R Z5548 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u109 Z2421 109),Z6841,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z247,Z3679,Z247,Z247⟩,⟨Z1187,Z5122,Z1187,Z1187⟩,⟨Z1870,Z5720,Z1870,Z1870⟩,⟨(R u49 Z2576 49),Z7321,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z476,Z4148,Z476,Z476⟩,⟨Z1385,(R Z5277 u103 103),Z1385,Z1385⟩,⟨Z2136,(R Z5982 u24 24),Z2136,Z2136⟩,⟨Z2785,(R Z7634 u24 24),Z2785,Z2785⟩⟩,⟨⟨(R u80 Z709 80),Z4350,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1506 29),(R Z5410 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u12 Z2255 12),(R Z6482 u24 24),(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R Z2993 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3467,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),Z4660,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1791,(R (R Z5581 u60 60) u124 124),Z1791,Z1791⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6975 u24 24),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z293,Z3738,Z293,Z293⟩,⟨(R Z1251 u72 72),Z5159,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1951,(R (R Z5758 u60 60) u124 124),Z1951,Z1951⟩,⟨(R u113 Z2616 113),Z7355,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z515 12),(R Z4191 u84 84),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1408,(R (R Z5310 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2176,Z6142,Z2176,Z2176⟩,⟨(R u127 Z2831 127),(R (R Z7664 u24 24) u40 40),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z776,(R (R Z4410 u60 60) u124 124),Z776,Z776⟩,⟨Z1553,(R Z5446 u103 103),Z1553,Z1553⟩,⟨(R u45 Z2301 45),(R Z6602 u40 40),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u127 Z3044 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3536,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1128,(R (R Z4710 u60 60) u124 124),Z1128,Z1128⟩,⟨Z1828,(R Z5630 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2512 113),(R Z7111 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z320,Z3799,Z320,Z320⟩,⟨Z1330,Z5185,Z1330,Z1330⟩,⟨Z1972,(R (R Z5804 u60 60) u124 124),Z1972,Z1972⟩,⟨(R u49 Z2682 49),(R Z7514 u40 40),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z562 u76 76),Z4240,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1440,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1440,Z1440⟩,⟨Z2204,Z6254,Z2204,Z2204⟩,⟨(R u128 Z2877 128),(R Z7708 u40 40),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4471,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5478 u60 60) u124 124),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6756 u40 40),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3331,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z962,(R (R Z4542 u60 60) u124 124),Z962,Z962⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5524 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2365 109),(R (R Z6821 u24 24) u40 40),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3633,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R Z1171 u24 24),Z5090,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1858,(R Z5685 u103 103),Z1858,Z1858⟩,⟨(R u113 Z2549 113),(R Z7227 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3877,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1360,Z5233,Z1360,Z1360⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5850 u60 60) u124 124),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2773,(R Z7580 u40 40),Z2773,Z2773⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4316,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1489 93),(R (R Z5393 u84 84) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2236,Z6430,Z2236,Z2236⟩,⟨Z2946,(R Z7803 u40 40),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3434,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1003,(R (R Z4612 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1755,(R (R Z5556 u60 60) u124 124),Z1755,Z1755⟩,⟨(R (R Z2457 u16 16) u40 40),Z6850,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z255,Z3688,Z255,Z255⟩,⟨Z1196,Z5129,Z1196,Z1196⟩,⟨(R u109 Z1905 109),(R Z5727 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2587 49),(R (R Z7335 u24 24) u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z495,(R Z4159 u103 103),Z495,Z495⟩,⟨Z1391,(R Z5287 u103 103),Z1391,Z1391⟩,⟨Z2151,(R Z5998 u40 40),Z2151,Z2151⟩,⟨Z2793,(R Z7638 u24 24),Z2793,Z2793⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z4360 u60 60) u124 124),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1510 29),Z5419,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2269,Z6506,Z2269,Z2269⟩,(R Z2998 u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3496,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1101,Z4666,Z1101,Z1101⟩,⟨Z1811,Z5603,Z1811,Z1811⟩,⟨(R u49 Z2492 49),Z6985,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3760,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1255 29),(R Z5165 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1957,(R (R Z5771 u60 60) u124 124),Z1957,Z1957⟩,⟨(R Z2649 u60 60),(R Z7372 u40 40),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u12 Z522 12),Z4200,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1412,(R (R Z5319 u84 84) u103 103),Z1412,Z1412⟩,⟨Z2182,Z6182,Z2182,Z2182⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z7674 u24 24),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u80 Z819 80),Z4422,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1564 29),Z5452,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2306 45),Z6634,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3564,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1135,Z4716,Z1135,Z1135⟩,⟨Z1838,(R (R Z5644 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u113 Z2516 113),(R Z7116 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3825,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1341,(R Z5193 u84 84),Z1341,Z1341⟩,⟨Z1976,(R (R Z5811 u60 60) u124 124),Z1976,Z1976⟩,⟨(R u113 Z2719 113),(R Z7523 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z568 12),Z4246,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5358 u84 84),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2211,Z6350,Z2211,Z2211⟩,⟨(R u128 Z2881 128),(R Z7733 u40 40),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z906,(R (R Z4502 u60 60) u124 124),Z906,Z906⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5483 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2332 45),(R Z6771 u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 (R u127 Z3294 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3339,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,Z4553,Z982,Z982⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5529 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2386 45),(R Z6827 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z218,Z3644,Z218,Z218⟩,⟨Z1177,(R (R Z5099 u60 60) u124 124),Z1177,Z1177⟩,⟨Z1862,(R (R Z5699 u60 60) u124 124),Z1862,Z1862⟩,⟨(R u113 Z2553 113),Z7241,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z459,Z3935,Z459,Z459⟩,⟨Z1370,Z5245,Z1370,Z1370⟩,⟨(R u45 Z2095 45),(R (R Z5863 u60 60) u124 124),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2777,(R Z7597 u40 40),Z2777,Z2777⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4330,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5398 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2240,(R Z6451 u24 24),Z2240,Z2240⟩,(R Z2970 u60 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3455,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1010 u24 24),(R Z4630 u103 103),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1761,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1761,Z1761⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z6859 u40 40),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u8 Z263 8),Z3718,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1200,Z5136,Z1200,Z1200⟩,⟨Z1924,(R (R Z5735 u60 60) u124 124),Z1924,Z1924⟩,⟨(R u113 Z2602 113),(R Z7341 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z505,Z4175,Z505,Z505⟩,⟨Z1395,Z5292,Z1395,Z1395⟩,⟨Z2158,(R Z6054 u24 24),Z2158,Z2158⟩,⟨Z2810,(R (R Z7652 u24 24) u40 40),Z2810,Z2810⟩⟩,⟨⟨(R Z745 u16 16),Z4378,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1530 93),Z5426,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6538 u40 40),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R Z3023 u60 60)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3505,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1117 u24 24),(R (R Z4684 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1815,Z5615,Z1815,Z1815⟩,⟨(R u49 Z2503 49),(R Z7060 u40 40),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u8 Z303 8),Z3764,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u93 Z1292 93),(R Z5170 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1964,(R (R Z5786 u60 60) u124 124),Z1964,Z1964⟩,⟨Z2660,(R Z7493 u40 40),Z2660,Z2660⟩⟩,⟨⟨Z554,Z4214,Z554,Z554⟩,⟨(R u12 Z1416 12),(R (R (R Z5324 u60 60) u84 84) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2186,Z6198,Z2186,Z2186⟩,⟨(R u128 Z2868 128),(R Z7697 u40 40),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4444,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1581 93),Z5459,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2315 109),Z6678,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨Z139,Z3589,Z139,Z139⟩,⟨Z1142,(R (R Z5070 u60 60) u124 124),Z1142,Z1142⟩,⟨Z1846,Z5654,Z1846,Z1846⟩,⟨(R u113 Z2520 113),(R Z7137 u40 40),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3830,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1345,(R Z5204 u84 84),Z1345,Z1345⟩,⟨(R Z1998 u40 40),(R Z5821 u103 103),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2734,(R Z7540 u40 40),Z2734,Z2734⟩⟩,⟨⟨(R u12 Z575 12),(R Z4262 u84 84),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1471 29),(R (R (R Z5370 u60 60) u84 84) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2219,(R Z6369 u40 40),Z2219,Z2219⟩,⟨(R u128 Z2886 128),(R Z7741 u40 40),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z927,Z4520,Z927,Z927⟩,⟨(R u128 Z1639 128),Z5488,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u45 Z2336 45),Z6795,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3393,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z986 u84 84),(R (R Z4580 u60 60) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1734,Z5537,Z1734,Z1734⟩,⟨(R u109 Z2409 109),Z6836,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3656,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,Z5111,Z1181,Z1181⟩,⟨Z1866,Z5708,Z1866,Z1866⟩,⟨(R u113 Z2557 113),Z7307,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u12 Z470 12),Z4132,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1381,Z5263,Z1381,Z1381⟩,⟨(R u109 Z2116 109),(R Z5907 u24 24),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2781,(R Z7608 u40 40),Z2781,Z2781⟩⟩,⟨⟨(R Z693 u16 16),(R Z4338 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1502 29),(R Z5403 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u12 Z2246 12),(R Z6466 u24 24),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z2989⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3462,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1065,(R Z4642 u103 103),Z1065,Z1065⟩,⟨Z1770,Z5573,Z1770,Z1770⟩,⟨(R u80 Z2474 80),(R Z6959 u24 24),(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z283,Z3729,Z283,Z283⟩,⟨Z1242,(R (R Z5154 u60 60) u124 124),Z1242,Z1242⟩,⟨(R Z1946 u40 40),Z5745,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2612 113),Z7347,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4180 u60 60) u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1402,(R (R Z5304 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2166,Z6118,Z2166,Z2166⟩,⟨(R u127 Z2818 127),(R (R Z7660 u24 24) u40 40),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u80 Z755 80),Z4396,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1534 93),Z5439,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2297 45),Z6550,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u127 Z3038 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3527,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1122,(R (R Z4699 u60 60) u124 124),Z1122,Z1122⟩,⟨Z1821,(R (R Z5622 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u113 Z2508 113),(R Z7099 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3774,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1321,Z5179,Z1321,Z1321⟩,⟨Z1968,Z5797,Z1968,Z1968⟩,⟨(R Z2677 u84 84),(R (R Z7504 u24 24) u40 40),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z558,Z4227,Z558,Z558⟩,⟨Z1424,(R Z5335 u84 84),Z1424,Z1424⟩,⟨Z2197,Z6238,Z2197,Z2197⟩,⟨Z2872,Z7703,Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4458 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2321 109),(R Z6736 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3209 u125 125)⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3614,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1146,(R Z5078 u84 84),Z1146,Z1146⟩,⟨Z1850,(R Z5672 u103 103),Z1850,Z1850⟩,⟨(R u49 Z2524 49),(R Z7147 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z3857,(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1349,Z5218,Z1349,Z1349⟩,⟨Z2003,(R Z5830 u103 103),Z2003,Z2003⟩,⟨Z2750,(R Z7544 u40 40),Z2750,Z2750⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4282 u84 84) u103 103),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1475 29),(R Z5377 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2224,Z6378,Z2224,Z2224⟩,⟨(R u49 Z2902 49),Z7752,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z932 u84 84),Z4528,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5496 u60 60) u124 124),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u109 Z2356 109),(R Z6806 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3326,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,Z4538,Z958,Z958⟩,⟨Z1659,(R (R Z5506 u60 60) u124 124),Z1659,Z1659⟩,⟨(R u109 Z2362 109),(R Z6818 u24 24),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3619,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1167,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1167,Z1167⟩,⟨Z1855,(R Z5682 u103 103),Z1855,Z1855⟩,⟨(R u49 Z2530 49),(R Z7180 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3874,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1357,Z5230,Z1357,Z1357⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5844 u60 60) u124 124),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2769,(R Z7571 u24 24),Z2769,Z2769⟩⟩,⟨⟨Z618,(R (R (R Z4303 u60 60) u84 84) u124 124),Z618,Z618⟩,⟨(R u93 Z1485 93),(R Z5386 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2233,Z6414,Z2233,Z2233⟩,⟨(R u113 Z2934 113),(R Z7797 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3405,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z997,Z4608,Z997,Z997⟩,⟨Z1751,Z5552,Z1751,Z1751⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6842,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u8 Z249 8),Z3680,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1190,Z5123,Z1190,Z1190⟩,⟨Z1871,Z5721,Z1871,Z1871⟩,⟨(R u49 Z2577 49),Z7326,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z478,Z4150,Z478,Z478⟩,⟨Z1388,Z5279,Z1388,Z1388⟩,⟨Z2144,Z5986,Z2144,Z2144⟩,⟨Z2786,(R (R Z7635 u24 24) u40 40),Z2786,Z2786⟩⟩,⟨⟨(R u80 Z710 80),Z4352,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1507 29),(R (R (R Z5412 u60 60) u84 84) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u12 Z2257 12),(R Z6486 u24 24),(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R Z2994 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),(R (R Z4662 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1799,(R (R Z5584 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z6976 u24 24),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R Z294 u72 72),Z3756,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5161,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1953,Z5759,Z1953,Z1953⟩,⟨(R u113 Z2617 113),Z7360,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u12 Z516 12),Z4194,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1409,(R Z5315 u84 84),Z1409,Z1409⟩,⟨Z2177,Z6150,Z2177,Z2177⟩,⟨(R Z2836 u103 103),(R Z7667 u24 24),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4411 u60 60) u124 124),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1554 29),Z5447,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2302 45),(R Z6606 u40 40),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3045⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3540,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1132,(R (R Z4711 u60 60) u124 124),Z1132,Z1132⟩,⟨Z1832,Z5633,Z1832,Z1832⟩,⟨(R u113 Z2513 113),(R Z7112 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z340,Z3800,Z340,Z340⟩,⟨Z1335,(R (R Z5187 u60 60) u124 124),Z1335,Z1335⟩,⟨Z1973,Z5807,Z1973,Z1973⟩,⟨(R u113 Z2708 113),Z7515,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4242 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5353 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2206,Z6266,Z2206,Z2206⟩,⟨Z2878,Z7712,Z2878,Z2878⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4482 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,Z5479,Z1606,Z1606⟩,⟨Z2329,Z6757,Z2329,Z2329⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3333,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z979,(R (R Z4543 u60 60) u124 124),Z979,Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5525,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2381,(R Z6822 u24 24),Z2381,Z2381⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3639,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R Z1172 u24 24),Z5092,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1859,(R (R Z5690 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2550 113),(R (R Z7230 u24 24) u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3878,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1362,(R Z5239 u103 103),Z1362,Z1362⟩,⟨(R Z2082 u72 72),(R (R Z5854 u60 60) u124 124),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2774,Z7581,Z2774,Z2774⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4322,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1490 93),(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2237,Z6434,Z2237,Z2237⟩,Z2953⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3451,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1004,Z4616,Z1004,Z1004⟩,⟨Z1756,(R Z5560 u103 103),Z1756,Z1756⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6856 u40 40),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u8 Z258 8),Z3708,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1197,(R Z5130 u103 103),Z1197,Z1197⟩,⟨(R u109 Z1906 109),(R Z5728 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2589 49),(R Z7336 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z502,(R Z4160 u103 103),Z502,Z502⟩,⟨Z1392,(R Z5288 u103 103),Z1392,Z1392⟩,⟨Z2154,Z6002,Z2154,Z2154⟩,⟨Z2797,(R Z7639 u24 24),Z2797,Z2797⟩⟩,⟨⟨Z722,Z4362,Z722,Z722⟩,⟨(R u93 Z1527 93),Z5420,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2270,Z6510,Z2270,Z2270⟩,Z2999⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3498,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1102,Z4668,Z1102,Z1102⟩,⟨(R Z1812 u103 103),Z5604,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2493 49),(R Z7009 u40 40),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z298,Z3761,Z298,Z298⟩,⟨(R u93 Z1281 93),(R Z5166 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1960,(R (R Z5776 u60 60) u124 124),Z1960,Z1960⟩,⟨(R Z2650 u60 60),(R Z7489 u24 24),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z531,Z4203,Z531,Z531⟩,⟨Z1413,(R Z5320 u84 84),Z1413,Z1413⟩,⟨Z2183,(R Z6186 u24 24),Z2183,Z2183⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z7676 u24 24),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4426,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1565 29),Z5454,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2312 45),Z6638,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3566,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1137,(R (R Z4722 u60 60) u124 124),Z1137,Z1137⟩,⟨(R Z1840 u40 40),Z5645,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2517 113),(R Z7120 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3826,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1342,(R Z5194 u84 84),Z1342,Z1342⟩,⟨Z1989,(R (R Z5814 u60 60) u124 124),Z1989,Z1989⟩,⟨(R u113 Z2720 113),(R Z7531 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z569 12),Z4247,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z5360 u60 60) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2212,(R Z6354 u24 24),Z2212,Z2212⟩,⟨(R u128 Z2883 128),Z7734,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z907,(R (R Z4503 u60 60) u124 124),Z907,Z907⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5484 u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2333 45),Z6772,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u128 (R u127 Z3298 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3341,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z983 u84 84),Z4556,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5530,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2393 45),(R Z6831 u40 40),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3649,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1178,Z5108,Z1178,Z1178⟩,⟨Z1863,Z5700,Z1863,Z1863⟩,⟨(R u113 Z2554 113),Z7245,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3946,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1374,Z5252,Z1374,Z1374⟩,⟨(R u45 Z2096 45),Z5864,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2778,Z7599,Z2778,Z2778⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4332,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),(R Z5399 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2241,(R Z6454 u24 24),Z2241,Z2241⟩,Z2978⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,(R (R (R Z4638 u60 60) u103 103) u124 124),Z1042,Z1042⟩,⟨Z1762,(R Z5564 u103 103),Z1762,Z1762⟩,⟨(R u80 Z2470 80),Z6863,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z267,Z3719,Z267,Z267⟩,⟨Z1229,(R (R Z5145 u60 60) u124 124),Z1229,Z1229⟩,⟨Z1931,Z5736,Z1931,Z1931⟩,⟨(R u113 Z2603 113),Z7344,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z506 u76 76),Z4176,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1396,(R (R Z5295 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2159,(R Z6070 u40 40),Z2159,Z2159⟩,⟨(R Z2813 u63 63),(R Z7653 u24 24),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R Z746 u16 16),Z4386,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6541,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,(R (R Z3024 u60 60) u63 63)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3506,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1118 u24 24),Z4688,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1817 u103 103),Z5618,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2505 49),(R Z7083 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u8 Z304 8),Z3765,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u93 Z1293 93),Z5173,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1965,(R Z5790 u103 103),Z1965,Z1965⟩,⟨Z2666,Z7494,Z2666,Z2666⟩⟩,⟨⟨Z555,Z4220,Z555,Z555⟩,⟨Z1418,(R Z5325 u84 84),Z1418,Z1418⟩,⟨Z2187,Z6206,Z2187,Z2187⟩,⟨Z2869,Z7698,Z2869,Z2869⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4446,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1582 93),Z5460,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2317 109),(R Z6719 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3183⟩⟩,⟨⟨⟨Z141,Z3591,Z141,Z141⟩,⟨Z1143,Z5071,Z1143,Z1143⟩,⟨Z1847,Z5658,Z1847,Z1847⟩,⟨(R u113 Z2521 113),Z7143,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3848,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1346,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1346,Z1346⟩,⟨(R Z1999 u40 40),(R Z5824 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2736,(R Z7541 u40 40),Z2736,Z2736⟩⟩,⟨⟨(R u12 Z579 12),(R Z4270 u84 84),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1472 29),(R Z5373 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2220,(R Z6370 u40 40),Z2220,Z2220⟩,⟨Z2889,(R Z7742 u40 40),Z2889,Z2889⟩⟩,⟨⟨Z929,(R Z4522 u103 103),Z929,Z929⟩,⟨(R u80 Z1640 80),(R (R Z5491 u60 60) u124 124),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2337 45),(R Z6798 u40 40),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3395,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z988,Z4584,Z988,Z988⟩,⟨Z1735,Z5538,Z1735,Z1735⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6837,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3672,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1183,(R (R Z5112 u60 60) u124 124),Z1183,Z1183⟩,⟨Z1867,(R Z5709 u103 103),Z1867,Z1867⟩,⟨(R u113 Z2558 113),Z7309,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u12 Z471 12),Z4134,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1382,(R (R Z5265 u60 60) u124 124),Z1382,Z1382⟩,⟨(R u109 Z2121 109),Z5962,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2782,Z7612,Z2782,Z2782⟩⟩,⟨⟨(R Z694 u16 16),(R Z4340 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1503 29),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u12 Z2249 12),(R Z6470 u24 24),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z2990⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),(R Z4643 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1784,(R (R Z5574 u60 60) u124 124),Z1784,Z1784⟩,⟨(R u80 Z2476 80),(R Z6971 u24 24),(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z290,Z3733,Z290,Z290⟩,⟨(R (R Z1248 u72 72) u84 84),Z5155,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z1947 u40 40),(R (R Z5747 u60 60) u124 124),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2613 113),Z7350,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z511 u76 76),Z4183,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1404,Z5305,Z1404,Z1404⟩,⟨Z2171,(R Z6122 u24 24),Z2171,Z2171⟩,⟨Z2820,(R (R Z7661 u24 24) u40 40),Z2820,Z2820⟩⟩,⟨⟨(R u80 Z756 80),Z4400,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1535 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2298 45),(R Z6570 u40 40),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3041⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1124,(R (R Z4700 u60 60) u124 124),Z1124,Z1124⟩,⟨Z1822,(R Z5626 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2509 113),(R Z7107 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3793,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1322,(R (R Z5180 u60 60) u124 124),Z1322,Z1322⟩,⟨Z1969,(R (R Z5799 u60 60) u124 124),Z1969,Z1969⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7505 u24 24),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z559 u76 76),Z4232,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u12 Z1425 12),(R (R (R Z5337 u60 60) u84 84) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2198,Z6242,Z2198,Z2198⟩,⟨Z2873,(R Z7705 u40 40),Z2873,Z2873⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4459 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5473 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2322 109),Z6748,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3615,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1147,(R (R Z5080 u84 84) u103 103),Z1147,Z1147⟩,⟨Z1851,Z5674,Z1851,Z1851⟩,⟨(R u49 Z2525 49),(R Z7148 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z3861,(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1353,(R (R Z5219 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2067,(R (R (R Z5832 u60 60) u103 103) u124 124),Z2067,Z2067⟩,⟨Z2754,Z7546,Z2754,Z2754⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4288 u84 84),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1476 29),(R Z5378 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2225,Z6382,Z2225,Z2225⟩,⟨(R u113 Z2921 113),(R Z7769 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z933 u84 84),Z4531,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u80 Z1649 80),Z5499,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2357 109),Z6807,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3327,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z959,Z4540,Z959,Z959⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5518 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2363 109),(R Z6819 u24 24),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3620,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1169 u24 24),(R Z5086 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1856,(R Z5683 u103 103),Z1856,Z1856⟩,⟨(R u49 Z2531 49),Z7181,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3875,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1358,Z5231,Z1358,Z1358⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5847 u60 60) u124 124),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2770,(R Z7572 u24 24),Z2770,Z2770⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4306 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1486 93),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2234,Z6422,Z2234,Z2234⟩,⟨(R u113 Z2939 113),(R Z7798 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3432,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z998,(R (R Z4610 u60 60) u124 124),Z998,Z998⟩,⟨Z1752,Z5553,Z1752,Z1752⟩,⟨Z2435,(R Z6848 u40 40),Z2435,Z2435⟩⟩,⟨⟨(R u8 Z250 8),Z3682,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1193,(R (R Z5124 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u45 Z1873 45),(R (R Z5722 u60 60) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2578 49),(R Z7332 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z491,Z4155,Z491,Z491⟩,⟨Z1389,(R (R Z5282 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2145,Z5990,Z2145,Z2145⟩,⟨Z2787,(R Z7636 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R u80 Z711 80),Z4356,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1508 29),(R Z5413 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u12 Z2260 12),(R Z6501 u40 40),(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R Z2995 u124 124)⟩⟩,⟨⟨⟨Z87,Z3489,Z87,Z87⟩,⟨Z1091,(R (R Z4663 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1800,Z5593,Z1800,Z1800⟩,⟨(R u49 Z2490 49),(R Z6977 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3758,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5162 u60 60) u124 124),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1954,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1954,Z1954⟩,⟨Z2628,(R Z7370 u40 40),Z2628,Z2628⟩⟩,⟨⟨(R u12 Z518 12),Z4196,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1410,(R Z5316 u84 84),Z1410,Z1410⟩,⟨Z2178,Z6170,Z2178,Z2178⟩,⟨Z2840,(R Z7669 u24 24),Z2840,Z2840⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4412 u60 60) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1555 29),Z5449,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2303 45),(R Z6610 u40 40),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3542,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1133,(R (R Z4712 u60 60) u124 124),Z1133,Z1133⟩,⟨Z1833,(R (R Z5635 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2514 113),(R Z7113 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z343,Z3823,Z343,Z343⟩,⟨Z1336,Z5188,Z1336,Z1336⟩,⟨Z1974,(R (R Z5808 u60 60) u124 124),Z1974,Z1974⟩,⟨(R u113 Z2713 113),Z7516,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z564,(R (R Z4243 u60 60) u124 124),Z564,Z564⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5354 u84 84),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2209,Z6270,Z2209,Z2209⟩,⟨Z2879,Z7716,Z2879,Z2879⟩⟩,⟨⟨Z883,Z4488,Z883,Z883⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5481 u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2330 45),(R Z6767 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 (R u127 Z3292 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3335,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,(R (R Z4544 u60 60) u124 124),Z980,Z980⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5526,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2383 45),(R Z6823 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z194,Z3641,Z194,Z194⟩,⟨(R Z1173 u24 24),Z5096,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1860,(R (R Z5695 u60 60) u124 124),Z1860,Z1860⟩,⟨(R u113 Z2551 113),(R Z7231 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3879,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1368,Z5243,Z1368,Z1368⟩,⟨Z2083,(R (R Z5857 u60 60) u124 124),Z2083,Z2083⟩,⟨Z2775,Z7582,Z2775,Z2775⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4326,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),(R (R Z5395 u84 84) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2238,(R Z6449 u24 24),Z2238,Z2238⟩,Z2956⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3452,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1005,(R Z4624 u103 103),Z1005,Z1005⟩,⟨Z1759,(R Z5561 u103 103),Z1759,Z1759⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6857 u40 40),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u8 Z261 8),Z3710,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1198,Z5133,Z1198,Z1198⟩,⟨(R u109 Z1917 109),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2590 49),(R Z7337 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z503,Z4162,Z503,Z503⟩,⟨Z1393,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1393,Z1393⟩,⟨Z2156,Z6006,Z2156,Z2156⟩,⟨Z2803,(R Z7640 u24 24),Z2803,Z2803⟩⟩,⟨⟨Z724,Z4364,Z724,Z724⟩,⟨(R u93 Z1528 93),(R Z5423 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2273,Z6514,Z2273,Z2273⟩,(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3500,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,Z4678,Z1114,Z1114⟩,⟨(R Z1813 u103 103),(R (R Z5605 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2494 49),(R Z7011 u40 40),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3762,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1286 93),(R Z5167 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1962,(R (R Z5780 u60 60) u124 124),Z1962,Z1962⟩,⟨Z2651,Z7490,Z2651,Z2651⟩⟩,⟨⟨Z550,Z4206,Z550,Z550⟩,⟨Z1414,(R Z5322 u84 84),Z1414,Z1414⟩,⟨Z2184,Z6190,Z2184,Z2184⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z7689 u40 40),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4440 u103 103),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1567 29),Z5455,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2313 109),Z6654,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3572,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1139,(R (R Z4723 u60 60) u124 124),Z1139,Z1139⟩,⟨(R Z1841 u40 40),(R (R Z5647 u60 60) u124 124),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u113 Z2518 113),Z7121,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3827,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1343,(R Z5199 u84 84),Z1343,Z1343⟩,⟨Z1990,(R Z5819 u103 103),Z1990,Z1990⟩,⟨(R u113 Z2726 113),Z7533,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u12 Z573 12),Z4248,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1468 29),(R Z5361 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2214,Z6358,Z2214,Z2214⟩,⟨(R u128 Z2884 128),Z7735,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z908,(R (R Z4504 u60 60) u124 124),Z908,Z908⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z5485 u60 60) u103 103) u124 124),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2334 45),Z6793,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 (R u127 Z3299 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3370,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z984 u84 84),Z4576,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1712,Z5533,Z1712,Z1712⟩,⟨(R u45 Z2395 45),Z6832,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3651,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1179,Z5109,Z1179,Z1179⟩,⟨Z1864,(R (R Z5702 u60 60) u124 124),Z1864,Z1864⟩,⟨(R u113 Z2555 113),(R Z7249 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u12 Z463 12),Z4123,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1377,Z5253,Z1377,Z1377⟩,⟨(R u109 Z2110 109),(R (R Z5866 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2779,(R Z7605 u40 40),Z2779,Z2779⟩⟩,⟨⟨Z671,Z4334,Z671,Z671⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5400 u60 60) u84 84) u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2242,(R Z6458 u24 24),Z2242,Z2242⟩,Z2979⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1763,Z5566,Z1763,Z1763⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6893 u40 40),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨Z281,Z3724,Z281,Z281⟩,⟨Z1231,Z5148,Z1231,Z1231⟩,⟨Z1943,(R (R Z5740 u60 60) u124 124),Z1943,Z1943⟩,⟨(R u113 Z2604 113),(R Z7345 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4178 u60 60) u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1400,Z5299,Z1400,Z1400⟩,⟨Z2161,Z6082,Z2161,Z2161⟩,⟨(R u127 Z2815 127),(R Z7654 u24 24),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4390 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1532 93),Z5429,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6542,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R Z3025 u63 63)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3512,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1119 u24 24),Z4696,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1818,Z5619,Z1818,Z1818⟩,⟨(R u113 Z2506 113),(R Z7087 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z307 8),Z3767,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1304,(R (R Z5175 u60 60) u124 124),Z1304,Z1304⟩,⟨Z1966,(R Z5792 u103 103),Z1966,Z1966⟩,⟨(R Z2675 u124 124),Z7495,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z556,(R Z4222 u103 103),Z556,Z556⟩,⟨(R u12 Z1419 12),(R Z5330 u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2188,Z6210,Z2188,Z2188⟩,⟨Z2870,Z7699,Z2870,Z2870⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4451,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5461 u60 60) u124 124),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2318 109),(R Z6723 u40 40),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3596,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1144,(R Z5073 u84 84),Z1144,Z1144⟩,⟨Z1848,(R (R Z5660 u60 60) u124 124),Z1848,Z1848⟩,⟨Z2522,(R Z7145 u40 40),Z2522,Z2522⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3855,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1347,(R Z5206 u84 84),Z1347,Z1347⟩,⟨(R Z2001 u40 40),(R (R (R Z5825 u60 60) u103 103) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2748,(R Z7542 u40 40),Z2748,Z2748⟩⟩,⟨⟨(R u12 Z580 12),(R Z4274 u84 84),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1473 29),(R (R Z5374 u84 84) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2222,(R Z6371 u40 40),Z2222,Z2222⟩,⟨Z2893,(R Z7743 u40 40),Z2893,Z2893⟩⟩,⟨⟨(R Z930 u84 84),(R Z4523 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5492,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2338 45),Z6799,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3397,Z35,Z35⟩,⟨Z991,Z4596,Z991,Z991⟩,⟨Z1736,(R (R Z5539 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u109 Z2412 109),Z6839,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3675,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1184,Z5113,Z1184,Z1184⟩,⟨Z1868,(R (R Z5714 u60 60) u124 124),Z1868,Z1868⟩,⟨Z2574,(R Z7312 u40 40),Z2574,Z2574⟩⟩,⟨⟨(R u12 Z472 12),Z4138,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1383,Z5271,Z1383,Z1383⟩,⟨(R u109 Z2122 109),Z5974,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2783,Z7621,Z2783,Z2783⟩⟩,⟨⟨(R Z695 u16 16),Z4344,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1504 29),(R Z5408 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u12 Z2251 12),(R Z6474 u24 24),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z2991⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3464,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),(R Z4644 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1788,(R (R Z5578 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6973 u24 24),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z291,Z3735,Z291,Z291⟩,⟨(R Z1249 u84 84),(R Z5157 u103 103),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z1948 u40 40),(R (R Z5750 u60 60) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2614 113),Z7351,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z512,Z4184,Z512,Z512⟩,⟨Z1406,(R (R Z5307 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2173,(R Z6137 u40 40),Z2173,Z2173⟩,⟨(R u127 Z2822 127),(R (R Z7662 u24 24) u40 40),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u80 Z757 80),Z4402,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1536 93),Z5441,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2299 45),Z6574,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u127 Z3042 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3531,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1125,Z4702,Z1125,Z1125⟩,⟨Z1826,(R Z5628 u103 103),Z1826,Z1826⟩,⟨(R u113 Z2510 113),(R Z7109 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z316,Z3794,Z316,Z316⟩,⟨Z1328,Z5183,Z1328,Z1328⟩,⟨Z1970,Z5800,Z1970,Z1970⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z7506 u24 24),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z560 u76 76),Z4234,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u12 Z1427 12),(R Z5345 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2199,(R Z6246 u24 24),Z2199,Z2199⟩,⟨(R u128 Z2874 128),(R Z7706 u40 40),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4460 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z5475,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2324 109),(R Z6752 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 (R u127 Z3243 127) 128)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3616,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1148,(R Z5081 u84 84),Z1148,Z1148⟩,⟨Z1852,Z5675,Z1852,Z1852⟩,⟨(R u49 Z2526 49),(R Z7150 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z3866,(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1354,Z5220,Z1354,Z1354⟩,⟨Z2068,(R Z5833 u103 103),Z2068,Z2068⟩,⟨Z2763,(R Z7567 u24 24),Z2763,Z2763⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4294 u84 84),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1477 29),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2229,Z6386,Z2229,Z2229⟩,⟨(R u113 Z2927 113),(R Z7770 u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z934,Z4534,Z934,Z934⟩,⟨(R u128 Z1650 128),(R (R Z5500 u60 60) u124 124),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u109 Z2359 109),(R Z6810 u40 40),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33141 ok33141)
