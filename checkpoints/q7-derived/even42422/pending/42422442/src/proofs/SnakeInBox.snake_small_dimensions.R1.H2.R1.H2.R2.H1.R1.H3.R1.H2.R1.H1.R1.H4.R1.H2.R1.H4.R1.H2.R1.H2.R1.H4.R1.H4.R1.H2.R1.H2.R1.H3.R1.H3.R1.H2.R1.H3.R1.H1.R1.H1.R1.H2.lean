import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s18631 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9933119508) (lf 57349) (lf 57349)) (node (lf 1089971177462849682) (lf 108864805060676) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 6510321741) (lf 3391773)) (node (node (lf 5167489035) (lf 11812429872) (lf 5167489035) (lf 5167489035)) (lf 1564827) (lf 16040927463) (lf 3342697)) (node (node (lf 1269899) (lf 1108013062084804712) (lf 1269899) (lf 1269899)) (lf 126458200129735) (lf 131957436268718) (lf 1835104)) (node (node (lf 1044936280432230536) (lf 7674674278363839266836) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 132506252353737) (lf 1117028513516011702) (lf 10402988040))) (node (node (node (lf 4630618117) (lf 891797948437413910) (lf 4630618117) (lf 4630618117)) (node (lf 31339772698647) (lf 135256305746036) (lf 31339772698647) (lf 31339772698647)) (lf 778327) (lf 3211559)) (node (node (lf 95667109314694) (lf 16845832248) (lf 95667109314694) (lf 95667109314694)) (lf 12953559221) (lf 13282196226605860044872) (lf 95668115193886)) (node (node (lf 15033958558) (lf 7305658325498614562824) (lf 15033958558) (lf 15033958558)) (lf 114912455614661) (lf 16175145169) (lf 9298023798844391161900)) (node (node (lf 97318390243469) (lf 130851816718356) (lf 97318390243469) (lf 97318390243469)) (lf 12544308438262509764628) (lf 136905775456441) (lf 882790748511567884))) (node (node (node (lf 1006706695) (lf 1130512369127571492) (lf 1006706695) (lf 1006706695)) (lf 1515577) (lf 1990885) (lf 3359031)) (node (node (lf 117110136283269) (lf 1130538759554515012) (lf 117110136283269) (lf 117110136283269)) (lf 1581121) (lf 1958123) (lf 105564793733166)) (node (node (lf 1324114369164197927) (lf 82472767504396) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 13758980235) (lf 136905641320661) (lf 7822284277342989189172)) (node (node (lf 7010555477762724118670) (lf 127553416003606) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 12618104419007622332438) (lf 8389599329) (lf 698140415144149006))) (node (node (node (lf 13355835527) (lf 1044926383417786406) (lf 13355835527) (lf 13355835527)) (lf 136902151184565) (lf 2007269) (lf 3391829)) (node (node (lf 118209782210711) (lf 1071971070926241872) (lf 118209782210711) (lf 118209782210711)) (lf 112713432342661) (lf 16980418765) (lf 1490998)) (node (node (lf 15637880999) (lf 90169483231246) (lf 15637880999) (lf 15637880999)) (lf 7449747471) (lf 9150688575524852891828) (lf 136355548954736)) (node (node (lf 12953460911) (lf 114360350015526) (lf 12953460911) (lf 12953460911)) (lf 12765696389844770111562) (lf 3514795) (lf 1071941932995690510)))) (node (node (node (node (lf 1204357) (lf 1130534358286712852) (lf 1204357) (lf 1204357)) (node (lf 64324987297813) (lf 134153572876356) (lf 64324987297813) (lf 64324987297813)) (lf 761941) (lf 3522845)) (node (node (lf 94567463469188) (lf 1071953478740197424) (lf 94567463469188) (lf 94567463469188)) (lf 2056371) (lf 16577847527) (lf 3252619)) (node (node (lf 1302559) (lf 1130538762373087342) (lf 1302559) (lf 1302559)) (lf 126458200121478) (lf 7584211049) (lf 138555109113976)) (node (node (lf 11611234443) (lf 7674728321559367811092) (lf 11611234443) (lf 11611234443)) (lf 5839167571) (lf 2039929) (lf 1071941932593037320))) (node (node (node (lf 9463472261) (lf 16845553686) (lf 9463472261) (lf 9463472261)) (lf 93696104730989123407855638) (lf 15101321375) (lf 3326247)) (node (node (lf 10134659219) (lf 1130538758749208632) (lf 10134659219) (lf 10134659219)) (lf 16980091061) (lf 16175145191) (lf 1294366)) (node (node (lf 1315079681447600132) (lf 7674728314962298044424) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 114912455614601) (lf 16577896691) (lf 7896026214343152943150)) (node (node (lf 11611185293) (lf 9076897043945958047764) (lf 11611185293) (lf 11611185293)) (lf 134705007206597) (lf 136905708437688) (lf 936833944040112140))) (node (node (node (lf 1543626759) (lf 1098968479434702884) (lf 1543626759) (lf 1543626759)) (lf 4362543159) (lf 133056612319460) (lf 3350935)) (node (node (lf 954862087049461892) (lf 16845946950) (lf 954862087049461892) (lf 954862087049461892)) (lf 12953575601) (lf 16980517099) (lf 131953073193006)) (node (node (lf 11745419399) (lf 9002839847275296391180) (lf 11745419399) (lf 11745419399)) (lf 12249052440094493458444) (lf 134706483601589) (lf 9150449851752004452406)) (node (node (lf 8781505959783715618958) (lf 8781695096670051434518) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 135804653068487) (lf 8389402689) (lf 792718756098211854))) (node (node (node (lf 7305658333200028598407) (lf 1098969578946330662) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 516157) (lf 16443547813) (lf 3424599)) (node (node (lf 963870385950048390) (lf 1107999867945271376) (lf 963870385950048390) (lf 963870385950048390)) (lf 954875284611965060) (lf 1135039063198040268) (lf 138551351017536)) (node (node (lf 15637815461) (lf 107761669537806) (lf 15637815461) (lf 15637815461)) (lf 1712209) (lf 66528440148023) (lf 130852286586990)) (node (node (lf 16174686381) (lf 101166881374256) (lf 16174686381) (lf 16174686381)) (lf 2056413) (lf 3227913) (lf 1130538755930636302)))) (node (node (node (node (lf 80273610948740) (lf 738675561106538518) (lf 80273610948740) (lf 80273610948740)) (node (lf 134702591025301) (lf 130855172161606) (lf 134702591025301) (lf 134702591025301)) (lf 15101305045) (lf 3473695)) (node (node (lf 918828891447050372) (lf 1107982275759226928) (lf 918828891447050372) (lf 918828891447050372)) (lf 9224227824150015983770) (lf 16577781927) (lf 3187075)) (node (node (lf 1288081174635470862) (lf 78074452492296) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 40136939708425) (lf 7584210993) (lf 100066161770526)) (node (node (lf 1417261) (lf 108861583835156) (lf 1417261) (lf 1417261)) (lf 16309215443) (lf 8121147497) (lf 1130481581190922252))) (node (node (node (lf 10000375941) (lf 1130534358420930582) (lf 10000375941) (lf 10000375941)) (lf 135801968418967) (lf 15101321425) (lf 3506479)) (node (node (lf 172051) (lf 13154607172) (lf 172051) (lf 172051)) (lf 4228309023) (lf 132506789388489) (lf 105564659515436)) (node (node (lf 11611185285) (lf 127552476479496) (lf 11611185285) (lf 11611185285)) (lf 128107132035209) (lf 16577880243) (lf 109962840309806)) (node (node (lf 61026184060967) (lf 96767089967126) (lf 61026184060967) (lf 61026184060967)) (lf 990909030104334484) (lf 1007731) (lf 1044920335097200652))) (node (node (node (lf 4764917767) (lf 882796796832153638) (lf 4764917767) (lf 4764917767)) (lf 8120705081) (lf 7047258149) (lf 3195205)) (node (node (lf 3691241495) (lf 1130534361642156102) (lf 3691241495) (lf 3691241495)) (lf 1613893) (lf 16980467885) (lf 116560312827956)) (node (node (lf 1035927981531652230) (lf 114358605185036) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 114912724033677) (lf 136905641205973) (lf 136351656640566)) (node (node (lf 62126769446959) (lf 107763145932836) (lf 62126769446959) (lf 62126769446959)) (lf 1108007568553951382) (lf 3162371) (lf 1130511268139532302))) (node (node (node (lf 13490004101) (lf 828759098861748272) (lf 13490004101) (lf 13490004101)) (lf 11585104751533025017898) (lf 7986815079) (lf 3318163)) (node (node (lf 3825393685) (lf 15973179502) (lf 3825393685) (lf 3825393685)) (lf 1630279) (lf 1135035764260307116) (lf 1638472)) (node (node (lf 12416589961) (lf 127552879132686) (lf 12416589961) (lf 12416589961)) (lf 6510223433) (lf 136905775538359) (lf 738675560167014408)) (node (node (lf 1466419) (lf 127555160834096) (lf 1466419) (lf 1466419)) (lf 2056415) (lf 3244301) (lf 1130494775867523092)))) (node (node (node (node (lf 2483101701) (lf 1130500273559961622) (lf 2483101701) (lf 2483101701)) (node (lf 9002857885867424759956) (lf 134154378182736) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 16980353237) (lf 3227941)) (node (node (lf 96217938911371) (lf 891813891691561016) (lf 96217938911371) (lf 96217938911371)) (lf 499765) (lf 66528037642313) (lf 3506557)) (node (node (lf 8191210140077751713934) (lf 6124994647185017716744) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 57729796874309) (lf 62129454063665) (lf 138549069316126)) (node (node (lf 11068316686594672459788) (lf 8781587009179482718228) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 1744981) (lf 66528306077753) (lf 738675560435449868))) (node (node (node (lf 13221666949) (lf 792723704772952100) (lf 13221666949) (lf 13221666949)) (lf 9076653869361651925158) (lf 942181) (lf 3309873)) (node (node (lf 696341) (lf 1130534361507938372) (lf 696341) (lf 696341)) (lf 12953575583) (lf 16712081641) (lf 131952938975276)) (node (node (lf 1026919682631049348) (lf 78074720927756) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1044949476249747592) (lf 68727597867061) (lf 7527091336166825705524)) (node (node (lf 61026049777679) (lf 7674728322658879438870) (lf 61026049777679) (lf 61026049777679)) (lf 1761367) (lf 2056427) (lf 1130537656284774412))) (node (node (node (lf 11208302727) (lf 936839992360697894) (lf 11208302727) (lf 11208302727)) (lf 12953526455) (lf 1908965) (lf 3293511)) (node (node (lf 47832447049751) (lf 1130538759688732742) (lf 47832447049751) (lf 47832447049751)) (lf 11953940565910847266820) (lf 16175112365) (lf 105565330604086)) (node (node (lf 15637733541) (lf 9076842996352382992396) (lf 15637733541) (lf 15637733541)) (lf 8117504253868195217548) (lf 134705544077493) (lf 7822338331533634011208)) (node (node (lf 1369155863667154988) (lf 96768163708966) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 778333) (lf 3293443) (lf 10403037198))) (node (node (node (lf 13624270987) (lf 891809493645049904) (lf 13624270987) (lf 13624270987)) (lf 1548443) (lf 7449927719) (lf 3178857)) (node (node (lf 153935386165268) (lf 16846340214) (lf 153935386165268) (lf 153935386165268)) (lf 12027736550504451858438) (lf 132507192058031) (lf 136353669906516)) (node (node (lf 828759099600830600) (lf 90169885884436) (lf 828759099600830600) (lf 828759099600830600)) (lf 62128917192781) (lf 135805995245751) (lf 1130511267736879112)) (node (node (lf 16308936883) (lf 108863999754296) (lf 16308936883) (lf 16308936883)) (lf 1728667) (lf 3408153) (lf 891797948303196180))))) (node (node (node (node (node (lf 1161938600137375748) (lf 16845537300) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1482805) (lf 114362363281476) (lf 1482805) (lf 1482805)) (lf 794717) (lf 3440925)) (node (node (lf 5167751181) (lf 16845766704) (lf 5167751181) (lf 5167751181)) (lf 2056383) (lf 16577798375) (lf 3285391)) (node (node (lf 156134677839884) (lf 1130538761970434152) (lf 156134677839884) (lf 156134677839884)) (lf 117661167575174) (lf 131957436235950) (lf 136355548954736)) (node (node (lf 1044936280432214152) (lf 101165002326036) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 131955422757064) (lf 9150697582724241866934) (lf 16845438984))) (node (node (node (lf 2483200005) (lf 1130512368188047382) (lf 2483200005) (lf 2483200005)) (lf 65424767508519) (lf 6376054815) (lf 3227943)) (node (node (lf 95668115988618) (lf 1130531062167699512) (lf 95668115988618) (lf 95668115988618)) (lf 12953559213) (lf 13282196226605860028488) (lf 100066161770526)) (node (node (lf 15033958558) (lf 91268592222216) (lf 15033958558) (lf 15033958558)) (lf 128106595147973) (lf 16174948529) (lf 105564659515436)) (node (node (lf 11879686309) (lf 8781695095570539806740) (lf 11879686309) (lf 11879686309)) (lf 134704470319301) (lf 136905641238713) (lf 1130511268005314572))) (node (node (node (lf 1543577607) (lf 11007123492) (lf 1543577607) (lf 1543577607)) (lf 35737953558581) (lf 1925351) (lf 3424567)) (node (node (lf 98966046916740) (lf 936857584546742342) (lf 98966046916740) (lf 98966046916740)) (lf 4362543153) (lf 1925323) (lf 109962840309806)) (node (node (lf 1324114368627269638) (lf 90169349013516) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 128656552321162) (lf 136905641320629) (lf 9150449850652492824628)) (node (node (lf 8781505959783715651750) (lf 130851950936086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12618104422856248573974) (lf 8389599297) (lf 738675560569667598))) (node (node (node (lf 11208417415) (lf 1130531060959739942) (lf 11208417415) (lf 11208417415)) (lf 16711622837) (lf 1876165) (lf 3424597)) (node (node (lf 819742003734659206) (lf 1130534362313244752) (lf 819742003734659206) (lf 819742003734659206)) (lf 125908377247941) (lf 16980418733) (lf 109964048269376)) (node (node (lf 15637733513) (lf 91268994875406) (lf 15637733513) (lf 15637733513)) (lf 5033746447) (lf 9298262528114529304756) (lf 138554572243056)) (node (node (lf 16174686383) (lf 127554489745446) (lf 16174686383) (lf 16174686383)) (lf 1827037) (lf 3383707) (lf 1130534357884059662)))) (node (node (node (node (lf 1138823) (lf 1098963531162615828) (lf 1138823) (lf 1138823)) (node (lf 93091568025198314593337364) (lf 135253084520516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 8389369933) (lf 3359007)) (node (node (lf 112159649513604) (lf 1130534360165761072) (lf 112159649513604) (lf 112159649513604)) (lf 1400987) (lf 16040911047) (lf 3277175)) (node (node (lf 34636696838159) (lf 1130538762775740532) (lf 34636696838159) (lf 34636696838159)) (lf 1646665) (lf 62129856913489) (lf 2031736)) (node (node (lf 15772000427) (lf 107762072190996) (lf 15772000427) (lf 15772000427)) (lf 14430150867) (lf 8121147509) (lf 1130534357481406472))) (node (node (node (lf 10000343173) (lf 1044920335768289302) (lf 10000343173) (lf 10000343173)) (lf 93696104730988573316399126) (lf 14967038111) (lf 3375405)) (node (node (lf 14161191059) (lf 891820488761327684) (lf 14161191059) (lf 14161191059)) (lf 16980091053) (lf 136904835915977) (lf 95669054717996)) (node (node (lf 1315106069726666756) (lf 107761266884616) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 128106595147913) (lf 16443662547) (lf 100067235512366)) (node (node (lf 6936768500368374268044) (lf 90170020102166) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 121510330671253) (lf 136905708339384) (lf 1130517865075179532))) (node (node (node (lf 2617368583) (lf 1107975678689460260) (lf 2617368583) (lf 2617368583)) (lf 8120639543) (lf 1876069) (lf 3408193)) (node (node (lf 116560313360516) (lf 1044943975603830854) (lf 116560313360516) (lf 116560313360516)) (lf 12953559225) (lf 16175161549) (lf 1425454)) (node (node (lf 15503581351) (lf 9076626823570268815372) (lf 15503581351) (lf 15503581351)) (lf 114912724082885) (lf 139104933028069) (lf 109963377180726)) (node (node (lf 1450033) (lf 91270471270436) (lf 1450033) (lf 1450033)) (lf 135804116066455) (lf 8121098337) (lf 828747553117241358))) (node (node (node (lf 1122313) (lf 1130537658029604902) (lf 1122313) (lf 1122313)) (lf 499755) (lf 15369543845) (lf 3359067)) (node (node (lf 963870386419851398) (lf 1130538760359821392) (lf 963870386419851398) (lf 963870386419851398)) (lf 1026932878649892996) (lf 1135039063198040236) (lf 1572928)) (node (node (lf 12416491657) (lf 108861181181966) (lf 12416491657) (lf 12416491657)) (lf 5436448841) (lf 13798705064518622167094) (lf 698134917183275016)) (node (node (lf 132504104607917) (lf 107763951239216) (lf 132504104607917) (lf 132504104607917)) (lf 1810587) (lf 3293449) (lf 1130485979774369812)))) (node (node (node (node (lf 1089541) (lf 747682760361295894) (lf 1089541) (lf 1089541)) (node (lf 134702322458773) (lf 134153707094086) (lf 134702322458773) (lf 134702322458773)) (lf 15101305037) (lf 3490079)) (node (node (lf 112161729912964) (lf 1130538758212337712) (lf 112161729912964) (lf 112161729912964)) (lf 1548349) (lf 15503777959) (lf 3219847)) (node (node (lf 10551960982613777367054) (lf 81372987424776) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 57729796874311) (lf 62129856716849) (lf 105563719991326)) (node (node (lf 26941055082509) (lf 8560181044298291658772) (lf 26941055082509) (lf 26941055082509)) (lf 14430134419) (lf 8121147449) (lf 698139315498287116))) (node (node (node (lf 11074117765) (lf 1107970730551590934) (lf 11074117765) (lf 11074117765)) (lf 135802505322647) (lf 15101305041) (lf 3178801)) (node (node (lf 5704425491) (lf 16845930564) (lf 5704425491) (lf 5704425491)) (lf 4228243487) (lf 136904835899593) (lf 109962706092076)) (node (node (lf 12148056197) (lf 130851011411976) (lf 12148056197) (lf 12148056197)) (lf 1044949476249747652) (lf 9224480056519836713138) (lf 8855355985369596788782)) (node (node (lf 61026184060943) (lf 8560081966206000955414) (lf 61026184060943) (lf 61026184060943)) (lf 1098999269653364884) (lf 1007723) (lf 1071941932861472780))) (node (node (node (lf 4765048839) (lf 1130511269750145062) (lf 4765048839) (lf 4765048839)) (lf 106115288719541) (lf 7852564549) (lf 3293509)) (node (node (lf 5838725143) (lf 1098987171132375110) (lf 5838725143) (lf 5838725143)) (lf 46734412161093) (lf 15772262573) (lf 136351522422836)) (node (node (lf 11879637157) (lf 127552744914956) (lf 11879637157) (lf 11879637157)) (lf 14027432077) (lf 136905641205941) (lf 131954281152576)) (node (node (lf 62126769446957) (lf 108862657576996) (lf 62126769446957) (lf 62126769446957)) (lf 1108003719927611542) (lf 3187075) (lf 891797947900542990))) (node (node (node (lf 109960357789828) (lf 1130504673351368752) (lf 109960357789828) (lf 109960357789828)) (lf 1564861) (lf 7047274567) (lf 3408225)) (node (node (lf 3825393673) (lf 16846274670) (lf 3825393673) (lf 3825393673)) (lf 5839069255) (lf 1135039062795190444) (lf 131955086458956)) (node (node (lf 15637881009) (lf 130851414065166) (lf 15637881009) (lf 15637881009)) (lf 7583965257) (lf 136905775440087) (lf 747682759421771784)) (node (node (lf 3691421747) (lf 130853695766576) (lf 3691421747) (lf 3691421747)) (lf 1826971) (lf 3162383) (lf 792718756500865044)))) (node (node (node (node (lf 4630585349) (lf 1130504671606538262) (lf 4630585349) (lf 4630585349)) (node (lf 9002839869819446395028) (lf 135253889826896) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16980353229) (lf 3309861)) (node (node (lf 96217938911367) (lf 1130512370469748792) (lf 96217938911367) (lf 96217938911367)) (lf 8389107765) (lf 13282196226605860044900) (lf 3539325)) (node (node (lf 15101075615) (lf 7305586267904576503816) (lf 15101075615) (lf 15101075615)) (lf 44535120437257) (lf 7583965233) (lf 7379481350381815316524)) (node (node (lf 97318390292645) (lf 9002947938064399990804) (lf 97318390292645) (lf 97318390292645)) (lf 64327135043605) (lf 8121032761) (lf 747682759690207244))) (node (node (node (lf 13221798021) (lf 828752501791981604) (lf 13221798021) (lf 13221798021)) (lf 9076626847213796245654) (lf 1594336947366314084) (lf 3391797)) (node (node (lf 5704687637) (lf 1098986071620747332) (lf 5704687637) (lf 5704687637)) (lf 12819292335) (lf 16175145161) (lf 136350985551916)) (node (node (lf 1368103) (lf 6789068428839538032652) (lf 1368103) (lf 1368103)) (lf 1044949476249731208) (lf 66528305913909) (lf 7822239241346715402292)) (node (node (lf 91277957943850287122169870) (lf 107762206408726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 65426780905495) (lf 14020088513050675216444) (lf 1107970729880502284))) (node (node (node (lf 13355786375) (lf 1130517866820010022) (lf 13355786375) (lf 13355786375)) (lf 136902151184567) (lf 16443580645) (lf 3391821)) (node (node (lf 100615985488019) (lf 13959913552) (lf 100615985488019) (lf 100615985488019)) (lf 11953940565911115702276) (lf 16980517069) (lf 112162400469046)) (node (node (lf 11879637129) (lf 7674512145478718750734) (lf 11879637129) (lf 11879637129)) (lf 5436432399) (lf 9298276040563618513108) (lf 116561655005256)) (node (node (lf 11879702701) (lf 107763280150566) (lf 11879702701) (lf 11879702701)) (lf 761939) (lf 3350935) (lf 16845488142))) (node (node (node (lf 13624500363) (lf 1130512369932877872) (lf 13624500363) (lf 13624500363)) (lf 2056381) (lf 7986798663) (lf 3211625)) (node (node (lf 153935386148872) (lf 1071984265065775208) (lf 153935386148872) (lf 153935386148872)) (lf 127008023060679) (lf 131957436268774) (lf 138552693194836)) (node (node (lf 1044936280432230564) (lf 7674593213570546450452) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 123709085556937) (lf 135805189939383) (lf 891797947497889800)) (node (node (lf 12282388627) (lf 114361557975096) (lf 12282388627) (lf 12282388627)) (lf 2056395) (lf 3424537) (lf 1130512368053829652))))) (node (node (node (node (node (lf 1106053) (lf 1044920335634071572) (lf 1106053) (lf 1106053)) (node (lf 31339638464533) (lf 127556503011396) (lf 31339638464533) (lf 31339638464533)) (lf 6241820749) (lf 3473693)) (node (node (lf 9887797121270128132100) (lf 1044931880975925296) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 1466539) (lf 15638257863) (lf 3482023)) (node (node (lf 156136825651220) (lf 1130537662861443182) (lf 156136825651220) (lf 156136825651220)) (lf 126457260597382) (lf 131407344877742) (lf 138554572243056)) (node (node (lf 3154485291) (lf 9002839851673342902292) (lf 3154485291) (lf 3154485291)) (lf 131956429430988) (lf 1117028512710705334) (lf 1044920334828765192))) (node (node (node (lf 4630683653) (lf 936833944711200790) (lf 4630683653) (lf 4630683653)) (lf 65424767508503) (lf 778271) (lf 3260711)) (node (node (lf 95668115988614) (lf 1071957876786708536) (lf 95668115988614) (lf 95668115988614)) (lf 16980123837) (lf 136905372803303) (lf 109961766567966)) (node (node (lf 1835200) (lf 96766150443016) (lf 1835200) (lf 1835200)) (lf 110514274869385) (lf 1085498367650955440) (lf 116559775957036)) (node (node (lf 11879686285) (lf 9003056024455457079316) (lf 11879686285) (lf 11879686285)) (lf 117112149942421) (lf 136905708437736) (lf 891797947766325260))) (node (node (node (lf 2617319431) (lf 1044925283906158628) (lf 2617319431) (lf 2617319431)) (lf 3825655861) (lf 1990887) (lf 3359035)) (node (node (lf 116558232961156) (lf 1130517868967493702) (lf 116558232961156) (lf 116558232961156)) (lf 11806208975238779568176) (lf 1925291) (lf 112161863598126)) (node (node (lf 1324114369164140550) (lf 91268860657676) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 1679437) (lf 139104664576213) (lf 131953475846196)) (node (node (lf 8781442908838841073806) (lf 134150485868566) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 135804116164807) (lf 8389533793) (lf 747682759824424974))) (node (node (node (lf 13355901063) (lf 1071947981182058534) (lf 13355901063) (lf 13355901063)) (lf 16711688377) (lf 1876133) (lf 3539285)) (node (node (lf 963857191810515078) (lf 1098992668690514000) (lf 963857191810515078) (lf 963857191810515078)) (lf 117111747289221) (lf 15369609389) (lf 116561118134336)) (node (node (lf 12416589989) (lf 96766553096206) (lf 12416589989) (lf 12416589989)) (lf 7449665551) (lf 9298276040562678857908) (lf 138555109113976)) (node (node (lf 132504104607919) (lf 130853024677926) (lf 132504104607919) (lf 132504104607919)) (lf 1810643) (lf 3178761) (lf 1098963530759962638)))) (node (node (node (node (lf 1204359) (lf 1107970730417373204) (lf 1204359) (lf 1204359)) (node (lf 101716973625493) (lf 114362497499206) (lf 101716973625493) (lf 101716973625493)) (lf 761933) (lf 3408159)) (node (node (lf 918828891447050372) (lf 1098975076504469552) (lf 918828891447050372) (lf 918828891447050372)) (lf 2056363) (lf 16040911015) (lf 3342711)) (node (node (lf 1288081172555022350) (lf 76974940848136) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 44535120453701) (lf 62129856913457) (lf 2064508)) (node (node (lf 11745452171) (lf 8560172037099036901396) (lf 11745452171) (lf 11745452171)) (lf 16309199059) (lf 66528440393833) (lf 1130538755527983112))) (node (node (node (lf 11074084997) (lf 1130531059885998102) (lf 11074084997) (lf 11074084997)) (lf 101717107859607) (lf 1843297) (lf 3457325)) (node (node (lf 14161207443) (lf 1130512371275055172) (lf 14161207443) (lf 14161207443)) (lf 4362592311) (lf 16712016103) (lf 98967589650476)) (node (node (lf 1315106070263537668) (lf 108860778528776) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 128107132035269) (lf 16443662515) (lf 7527172397661583638574)) (node (node (lf 1433647) (lf 7305658333195195957270) (lf 1433647) (lf 1433647)) (lf 134704470204565) (lf 136905574121656) (lf 10403020812))) (node (node (node (lf 4764852231) (lf 792724804284579878) (lf 4764852231) (lf 4764852231)) (lf 4362543157) (lf 7852597349) (lf 3547567)) (node (node (lf 1237015) (lf 1130531063107223622) (lf 1237015) (lf 1237015)) (lf 12953526449) (lf 16175161517) (lf 100067638165556)) (node (node (lf 15503646887) (lf 107761535320076) (lf 15503646887) (lf 15503646887)) (lf 14027432139) (lf 139104933028053) (lf 117659958689846)) (node (node (lf 35737416622125) (lf 96768029491236) (lf 35737416622125) (lf 35737416622125)) (lf 1108007568553951430) (lf 8121098305) (lf 1130504671069667342))) (node (node (node (lf 1188989884648439812) (lf 1107976778201088038) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 516147) (lf 1892455) (lf 3440987)) (node (node (lf 7896026205551422750854) (lf 15570526312) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1026937276696404100) (lf 1080992568731861164) (lf 117661166649416)) (node (node (lf 15637880997) (lf 114358739402766) (lf 15637880997) (lf 15637880997)) (lf 6510223437) (lf 113038991888536552793096246) (lf 698136016694919176)) (node (node (lf 16174817457) (lf 108863462883376) (lf 16174817457) (lf 16174817457)) (lf 1827027) (lf 3326217) (lf 738675560972320788)))) (node (node (node (node (lf 872488965) (lf 1130494776001740822) (lf 872488965) (lf 872488965)) (node (lf 6936804533563976614036) (lf 135253218738246) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 16980386013) (lf 3178789)) (node (node (lf 3154370575) (lf 882806692436803640) (lf 3154370575) (lf 3154370575)) (lf 532541) (lf 9076870068535266164902) (lf 3391869)) (node (node (lf 10671546511) (lf 8559955857719852957704) (lf 10671546511) (lf 10671546511)) (lf 44535120453641) (lf 7584161873) (lf 131951999451166)) (node (node (lf 11068262641749675245580) (lf 114359142055956) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 16309182611) (lf 66528440295481) (lf 698140415009931276))) (node (node (node (lf 13221601413) (lf 1130538756467507222) (lf 13221601413) (lf 13221601413)) (lf 135801968320663) (lf 123709958095056) (lf 3211569)) (node (node (lf 172037) (lf 1044942876092203076) (lf 172037) (lf 172037)) (lf 12953575607) (lf 16712016101) (lf 112161729380396)) (node (node (lf 15369412773) (lf 134149546344456) (lf 15369412773) (lf 15369412773)) (lf 936859236700815496) (lf 2007157) (lf 117659421818926)) (node (node (lf 25841409253391) (lf 8781442895090918227990) (lf 25841409253391) (lf 25841409253391)) (lf 1098995421161226388) (lf 2072827) (lf 1130534357749841932))) (node (node (node (lf 9597689991) (lf 891803996086911014) (lf 9597689991) (lf 9597689991)) (lf 12416639157) (lf 7852564517) (lf 3342661)) (node (node (lf 5838921751) (lf 1130537660177088582) (lf 5838921751) (lf 5838921751)) (lf 11953868503918762827780) (lf 16980517093) (lf 138550545711156)) (node (node (lf 12416508069) (lf 130851279847436) (lf 12416508069) (lf 12416508069)) (lf 14832738501) (lf 136905641074869) (lf 136352327729216)) (node (node (lf 1369155862660497452) (lf 114360215797796) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 1108007568553853078) (lf 3195139) (lf 1130512367651176462))) (node (node (node (lf 1006739467) (lf 882802294390292528) (lf 1006739467) (lf 1006739467)) (lf 1548467) (lf 7047274535) (lf 3514795)) (node (node (lf 3825377289) (lf 16846323828) (lf 3825377289) (lf 3825377289)) (lf 56630687899719) (lf 7584210991) (lf 136353133035596)) (node (node (lf 15637815433) (lf 135249460641806) (lf 15637815433) (lf 15637815433)) (lf 7584096337) (lf 136905775440055) (lf 1130494775062216712)) (node (node (lf 12282405043) (lf 135251742343216) (lf 12282405043) (lf 12282405043)) (lf 1728715) (lf 3244303) (lf 882790749048438804)))) (node (node (node (node (lf 1409392645) (lf 882790749182656534) (lf 1409392645) (lf 1409392645)) (node (lf 9002857885867424645268) (lf 134155988795496) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1826911) (lf 3326245)) (node (node (lf 783713206178758790) (lf 936849887965347896) (lf 783713206178758790) (lf 783713206178758790)) (lf 499757) (lf 13282160193960349040712) (lf 3383707)) (node (node (lf 1573022) (lf 82472499068936) (lf 1573022) (lf 1573022)) (lf 57729259970569) (lf 16175194345) (lf 7822230229749414133804)) (node (node (lf 11611234469) (lf 9076734914359372414996) (lf 11611234469) (lf 11611234469)) (lf 12544308438262509879316) (lf 136905775554793) (lf 792718755963994124))) (node (node (node (lf 7231862348606289805445) (lf 882795697320525860) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 9076653869361651826838) (lf 1892581) (lf 3424565)) (node (node (lf 5704687637) (lf 1130537660042870852) (lf 5704687637) (lf 5704687637)) (lf 12819292319) (lf 16712016073) (lf 1409068)) (node (node (lf 30239724199943) (lf 7231790286609372577804) (lf 30239724199943) (lf 30239724199943)) (lf 630859) (lf 68727329169461) (lf 9150404814656219037748)) (node (node (lf 96218744414351) (lf 108861718052886) (lf 96218744414351) (lf 96218744414351)) (lf 12617996332616565440534) (lf 1139548161054572732) (lf 1130538755796418572))) (node (node (node (lf 10134610055) (lf 11141341222) (lf 10134610055) (lf 10134610055)) (lf 16711622839) (lf 15638241477) (lf 3457357)) (node (node (lf 118208171532435) (lf 16846028880) (lf 118208171532435) (lf 118208171532435)) (lf 117111747322053) (lf 16980517037) (lf 116560447045686)) (node (node (lf 15637815463) (lf 81373390077966) (lf 15637815463) (lf 15637815463)) (lf 7449747527) (lf 9298276040563618513076) (lf 136353669906516)) (node (node (lf 106114751783085) (lf 108862791794726) (lf 106114751783085) (lf 106114751783085)) (lf 778323) (lf 3449251) (lf 1044920335231418382))) (node (node (node (lf 1155085) (lf 936845489918836784) (lf 1155085) (lf 1155085)) (lf 1564851) (lf 7986798631) (lf 3228009)) (node (node (lf 1302683) (lf 1130534363923857512) (lf 1302683) (lf 1302683)) (lf 118210990497927) (lf 1080995317913796782) (lf 1736788)) (node (node (lf 1044931881714614408) (lf 7674638249566820237332) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 132505178579145) (lf 1117028513516142806) (lf 1130512367248523272)) (node (node (lf 16308953267) (lf 127555697705016) (lf 16308953267) (lf 16308953267)) (lf 1663131) (lf 3490073) (lf 936833944576983060))))) (node (node (node (node (node (lf 1138821) (lf 1071941933398343700) (lf 1138821) (lf 1138821)) (node (lf 64325255864357) (lf 130855037943876) (lf 64325255864357) (lf 64325255864357)) (lf 8389369941) (lf 3490077)) (node (node (lf 112711552835717) (lf 1130531061630828592) (lf 112711552835717) (lf 112711552835717)) (lf 1466523) (lf 15638257831) (lf 3162487)) (node (node (lf 156136825651212) (lf 1108016360619688046) (lf 156136825651212) (lf 156136825651212)) (lf 1035945575462789254) (lf 1974385) (lf 1966192)) (node (node (lf 11745468587) (lf 7305793440084505690132) (lf 11745468587) (lf 11745468587)) (lf 1728595) (lf 1112522164304265398) (lf 1130531058946473992))) (node (node (node (lf 4630814725) (lf 10403102742) (lf 4630814725) (lf 4630814725)) (lf 65424633159703) (lf 15101321431) (lf 3309863)) (node (node (lf 783713206178758790) (lf 1130534360702631992) (lf 783713206178758790) (lf 783713206178758790)) (lf 12685058221) (lf 132506789404873) (lf 112160789856286)) (node (node (lf 1351717) (lf 101164197019656) (lf 1351717) (lf 1351717)) (lf 128107132035271) (lf 7986913395) (lf 136350985551916)) (node (node (lf 12684992677) (lf 9076843000750429503508) (lf 12684992677) (lf 12684992677)) (lf 134704470319253) (lf 1121531563521933496) (lf 1130512367516958732))) (node (node (node (lf 4764803079) (lf 1071946881670430756) (lf 4764803079) (lf 4764803079)) (lf 66524279136309) (lf 1990891) (lf 3473723)) (node (node (lf 116560313360530) (lf 13288824902) (lf 116560313360530) (lf 116560313360530)) (lf 12953575609) (lf 15772246187) (lf 117659421818926)) (node (node (lf 12282355879) (lf 8560117989505461846028) (lf 12282355879) (lf 12282355879)) (lf 44535388872717) (lf 139104664576181) (lf 138550545711156)) (node (node (lf 8781505959783715651726) (lf 135249997512726) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 118211661586583) (lf 8389533761) (lf 1130494775464869902))) (node (node (node (lf 13356032135) (lf 1130534359494672422) (lf 13356032135) (lf 13356032135)) (lf 1116998273120780468) (lf 16443547845) (lf 3359063)) (node (node (lf 963870386419851410) (lf 1130537660848177232) (lf 963870386419851410) (lf 963870386419851410)) (lf 1026937276964864197) (lf 16980222125) (lf 131954281152576)) (node (node (lf 11879620745) (lf 101164599672846) (lf 11879620745) (lf 11879620745)) (lf 12322920488879407054862) (lf 2023543) (lf 96767426125872)) (node (node (lf 12953460909) (lf 135251071254566) (lf 12953460909) (lf 12953460909)) (lf 1810635) (lf 3211529) (lf 1107970730014720014)))) (node (node (node (node (lf 1204363) (lf 1130538756333289492) (lf 1204363) (lf 1204363)) (node (lf 134702591025317) (lf 127556637229126) (lf 134702591025317) (lf 134702591025317)) (lf 1024093) (lf 3440927)) (node (node (lf 112161729912970) (lf 1130537658700693552) (lf 112161729912970) (lf 112161729912970)) (lf 2056347) (lf 16577781959) (lf 3449251)) (node (node (lf 1288081174635470870) (lf 6493893499862860808200) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 57729259987013) (lf 7584211025) (lf 95668115193886)) (node (node (lf 15772016811) (lf 7674737328758622568468) (lf 15772016811) (lf 15772016811)) (lf 14295916691) (lf 66528440393785) (lf 698136016963354636))) (node (node (node (lf 13221568645) (lf 1071941933532561430) (lf 13221568645) (lf 13221568645)) (lf 135802102669479) (lf 1585320401457348688) (lf 3457327)) (node (node (lf 1220629) (lf 936856485035114564) (lf 1220629) (lf 1220629)) (lf 4228309039) (lf 136905372803301) (lf 100067101294636)) (node (node (lf 12148121765) (lf 114358336749576) (lf 12148121765) (lf 12148121765)) (lf 114912455598217) (lf 16577880275) (lf 8855337970971087274030)) (node (node (lf 26941189316623) (lf 91269531746326) (lf 26941189316623) (lf 26941189316623)) (lf 1098999269653364932) (lf 1024123) (lf 16845471756))) (node (node (node (lf 2617434119) (lf 1130504672680280102) (lf 2617434119) (lf 2617434119)) (lf 8120639541) (lf 7047258181) (lf 3178821)) (node (node (lf 5838659603) (lf 1071965573368102982) (lf 5838659603) (lf 5838659603)) (lf 869299194305118384) (lf 16980467917) (lf 112162266251316)) (node (node (lf 15503515783) (lf 108861046964236) (lf 15503515783) (lf 15503515783)) (lf 14027432133) (lf 139104933028021) (lf 131953610063926)) (node (node (lf 62125695688749) (lf 101166076067876) (lf 62125695688749) (lf 62125695688749)) (lf 999917328870719638) (lf 8120967233) (lf 882790748645785614))) (node (node (node (lf 13490004103) (lf 1130538757541249062) (lf 13490004103) (lf 13490004103)) (lf 516139) (lf 7449944167) (lf 3473755)) (node (node (lf 1543675913) (lf 16846225512) (lf 1543675913) (lf 1543675913)) (lf 1026937276964839556) (lf 1135039063197843628) (lf 131954818023496)) (node (node (lf 15637717129) (lf 8781587005880947834894) (lf 15637717129) (lf 15637717129)) (lf 7583965261) (lf 136905775538391) (lf 1130485978969063432)) (node (node (lf 1080969475564880044) (lf 114361021104176) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 1827019) (lf 3195149) (lf 747682760227078164)))) (node (node (node (node (lf 1409359877) (lf 792718756635082774) (lf 1409359877) (lf 1409359877)) (node (lf 9002857885867424759972) (lf 127557308317776) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14832804045) (lf 3195173)) (node (node (lf 9961448981879698046982) (lf 1130511270958104632) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 4094074925) (lf 1908841) (lf 3416479)) (node (node (lf 12819095703) (lf 8781316786604770230280) (lf 12819095703) (lf 12819095703)) (lf 57729259986953) (lf 7584161841) (lf 136350046027806)) (node (node (lf 11068316686594672508940) (lf 8560226080294565445652) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 1089988771796639890) (lf 8121131113) (lf 1130485979237498892))) (node (node (node (lf 11074183301) (lf 747687708499165220) (lf 11074183301) (lf 11074183301)) (lf 7010591510958326464662) (lf 843877) (lf 3244337)) (node (node (lf 434197) (lf 1071964473856475204) (lf 434197) (lf 434197)) (lf 12953575599) (lf 136905372803273) (lf 116559775957036)) (node (node (lf 15369281669) (lf 135249057988616) (lf 15369281669) (lf 15369281669)) (lf 1044945627757707400) (lf 68727597867093) (lf 7084369478396991160372)) (node (node (lf 34637770711055) (lf 101165136543766) (lf 34637770711055) (lf 34637770711055)) (lf 1098999269653250196) (lf 2056435) (lf 1098963530625744908))) (node (node (node (lf 10134560903) (lf 1130512369261789222) (lf 10134560903) (lf 10134560903)) (lf 136901614297269) (lf 6778560549) (lf 3162439)) (node (node (lf 30238650327059) (lf 1107994370387132486) (lf 30238650327059) (lf 30238650327059)) (lf 11953940561512800755716) (lf 16175112397) (lf 1474612)) (node (node (lf 11208532105) (lf 135249326424076) (lf 11208532105) (lf 11208532105)) (lf 13758931085) (lf 139104664330421) (lf 138551351017536)) (node (node (lf 1369155863667154990) (lf 127554355527716) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 9076798001593970114710) (lf 3219847) (lf 936833944174329870))) (node (node (node (lf 9597722763) (lf 1130511270421233712) (lf 9597722763) (lf 9597722763)) (lf 1548459) (lf 7449927751) (lf 3162467)) (node (node (lf 153933104447496) (lf 16510050422) (lf 153933104447496) (lf 153933104447496)) (lf 47833655336967) (lf 132507192090799) (lf 1671244)) (node (node (lf 15637880969) (lf 82473304375316) (lf 15637880969) (lf 15637880969)) (lf 53331750395977) (lf 136905775308983) (lf 882790748243132424)) (node (node (lf 12148170899) (lf 107764488110136) (lf 12148170899) (lf 12148170899)) (lf 2056403) (lf 3375385) (lf 1130511268542185492)))) (node (node (node (node (lf 2483134469) (lf 1130511268676403222) (lf 2483134469) (lf 2483134469)) (node (lf 1499191) (lf 135255500439656) (lf 1499191) (lf 1499191)) (lf 6510338135) (lf 3162407)) (node (node (lf 86871016292486) (lf 12349300792) (lf 86871016292486) (lf 86871016292486)) (lf 1024061) (lf 13282196222757368004680) (lf 94568603549726)) (node (node (lf 1835166) (lf 90169080578056) (lf 1835166) (lf 1835166)) (lf 57729796874249) (lf 16175194321) (lf 98967589650476)) (node (node (lf 103915728511141) (lf 127553281785876) (lf 103915728511141) (lf 103915728511141)) (lf 12544308434414017740820) (lf 136905775554745) (lf 828747552983023628))) (node (node (node (lf 1105927) (lf 891802896575283236) (lf 1105927) (lf 1105927)) (lf 9076653868811560468630) (lf 1925349) (lf 3506485)) (node (node (lf 117110136283283) (lf 1107993270875504708) (lf 117110136283283) (lf 117110136283283)) (lf 12819226783) (lf 9150666052579048063176) (lf 100067235512366)) (node (node (lf 1324087980348203014) (lf 81373255860236) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 15772262603) (lf 139104933028083) (lf 7527136372163099492404)) (node (node (lf 131403384938639) (lf 114359276273686) (lf 131403384938639) (lf 131403384938639)) (lf 12618104422856248672278) (lf 8389599345) (lf 698139315632504846))) (node (node (node (lf 11208351879) (lf 16845684774) (lf 11208351879) (lf 11208351879)) (lf 12953526453) (lf 15638241445) (lf 3457359)) (node (node (lf 118208171532423) (lf 1044949473161969744) (lf 118208171532423) (lf 118208171532423)) (lf 125907840344261) (lf 16174915757) (lf 138550679928886)) (node (node (lf 12416508041) (lf 82472901722126) (lf 12416508041) (lf 12416508041)) (lf 5436399631) (lf 9298276040563618382004) (lf 131955757547606)) (node (node (lf 132503030849709) (lf 8560181054193896308774) (lf 132503030849709) (lf 132503030849709)) (lf 778315) (lf 3482023) (lf 1130531059349127182))) (node (node (node (lf 3020005387) (lf 1130517867491098672) (lf 3020005387) (lf 3020005387)) (lf 1564843) (lf 6912794663) (lf 3309929)) (node (node (lf 1269907) (lf 1099005862830047336) (lf 1269907) (lf 1269907)) (lf 127008023044231) (lf 1080995317913796782) (lf 1753174)) (node (node (lf 1044936279761125512) (lf 96766955749396) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 132506252353741) (lf 1117028513516142774) (lf 936833943771676680)) (node (node (lf 16308920467) (lf 130854232637496) (lf 16308920467) (lf 16308920467)) (lf 9224371956932425629850) (lf 3375389) (lf 10403086356))))))
set_option maxRecDepth 524288 in
private def p18631 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14c2c1468b88fa1b522fac04b0be9188e23a86228d0b11d4549468388ea2c2233ac05d14c119c602e8a6c8c3b017430e465780c6195a337c041161919b60228acc8c9b014c575464980a62be22abc5b50aad16ee2d785ba8c13193430445fd8cea17f22f6c6490bd9176633885d88cb319c432c465d8d0a197232dc6970cb5174634e85d08c831a74320466b8d061a2a2f7c6930bdd000e348800287c319b41f046478cde0f822e8c66b07c109c632382708007174400145d98bb2000a595c44709d52ca62458300959f014c5674aa18b6e2a82088c425022114ce2db85328b7b16d42de411981fa0462582c48f160929260338a4886a30d441754b27850a09fc11c4b2587160f32591c50709f5198623a866102892c862478304963f016c0394b1d80b60c1258dc00f01112b9e02d8a6b89160c12119c233022e038a30fc4730c3e29ac55a4ad588c62b9a32bc0a9163518a632486288c3f187c32b814515aa0be258dc23501d12c660158a88962f01540394b15800e0282549c1b10a1a2a4a589c51709392b7e29485868cc32a4424f464b86760c12295c6970cc10b162cf8ade845f192c162421d892208bc10e43ab8a560ffc0568396874b0eac1d24b1188ea2bc2587c063046a2a92586c47515992c2e227846f0a1a1272584c51709412c1e226859715692b7e294846715bd2b960338a4a955717b4555849c8c732aac2f643c987922b922f5c5eb03aa19c431c4b03890a2c0a582c06507960c1a581c30b060917ce34885f28c6718cc0ea4b01814e06b40ea4aff822a0392322c69d0c8a09c256cc48515b12bf6294857c95f71164260851d09d92be61108ace876f12141958304876b0ed41f283b695ef00ac03943d38aee0f4a319c6330c3d2bd613b81c095e700a403940ed81da0272578c22102892b9e01a8ae695df097c08e4aed822a027a575c22708f62b3c563cac70cb12ba622c803506462b9e1ab82ea95b3117456c4ae5878a0ffa571c1ad01412b8628e8ab08d0f1a443434adf875a08442b04add808a2a7623e8a9c95b713042764ad9864612fa56bc01b05b12b561dc821f01d12b4e28e8a54952b18043064651952a1942568c47d044e0512567c47f02892b360d781428b0711fc0a282f9043e0ee42c14acb835a029a564c03101252b1e3388626958b12242c384470a092b0e546867887ab06c40a143d387a60fb41ea4ac180ce294a55fc38b07a12af6294846708911596113856488f711ec1dd82f8957719c42f54689891e08f602d8306847708ec13e823c8c47088c0a28a91094117d60d78143012e188c34485f49573002400280e2956f0014072456588ea013c0a2421d8a52167c2c1421b80c20c12075c21d04ea086a073c0eb001a039a2afc0a9018513ce2b284410abd13be279843f09dd18b6342862c956b11cc24f4ab388d604e21d2c3a507fd2ac626084fc955f0aec11b4aad81520392555c6490d012aa605480c8954f130427845858a5215822c0c581088a1612552c49102a11a3e208841305dd190e3478642954704040454aa1871a14ca54fc077013d2a7611181449537014c17c4a9984f20a2c0d54a9780720312547c48d0891277e022804713bd1bee28085e48dab0c5454745398a721b5429b86d08a7314e429d86fa8c2f01b430b8a958d26179a31bc6890c6d2a4e24e81431523140433c46338d2218ca547ca8f00da1a442f24a73801a29ca331c68f0cc514be22485b70a5e0ffa547c61f0cae05142b482f8951b1a4432b4a8b87d60ff41ac4a8980ae01ca543c1c109fd2a1624084be8a5716dc2954a83889e0c6416b452b8a560ffa011c20508a2008c09645578aae16f2049c0a90189023e047800701252a0620b82dd06b129fe15880d1021d0446159809502210efe1df85dd0c1d032e2da85bd0a52118422440c7818e002406545d780720ba22eac0030bae175253ec06514f917ee34785fa94fb0f2c5264a7b88ba0b9a53cc50d08de12821d4c45102550e8e1d183a907fd29de24885aa94eb11bc28484a094e7003c04f4a71864e12141834a6f83ea08e2536c115013a003c0724a6b8d2219e2534c03b0021299e1918a5686ab118c1aa82ee94cb1f8c3f083fe94c711ac01d82ea94c30454071800f0139297e349861694bb04540514a5b864e295e24283048c3b045452b45db8bb6187252cc131002103b600780ec8c230adc16745df8bbe184252bc09f001e038a52ac4c109f5294e249830494a302a40714a4f882e0ec2526c48f0611292e24983089493124c0a84a4788260dec1ac45f18d1217c2522c5290ab5290e20983588cd31a4c32846678d3a199a32fc6010ce5177e2ef865e8bbb17743344a4183c20b3a329c6530ce2186a31ec63d0d1e180a51fc265097a16aa51ec6510d2619ea51dc0fd0202027a51cc4c109d528de1a683fe946b061c0e14a33890612fa518c43d087e13ea517c5e10d3128b6244857e9457187c348864e8cef19dc377464b8c96180634b8600945304bc15381aa8c771a5c31d4a2787120efa512c187054e0a42511c40f020919de0e986b28bc7178c33383be8ba7119c17645038c2a1406348861e814b140422185028147028c00580a48877174c33b843a8c5f1a1431746f587160eca34ac6970d29184e02a809e8c171a7430546078cea184a2f0c5e10c0d1aee35d80830de9) (ReplayFast.packedGroup 6 0x19fc5f883b916f62c4c22688bb0a2e12842c48bfb0b36164444a88bf0912160c10e8850962711cc5894b7b8f0222043d6801516f52fce2318bf2969322043c087ad1692210a529ca5302f9300e0d68bcc98030d7c51d87c297ff22ac5b8883c97fb22ac4578bf986be28ec3e747598f0222045fc87ad092e0ff407f83eb07f2040446d8b49108629a400888b106b20cec01b834707621ffc05c875896930abc5a48045008223c442e8bd90fb1111e22384f097f716442cb88bf0a5222ea5b8c04716e12fe628f850711021e0407f81010f5a23c42378b49108629a400888b1006e2a4c3ff867f15762dbc07787d915da209a5fbc0530d092fd601c855e97e70d3c56d4907920e1234244886c920f241c248886497e3011c17c4bef81fe00dc0624bed84f20a0407e82cf02390cae07f83eb07f2031419580c297d7118c5f34be9889e114443a803b10712f9e1a782ea97cb15342de4be381fe04040084be1888613c25efc5bd09dd021603a808497bb28ec3ee4bd78fa62f5c42a4bdb918e0c5446d46518ca201b25ecc10101fa2f5e0df80a6907708b455c481181fe03f407a80ef1076204411680e297ab18e40364bd3836607525e8c0a714c92f3e5e781b3035e21925e7c3fd07e60fac1fc87c5036229925e6c10101fa029a5e2c35f17892f2e37d806c979313fc5e3ca3b03812dee023847316f52f1651d878e821b034c086455788320aa42ab44d78106041a265c4cb09ae11225e1c46308c20eba5e0c42b0aee03841e84bbf88062e5a06fc0dd01be00425dec21303912eee2008bac8ac31354264844884d7111421e856083330cec19a8485061106560cc826b03292b6e28f8ada9773130c1a14bb787120e725dac4470ac507262348138838b072413f81c48ba30e242e84bb3828e08ea322c53d041518c658286910471181e2de84610c8a13b20ddc1bb0c0e18c25d8c185039e065a205c40b0b752ebe25c8182975b0cf41a4454f8a9e16f25d5c12702f9133626c84cd08912ea60fa8218974f118c1764ba585562e8e20a85bc9743190c3074b9f8c121992089c425012a044a5cec38b079d0d9e19e8366973712242be4b99891e0c025cbc0b702092e5615b81c6972719743024b91891e2c725c7c34307fd2e3630085f8831706ac0c584e897170ecc1d789ad80721b52317c0370c5d24860a381c0923701941814919935a246c02980511231246e4d68921009e246a4d6c043008a011c4d64b8988ae2d3a5c3c0a914d12e1623f81429707185c5a74b818b12128259dc05f167503b608a805d01d92dfe06a8ace8c5f02ac06142af8032185c5bb427188ea0114563814503e60abc0dd862f04e12cf623a84510a3212721cdc39b1679191622385608c5701d409f8097036f035c2ea41b588a2006423a80410bce179452f8501075204b43378ac7028a07cc14b81b5036e1914315819696fb08140944b6d88d62db2296c2910a5a08025bdc06d157619fc5bcc51715252dde2288b4e96eb11ac01d82ee96e718dc0ea4b7188e60c5c00c8aab88a22aaa5a0c50716812d26228846f0a1a2d245a74b6f802a01040364b6d80760bb2555caab00d90d46190835096d708340614b6980ba2bb2597c039165d0d4601a83508c8f0b6416b840507120d2432e864696cf11745aa43d588f20f525b2c4790cd92d761038b5c96c7019452b4b61868a2d7e22b82d696af12145ab4b5988f200545ac4b5d88aa04b2584c45716112d6e23c804516b306e403686fb02852d5e193821a96ab0c8c1754b53885a049258acb1500e52d4628c831309392d3e00f819302552d36012820502592bc60278af087c3198c1f04b4b87c60f425a4ca5f0cf61272376c02d00e51a9637680d30d490ede02d83b6968f0ca40394ae388fe014c2808ae302852cee0df848d02a1258629f8448803b00744b04b39856a0b3a00ec01d06be2752599c1f50429007600e89d2831f063c2244b11875a0bba525c44309d1007600e805914952be6150855e945715541d749cf875e03224e6c42d023d272e245830892f3013c588432b84220eba00ecb3b003a0cac4ea8b3312c1007600e89d6809310441d8401d92c2275459d801d16720c2c19289cb08ea27344e88aeb0a322be200ec9d712c2007459d89d5139605c44bc89cf00920c2c1108a2b13a125e61928b32803b25844d58b39003a05c459d806f00e20c2c19289cf13aa275c4e5804b08ea27442278a2b043e092c074849f001e02a433d8b4712f219a40128a82968f0d145a2c1a5011928ae227859b0cc100764ea801d1665193e2608abc803b2cec03789d5064a274400e80a901d2087c4e5894313ae012c23a8a6d1456051200ec9cb12f2250c4eb804b003a01d4536864f0162000a5a1c44d0b32127a536c02114d92d062cd84a0967f0b3c13a8236967b114c16c4b3b92c22cb459ccb3313a92cde2268515093917d603a85f4966b113c342423f84e608fa599c35f13a52c7e0178b1e96630fb421a4afd8906167457e44a385d60ba423383b28943128c21b84a0965f0eb42e94b2d80b60c0a311c5950c45210641f884107fd2c362ec862696130d1c16b4af995222a4a575c04b16192b1e23a81429527113c24e4a85958e2b3a536c347150529862d685290b551b5623182ea8d3b28c4542469789022952349c21f01cd1a4624983068b07)) (q (ReplayFast.packedGroup 6 0x1fc07f810105c227540b0889d1612004402385eb00720c4445745eb832601b45c185e708ae297c4578b7d17910b86440801f043a04840ac807e83ab1304440821d003e048403f851d090213fc1458281178e220410e801f024201fc145827903aa05640d541d58a3a130422c8afb09d6236c545412985c2048409481d5068e19da0eacbf9115504a617085ef0d6a0dbc1b58881003e0d1410e812100fe0ff414580ff04f20fcc1f583f9020229a40d58afb0ca617ac42088cf0326075431a8a5f0252004405b80390ff117ae1fe83f307d60fe408080fd008e0d741af884714ca064c053806d035a17aa329c6530f491ad607f81010f3229a435c45ef85c20d14440821d003e048403f828b01fe09e4080876b0ef60d1c3bb8a6903562bec35a42e19102087400f812100fe0ff407f83eb020217bc170877114d20d643998afb01fe040452c47338d6a1dea170c5ef02421dec17086b586ba1e22170c2790516049c0d58881043a007c090807f08b203fc08084c10a3a120457d84eb1516236c2d182e10021168e13c83eb097e168c0bc45ef803e04845ed85ee83ab040407e851317a6075456587d28bdf04842f78677978a1e92329c35d0f6517be440821d003e048403f83fd051609e41f580150bde049c32981ab0cee0d644558afb0d670d7445b46778cee17bc13c828b024e06ac35a80ff0202004413c828b024e06ac17086b28bdf04841fe83f307d60fe42f78c01108117be33b80151102007c10e812100fe0ff407f83eb020229a41ac878502b22154022806d0bce17942f78501010a0f543994785808e0ff400f83eb020203fc53483590cee0054440821d024201fc036835d0bce17bc042873382b203fc080871b14b22bea38dc3fd05160fcc14083eb07f2040407e81c317a119de38d85e50a0222040c9801f043a048403f86770e661e1460048db890203fc13c83eb02022a3c00882e116f612fa3c2c35d03220ff407f83f307d60fe40808a6906b22bec1af877394762992399c19303220ff407f83eb020220fc534835915f6233c1ea872d82b2215233bc881003e0874090867700fd1c6e4408193003e0874090807f016619de023804510aa056441f45d5913203d43fc40b3802a01b203fc0ff02021ec43c288df1196005418a80470cee1c6c0c9884514d222d403f8011006e201405982d58bce01b2059c6690baa02cc16a471b8f621e1446f88cb0cee011c18a801500da179c2f7808517b919de0238315002a03fc08080fd068e22d45348845032601b42f4863706be0dbc58087dc8243087409088ec8ca70c6c32941218cee058409046e391620c6c46d4121803e09e414082cf07d60fcc21a80fd024119de4ef8b03003e277c1fe80ff07d6040438d867714d20d64371467793be1c6c28e84c11102007c22c83fd051609e41f581ab0cee0d64276471b94ce1dcc00f877f0ed6277c440828b01fe09e4140810103861e240d885130e5a29a419181ab0ee2064c38d472d8efe1dac1fe83eb06b21ddc1a3872d09761cca37dc06d0df60f52533c7ad13be2c0c5334bc980721ff2584c7fd01ea2272371c459051603fc13c81010dc5299e440801f13be11641fe828b01fe09e41f5810114ce0d6458486e38982147437184ec96f714fc2de4b09802a2174022806d0bca14041ea88f095b3005456c885910a220dc329cb890ca62c2256cc015008a01b42f385e514be14041ea8847171222da533ca6713bd19de191851d15b205e4132867693bf007c10e888101fe04043d8878511be21844ef8045002a0d1c18d806d0bce1794334850105ae10dc336814318061f725a4c0ff006e2daa00fc21d003e23b24efc8b514d205f23b6c86510aa1b9e1b287c48dc729640d546c183862f3235cc01500361e8233bc6770dc51ac613c8281059d186e30d86b90d62073c37346b9839a074435c461b8d561b240e986c0803f040407e809f003e22041458281038e2fb40b08bcf0d95168e2d185bc803f2204260851f18122fcc30d845915b60d14603815913be1dac3b8877703262e2400f86190be202145ec876c93bf130428f8c0702b2296c5f9879914a6277a3ccc019002a1e624efc10101fa116456d84c10a3e301c04f8159068a2fcc44089df008e2d2441e87a1032601b43e785e70bde02125a4c9df008e130428f845915b6301c0ac834500da179c33482d708ae210a4efc45915b60d14260851f14b612045f988ab0f4a277c32a82d708ae20fc0ac8bc893bf17b45bd8b6f179a1f4a30dcc0917e6087444087b10f0a22d400a89df108a2e2422b861b15762d245c18b6f008a1f745ec886096930c2c1888a6b1195277e3c28b49181a11b4245848d13be218403685e51476302a606c4c10a3e13ea5dec0371779302e280866d0fb9302610e88ed04f20a2c0d581590a3e1304603c48117930a2c1408bc89693040407f8a69061629ac3c08a5391620c444634759863e236a10ec21d06161d643c08317118e125c5294759843a1e0408080ff14d21a0618e88b0843b08743c0888116921eb408080ff14d2301434085ed14761d62602c8f1161622c2589c0410fb11d665b787d8843b08743ac8b1297f714043374b7b802a2dbc03687d3008a06fc42a4b138982231c2c1c48b09f508763c0888116921eb400a810101fe29a4239804700da179455d8501151a) (ReplayFast.packedGroup 6 0x17c03f80850f0a048402e84790d72005400b879d0f4a1e5415787b30f262fdc079844d0f3e0b143db4479803e00fc03685e50a022b1c47881b11101048600f803f110a1ec443088fb002a1bea03fc0850f0a01a409084c1003e017402f8085007e11e403f87a510aa208400a806d0bca14045638565035a1dc446b407f803e00fc042806900be0174260812108f21eb407e801500da17942808a8d0c9a204c03f8ac68c9b130423d885d158e06b43b888f688f3232c3d888611056005423f864d00da24042f287330ee10486260801f00d2017402f8085007e141c28f84790c9e04843ac86f1010a01ac19c464f803e01a402f806b089211940be44798a3e141c244847911961e9442a88211186235c00a831f1796159223cc2af002a11e43ac8861105619344804479862e01b42f28abb151a19fc250847910262094345883288f311ec47b42af8f621e543cd87bb062e1932090c8cb0f4a215441088c3002a0c7c03685e51576140433f85650942235c2cb852911a501a604288c70242021400f803f0c9e0c5c03487ad002a01b42f28abb151a19fc3ec801f00c60d7c1b282af104a20bc260848d08f10abe01f813b08ca09e41f5847b120e1db43d088f1116223dc260851f069e0aba3d0c13b120e22bc47088e909822af458388e48edb11cc2278a93156a166c0aa851710e11a4e079879e80d301a400a87ac80d301ac00f806908e60c5c01f80fd00da17942808a8d05f20ee43b686930f891db618b8473003e00fc03685e5151a0be41dc850105020a2c0e0806b00d203f43b6884d0d271a4c567476d86be2bac3b688590f33147c052466d889e0b5a327c01f007e22143d887dd002a1d6403685e50a02193c415806310c211fc336464f8fba007c042806b019a193c0344789835a1412327c36511f61234260835f11be11e628f8455829213fa157c0cb09d10486042801f007e0a2c14087990f0a01b42f38a5f055e04840a481c0855f232c43c821d075220fa090c01f00d605f40a7803f010a1e1422a812108f22dc419082af0a1a1eca090c4c109fe141c28f8b710242275222ac01f00d605f40a78063007e1e64042878500da179454685e714be221442287b10fba20ac5c48b8306ca11ec45a845511f6240432788fe8f0b231c3acc31711d911e63e18365108d0c8643c87c906ca2222042c01f00d6019c042817c83270c845f5412388f20f540a181b90f910216140801f00c20a2c03381c100ca00fc002806b0302048c0ec82fd010a222443a884d0f9222143ce831d16b102160c980850fc21f743e28b350f9d021604285e51576140433f87310cde2d9447d473190c22194585885085fb0c843c241d98982122c28f84fe83270c2c3c28193063a20745a480ef0fe9048e035801f00ce0604140806105160704032878902461d640c9c82b169203bc402412380c20194033803f02461ec441587dd10c207543984123800a00fc033806500c2000c07e8123179e1a8436182fd0d8e064c06987c0832702141b085e517f62192001c7d7104a1ea442c8085002a01d40d7800282471304232848b089201840328067007e146409187c50f821e3c23a801500da179455d85010cfe159424e87e7089a14a43f241238a3200fc00280850bd218dc232800501fa064c1f983eb01fa07641608435024502160368b6f01091e2600f806100ce019442687c9110a1e7440b887d08ea005418f8b5b16de22242f385e51576130424586690a0219fc536856510ea224455e8b3711191e161a78a628eff21640d787d6834b06941a9808e8ef70d4c551477784f20fac27784ed08c216f23b8c48909fd1dae01580c48e6706b428081428e6300545b780750007000c2f246cf8d5a020c36746c5804e2d7c32a85db0255185e07f810100ce004206bc457004e185c0954097808a01b2001c5f30a0204fc04b80d700051b0618f847515551ade0d786c48b9f1c0437585cf0e151ad643e88e107aa2162359c63306c219de1af88ce8c6b0d843d9463387fa0fcc1f583f90fae29941ae87d28c33034c41345f181fa0472195c1b10c660f520c9c19115de04e2094c0fd0145021607f80170f322dac3c9407f835a028a00fc129003e01fc2f7807107fa0a2c13c828107d60fe407e811d023e0e0452382cf02d60cac132825f03560ec435a407f803e09e4145807f035604c4039407f803e1bb431a801f025217bc44080ff07f20404042807f002200ac52787f501721ada042c7ad0042220431a8843068a2e240c986190be2021451d87d88c6b04a413c828b003e18d401681ab0cee2b6c44080ff050203f408e82cf02ee057c12c81c301c62f345e786b30d851ad630384ee8d67007c09485ef0ca60fcc1fc86b3091e0f445964677803e04a4440828b04f20a0407e86770a3e1ad408e82cf02be28ec0e18bcf0e611ad622c843d0d6704a400f85ef060a194a33bc46104f20a2c00f8635005a06ac1f58bde8ca722c4476830f118d18d6039801e8bdf118c017832f17cd17ae35988aa85c31ea40c989d480ff01fc3d0421d87fa0fcc1f583f90f4a064c42041d58fba06bc430412987e60fac07e8435023d04861af87c2814f0a2c14086c080ff064c41e401f85160a0408080fd003e048409488c303aa238403f81c3014e0d943eb407f803e04a43bf812111861ad444087a9043a))) (q (q (ReplayFast.packedGroup 6 0xcc021845900d605e419a84c10a3a12042d18086836b147434b41798276004c00280a70c6602ee022813b00da179428083d50cee1ad2034c005003e010c03580bb027601a42428035116200d437180450066004c03685e70bca19a428083d502f20b5c42188f1068a035c0c88afa82f300cc21b84570286211c0d68ae0810f13a404384ea8177010c42e80bb02c203d444f412988ae2d3205dc005003e00c43ff4069890a001400f803308b203fc1f983f901fa14841938a71097e05e42d0825d01c60f42021c06900860c2c56a868111d9010e02188ec80ff0d5c551404380d201ac080807f008602ec009801b0032005c30b85eb0252024419081a913a902ee021807f00d202ec0da822d058a185c01a88b0845b01a403f80bb045a185c01a8031006621d445b850d05a908b6034807f008602ec0da80ff02020abc534832113aa238443e885908a208b2157c85114760114157806c8643118c1a842af90ea2f3c15741b58bd6001455140bb808601fc03480bb036a001401f80610ef621f41d48858836b02ec021807f036a0b161628859008a0c841628a3b07531f5c5e5866e858b0a2c14082c486430a2c140887d058b2f1c0ec41b58176113c168804300d201ac0da887d0ef600cc0be41b594762f3c0da804100da0abe2f28abb0a0219fc5638730836b1f140da822d808a1a1205dc06900fe185c019803100ce113c021832101761fcc3f687fd16160d4c40384c117b2147c3df804101ae06443bb40bb80fe01a4227822d0bce19a452f82d900ce185c019844f017508b630b80310066113c1908067020201b4077804116262f640da8b0b15da205a0dac3fd07e60fac1fc8772808701a411682af000a00d40188033036a0b1428c804317b20b542278c050643001433d866914be0b643ff80bb8176204216ac0fd107a1fd422888b708de127433d8a5f004603bc44a883b1039010e28c8035006600c4021883d0fea1f3c228804100da179c55d8a5f0cfe04b424e820908e211bc45d88bf05aa22da021c519006600c419080fd0caa19a42f6867b00da2a4c020804308e21f043f3823515710c8628c83210bce2c4c0364321889e0b6452f83210cfe2aec03680410f8602ec3df432194be113c16c839915261284238858906421fb4406812d040614ec40584610b090c8654984711616297c22782d9073602ec423884b10920b56260852908c22a3a162c069045a0abc0028035006600c441c887517d21fcc14b87c9008201b42f3866914be0b6405dc0bb02590a5e07e8a9e836b08b40da806d008a21720dac069055e00cc0188035045a01fc03e8abb0cfe0b1414b804503690a5e55d867f0bce19a442688510e621fbc28c84c109160e6c549886908e2118443682718a5211220dac4510bce297c09683a9052e2aec33f85e50a022cf43608ac70ece142c0c281b504e10b1641e8839106e113c28c847509390abe116807f00d203fc0808617055e0d141ab82d5087601b42f385e50cd214041908a8310a219bc0088061058910ee07f8101007e004216ac07f0c2e01ac5d542af954601a2116c07f00d201ac08080130036006400b861702520d5c04881a9108504a641e87f508ca06a409c820d030101fe034806b020201fc260822d0252004c00d80190c9a0da428c82af06ae16c2157c101012206a42ed883c8253040416a82af01161dec044843b032206a432a812913a910ee1a2866d0bd50abe16a82af0bce01b401f843a855f146403e83fd07e60fac1fc81010cd2297c32385b315060d14048819103520ea415788408c8f0da403585db86722b522d9c1010b632ffc23cc1a901110b560028035006611e4047834505aa19a433688ab0bd620f428c8b7088f300cc01a800500fa0ff41f983eb07f2064416a866914be0ea442082af10790b5616a843b820203f4023804500822f5a157c44f008e11cc03685e515762a3433f82f90c8e16c42d9843a845b040443c804708e608b403685e7157619a452f867f055e0c840488be9093a141c3bb4321868a0d4c1ab887d150621d2157c19103520ea441c422d82020aba094c5db075101fe03480ff01fa01fc09484790642233c237850d0c9e2c2c227867b0cfe19a455d82d900da0e6401f80431042038c116889901ea2b243fc464f81fe040445580350022048401f8aaa864301f4080804708e601b42f385e5157619a452f8a8d0cfe0be432787690d16191c45b832106ae0ea437dc1910121191e2108473089e2d4432382d68d171da4210847300fa00d401988b7108e113c5af8b510c8f0cf4323464f8a1a0d74585864d006a00cc5ff464d954617ae1a98357115d11e607f81010026006c00c832102420d94162805f002104861fe83f307d60fe40808841024222aa190c101116e048442342c582021f3c09087c2825301fc0948320855f004c157412980be28ea03fc28b0502070c03f887911120d9409487c8855f006c00c8875107204861ab80858352024203fc07f008a0a2c14081c300d201f4042876902420014009803300da211c0da871a82431dec04288cf07fa0fcc1f583f901fa23841af80a314c9021602281010a1a0f54342832b0c4e113c0c88abb00da004c048835306ae17ac457407f80d20404426885510ca14345b88837035200cc048835306ba2162034c01f00d2017c42e801f00d2) (ReplayFast.packedGroup 6 0x11cc5a8401f889a007a0eac36d17750436211810c837f0a645cb41b780ba2bfa0bcc04b1599052614e812080bf0a7c02f413b80a62e12012c02507350146028847a80671194019403588ce00d2095c0670d21048e01d8ab28243103426b4107881a08bc26b4101880e02e414f810481af051c55740bb8ae215d426540a788260dfc21a40918f5e1eb41ff4087877e043a042c42301a6043a034c2bb1241017e2078106806700cc0d4813880870114563403580722c42014c4c10b05007e238858d093d00760028304803308843304013869e13a2001c0030f0200a45f1806f1102004c00f828100b20a2c02a81c1003a006402d83f307f2015c1e780fd03aa00d43528813035e1f0201ac6530bde017c18988c6803b016c1f983f900ae0f3c07e86c70c321a8200cc013003e016c1f983f900ae0f3c0da801902de007200cc05b0031007600f805b00aa0a0402c828b03822f3c02186c30d8e0bcc10e401380520fcc1fc877b01762b540098be300b6016402a8057079e00740348653090200d2034c101011206445518345010a01a2009c029002601ca042c4570d89004e0148aa30202022426980130ef6016c02c805501ae00d203fc4890a0900a60028029003d01a645588af06be1f3a02fc77f10f9010e14582790d5605bc0d54035806a0ff41f983eb07f22384467835f14c900d61458281038600d2020c02708ae04aa00cc879111201541b287c88027040404484df0115000e021801300060064529806917b500d607e80a30d6618cc1b288c280332204009804305160a0430b8019003e019403081c102922f3c01a804111e20a0414581c1050e017c11b86bf00fe0d844128221113901fe3e082210f95017e0b68a990d560b841b087d8808306dc42c40358086000c00c801f00ca1164242830b0a4212fc1f983f9006a16841e88300806b209c079889e8033000c1858ad50dc6004c3bd40039102004c021828b01fe0a0408080030a42021400c8617064e2d5c0e081d9179e1cbc008803f00ca1dec5e7806d0bce179428085f30a220ff41f983eb07f21ecc4328a650c5620ba00cc0430026000c0428521010e22043bd801f007e01b42f285010032017c42a83d50d2e233a00cc3f3010e0fac1fe83f90086004c001806911561dec3d28881010a007c01f806d0bce297c5c488410bca140405388cf02461cb2001c0871102004c02180fd000604ec461807f02b220fc00c8121119e144c04888ab006a00fc0208a9f0fa5024607f810106ae0044048803f00be064403687d30bd206cc5b94121836a010a03fc881010e04ec0018013008611640808855008a01fc09381a9024205b4048801b11320d1403685e70bca19a428082d707aa2a7422988cf11ae234c260848104e101fe09d808710aa01140018013107e00d403f88aa81af0a2c1408a86806b006403685e70cd2040406b803516bd04ee009810101fe0044001804315d2004c30b888105160a04080803f00ca01840e08149179e04ec0d4816d01220d140bc801b00da179c2f286690a020b5c35a8437028606de3e2836110c905e640e80f3112905262428ae08277052409d88af0d6a006c5e541498202211c45b801901ae01b40c885e7012219a45b0413b8202144c09d819101220d140a483d50c4e2aec036836100361f3a0a4c83710a200643288b5e82770cac41b80d710a1000e04388810026010c22c801f0006052409d861700c22d540bc8a9915f62b6431a878e8277004c4408087003e000c01f813a82f3004c4408087003e000c0a4803f0086116414582810c2e01940308b5503821ae403685e702da05e4349879482f30a1c140823701fa05e442888130f8a0d1c03a86a7036e1b6a0bcc1bf01e620740bc87c0837f22543e58179868e1ada001c03f1186185c0328061104a000c079889c8293007c440801300860a2c140814902f2121430b806103821b0c5708bce82f3007c01f8087110204ee02187a5036a005403685e50a0204ea0a4ca8b010e010c19188c6827700fc46783d510aa017c3594087810e00543d68013010e006400d813b00fe20f209dc0130177040423c40858032006c08080690d7220f41a98084810f004c043877b0276021c17888810176052431986b306ca23820a4c0fd00be2a7a05dc28b050203f40e180a305e218cc35980bb10b104ee043804308b2130428e8481027613a42758353032206a40df835706a6120428e84c109fe06b4116814902f108b61ab804700da035c2f288510a022e120dfc04713aa01b42f2850106be13fc3e181ad037e2e1441b413b810e004c09d4179808e0bc406b8bfc8277040404584e70111021e02181b5010d029e24084c10a3a0a2c1408a87090214742608455003d021e440808711e20d943ec4087808e01b42f28501003e017c04383d510b9021e023806d0bca2a3400f805f010e0be402e850110ca2dfc417408788ee11fc4324069865a2faa01ac3450df5004e4408005003e00c40218069002600d404381610baa029c07a8005003e00c440383650f7d029e45283650f95021e0028297003d00d60218013090e2b4a009c01300d2010c0da800510aa219405386e6802701a4002801f006a010c09d804514a6021c0bc80a7179e004c2f2850107aa050c23f88ce8027004c03641798a421a5a043c005003e00d40348a530276)) (q (ReplayFast.packedGroup 6 0x75e144828303ad04f609e863785120a0c0ab816b03af08e430e413d8d7e055c0b3816b0f86220c27e867d0c6e1404016828d0506070409e81d715d61fa411187cc83af213c0eb885b06522a220ebc5190492075a09ec13d0fa51afe144828302ae05ac11c81670f86220c28085b9051a1f3c0e086bf0fa62bac0d887cb0fc51f4e2dc87c703661f2c43347cf85120a0c0ab816b0472059c2dc828d0b6e19d40e1848b08ca11223e5c48b0a091f0e0b387c311051f16285887b0916222a3e1c15702d619e427e85828f8302a44e746238b7216dc23584488b0705bc47744fd805a16e41fd85b7051e0fc41f484fd0b0611ac29784490916228431187bf8b2a23e2311c4a114f214640c988e28b0716e4311884f112e11d45858a93114e141c2c146238b720fec2db828f07e20fa4232852f089211b42458623117223042ca8a788c47113c585849f0b2a242227ec5b90f7e1f043e484fd035a1f1431188530f862a4c2448b228c47188c5bc88ac8c4716dc029813b0c4e19643ce83b916f2145c25086230b122e6c46047c58f922de444b44fd8f9213f444b87c515251f26239847510ad13f62dc87c909122d0427e47c98f922de446047c98b2a12843e2c50701491f0e42b885310de16543d647c18b7216dc235844909121f04427886f0b2a12842f7851910b51f06464805311421eec47c85190c451efe46488f314f22c2c3df859b112d1efe1ae87bb8bde23723dbc44f089a22f23d9cb6d06f62dd23d8c4670f1d1ebe13081e48f5b113c1878ab48f5311d424f47a5817214ac21b4111812a04422a7c2a9082a153a3d0c0d114fe09142a1479d88fe2a6a104c20913011e6e2138b9c8f2b104459883ae8ee30a843b882ce882f105c1d745fb801a17ea3c9c27f059d1e3e20886f4877f0efc54a810e8f0b06fc54a80848eff12141804721852a1c821cac299177d07fe0ff83948c3f014c30f4607882a181a083c29d020d18c603286308dcf24ac18c8930837306e44b18973036225920dcc6e703722762390c29d0e411dee23382ee8eef002c00280888ed3124c22447678ece24ac3b489308ee70fd41f383b28ee309f41398216815702ac0624721853e1c823b6c31d14051d9e3b38a050622283a3b4c30f12591d9e18b831d14010dde37b83770de11d6653182e70bae119c07544478882111a399c4d509b60bba398c43d17c11cbe53183b104260eba396cbc309e10276003800501391c6e5068a17062e24ba37dc46305cd1b9e0d981af13c906e60dc89f28ab7111421e855a8dc727a449280f512fd1b6e4d8892501de25fa0cac083032a0522090c08302411b1e069854301091576234855c868f01541a380728d8b119409c447b8d8a11ea237c00708dd027e0038005013d1b16007800d01391b0e298820081b30ac406c46c188c2158a35cc42b157d1ade1528655856a195235ac2a50ca51ace2f7817c8d4f15bc35346ab8ade0e441e6408d811a2bca353c573099514be247852e8d4b15d42d5429b853616ea2fecbbd02fd082e2fe820a8c7718ec10546a1848a082a34cc4ad0b551a4e2bb85a88d230aac5bd40a1801e00340504229848a08a231ec63d037d18b614c81050c7a18b20fec1fd04710e561ca85328d1716ac56f85ac8d03003c04546778546193a337c5770b55195612d82ce8ca710645f243a7874e031a328c1e7054619020e4c17b03920602327c2b703c2193613282ce8c8f0a942de4645883616f426784e112c1190615a8259059d11be00280a085ab0af4237412197620b54090463f80a62c3409d463580d20a1406b452b8a56180a0e4c02d039118ce0a38b271766045403445fd8bfa18fa2d3c5350b4d18b605e86448c57103c0df46198aa216b2082c299081202f408246178056030a140c2b10501184621e855c81b3036421182291742043a0f2c1e50c21178634c85e1037d0e6e207829f0736017a309c48d09f517ee00280c4842b00e410a408d8016001404642e5856e2902060c2e50182293a2f9cab900e517b655c8a888bd7070c0e2818d0c2517a616e8a4e88a7129422944af895e16b22edc055153d13ae23284ea8297052c0e241bd837a2aba2eac41705ba0eba2d9c44309d516c62d8894b0b3225622d8c58f0b1a251a2d1c2a90a9d16161c983fe8a87183c295c5fb01f1144e10a8469043113fe29a85ac8223061408844f7897216b2274c17b030601640a844d788ca28e223dc05d01c511e6215811888ef12dc2d640f78c0617ec07b446f8856038408c411189ea04421cdc60907350656302862d03291156295839c88a712442d340878712108c04340fb971a03ea21bc409086d10ee2048295086f02e408243fd854e079c1fcc25f07530ea416743f381722eda0eec2b703ba0b3a1dfc29f14450ea615c811e83770e442b7854303750e6e34d85ba86a3180402f4347800e0272195c6410bfd0c9e02b80e88647060c0bd805915490c8601580ea85c30afc5124103815e040a0fbc1f7042d040e03e810285bf12f42d642d784fa085204cc09b0131065e302862d032d0b56316860483f30b7c14b4099813200420ddc1f90a65044608882b303750b1614b8005005e0c2419c42af896e149214bc33b0666016c18442878a060512140c0d90846043a13cc5710aea1122138c4b70b5508b60978182843b13dc27c844883b3) (q (ReplayFast.packedGroup 6 0x28f43d44017802a05944418045006e11d400a83d5011201b4471851901da083c10689051012113400b849d0c72025a076c04507aa11ac23a8145043e16e41fd828f07e20fa407689090a5e23440d080b3035f00cc3da41a18bca2aec546867f0f3a12841dc85890b0103b602283d50b6e16d401987b501662aec33f801f094224142c4855c80db022401b8623008606b423a8045028a00542db85b5091206840d780b300da03b400f81cd00661eac3dc8519170215720e6c46b0b7216d4107812f0f720d5c27840ed806e005423a8045028a2bac04486230912068402181ad035e01b42b280b3043e19e4546879d077215a40768263025e097c39381cd0ea903b60eb80ed00661e420ebc0330f2d01b602280b30f7a01b400b880f041a00ca0d7c4750b6e16d42f28abb151a19fc3ce80a50a0e128424e85890ad211340d7890a8343188c244848b15d616dc2da87d511b223142b285191046068455d867f003e128446a8589035f083c2ae41a180ba0114059806d0f4e005c03b8b870ff5022602283d50c4600540b68089091223ca044c46b0b7216d4044851f0025022631182fd092900de00a816d11dd00662db857d0afe0ee410f8018802b005401b88ee807729cc0db4037914206bc256848305120a0c11c88f908fe217a00cca850f3900560a18015116600ec4508019089e0c7404480370cd219ec24f87a90f9229f44374037914204f4227831d15ae0e6400c80370125022618e844f08e2127c33c850115ba217a01dc59b114100564508143011200542cc88f4802b228400a81430112006409e80a910be00ec0d081a3889a23d20d0c3170f5219fc55d861f16de01743ed4089827a0eb40d1403b9142013424b8181002a050c09e885f003202a418b803b07f60fc41f483f703ae187c048800b034202220ebc6230b6a11343dc81a106ae1cc20d1c46b0b6e16d42b1813f842604f607a8802802b11ac0268497114216e41fd828f07e20a0c1f48289002a1dd43be852f04721e342ca822307e211ac1f485b907f60a3c29785ab0ea10056311804d092e060445085b5044a04f442b8045034604fc398852306ae23143d3831f0b3600545ea84a0827b013424b818108d616e41fd828f07e20fa4297813f05fa07b42d584350b9d0066450813d02d2050c110813d003204fc2ca84710286141c0eb84a109360c7c18e83170872089c1118add0c4a19ac2b5422790b6214c17e885683af19e42808add03ad0896283813f8b7216d409f41b1919222cc479848b0c45050e0268782827f068c2754019827a05a41448283046e013409f878303ae006424781b0803301142dc85b70c46112422584690286088400c82250b0d006641a890b0b320062112c0450b6e0fc41fb83d10afe162400c8828844303cc416414391de0c74459413f827a05a41448283046e01340a18623027e24642db8225044e1e1c3ba878d0ef208842bf844f0b121982113c0f3044b16dc41688351046207c3e485870afe0ee42c482f915861eb20a1c04d02861dd40ebc0f31029050e026814309121e340d8c0f31069050e0268919027a05a41448283046e12540a182211051050e1f883f7079e050c026882301e61df20a1c5810b1211b40a285010cf205a4026822503ae141c0a1804d094206c2112c5890ede20b4418831714e9075e0eb80f30f15075e3a78509036303cc3c3414391de0c5c3c1413d85120a0c11b804d051a0fc41fb818108be04f40eb8481090a070c1eb8143115221bc4498835121208840d8414385060a2411b8143044a0a3414181c310f6215c4688223036306c43954225851a0a0c0e184fd102a089411344fd844613f4418872b0362206227ec223044f0eec3a64143851a0a0c0e18289046e21cc427881b1136229c11383bb028511fe11185930ea1075e0268181035f117c0a0c5b90b6e112209fc78311920c44459413d8b7216dc2418448809b160c026813d027e0504464414383621ca20a0c3130f7504fe464830f116504f6026805b06161bb2029c5b90f9501360b7804d00a604fc4664053809a05bc3e1850102d6228c0ab886302ce221c09e882d151a014c23f813b159e1e741ea8179035a087c0eb83b9158a23f209fc04d02de1f0c280816b1146055c4318167110e04f441685b702821f7c0d7804b02f204fc54e846d043e19d4481414182de055c0b3816b009a221c3e185011146218c09e882d14fa18da09ec5b9009e2bc411083d508da04fc3c488fc809b1f0c280816b02ce16e4441804d028211d4414804f15e215940a183d5114e22a40d6807e809b055c0b3816b110613f433d8669009a11b423a813c809b059c3e188830a0216dc026814115d6050c0a281ad043e075c338848f0ceb0f2c2c34671951a14041ea8145043e050c0d68aeb07f616dc1f883e907ee19c42c384890cea2992338c3b905f219d43ea41d7843e05ac0eb86750f99075e3e18501153a19d43f4414182ae217a09ec157005a16e42db83e907ee188c224885308d204d443580250f821fc2026c15702ce1f0c44185010b6e04f4026848f0796161c10f885f15d605040d686710fb501360268053119101360ab813d02ce0a34141804d038612242dc85b709f6119410e404d90ae013452e87c6827b055c0b3816b0f86220c280813d03ae19f442b804d0f8d19f657580530fa9) (ReplayFast.packedGroup 6 0x13c56843f1884e029a178c41105e10f86152864487af130429243d5830200b40bd410387de0fb454081030bd10ebe20c854d09aa13242de85a504ea12945508448875b12d430c4397885204721b7c38b178103a6004800501d10b864c180ef124d0676009819c839f03f41704111839e0442023c411008d0a3e215828e83bb0a8c0ee4159856a05620d0c41103410ca61948ae686d30a9430342118422099a1b3c41508690d961cb8b8e86c3148c0d54091871202421aec27b059d0d5e17583b0864f0e04157430b83e618b217ec41108690be61bd843485e30e0421a423784e608da114c1f304510b661b7836685af0dc41ba86ee8117002c002808a85a3116c522428f872603741e841a7864e00245444085976e069c042428987662fd41d74193882a109c21a854d0f1e06845ce80390325043e2a1810e848f0d1c4af40bd855216f2048c409017a0242043c0d3010d069e331860e833b06740d38290845b2d7429386150d0e15b2113c691044b138c268844884430184181420d8982122c22441d9897214920ebc4271649025e150809683a30c142218342839b296c0028b66836f06dc4b9835f142106de1ae836112d506c612b8a6e835f00bc17441a987d20fdc25141a38e6a13d43af41a187160eba0b6c009156d05661298a6e82ab0a7421b415383da09945d7414f854a19320a6c1ed0a49050e0f68265075101fe150807e827f079c1164121853a048209ec0f512ed04d6201813481db0a8407640fb886e02e407d413785822d4a09ac42f0cbe0e52098c2b30f0903b613082ce81b303543d240b3816e03e204bc2d7059d02460828b9f073902261b78bac80ff094c59c406d854201b203bc1f3048e15a406c406d83ea094c10c406783ea094c15a823680bb109c1e640538ac616b2012c02513d9014621383ce809b1054023c4270869008e2818022808b0d4c5a2404383da193201bcacf0067140c5ae402985421eba012c9f5077626c200fc43d088613b200dc02f0ba5006620a8646802f15cc1e6401587120f845db4013802a004c1858ac1003d004e009801502aa05640a18019002e226c4668043003611a409b813511aa00dc01984a10cf619a4036802507322aa43fd401b802a05640098017119a055444d81430032006c0a9804d0b7216d4014867b0cd201b433680f307320d1407a882309e21fec1168131155100a602180290026005c462801502a621ec0ac88cd02aa226c00c85b509422c2c01b88d1025e147c26b40438026005c00a815310f6056446685b90a0e143430988d0806f16dc2da85890b32157446a4017802a119400b40338b32128433d866900da00940798399018e1faa00cc8b30026006400a4029802a0564026801f0926188c1b4849300ce192a00fc0131191006623588c9002f16e42db8768802701343c18013002a05644774013802a054c2dc85b7062e005c2358623151e124400c801f0f7e16e42da84a10a0e00a40198a790026238a019c5b90b6a004c43f40298a32142c445401f8032005400b86230922053c0a6831708e619e45468bf10772007c07480a90279007e414805111f1006600a81551141005e18b8473008e00540aa8153002e21cc44b8b7900362f5200bc017116623d409f84690b6e16d42ae85630b120e643d68a3d00d9005e18b8473002a05540a98017112e2d0c33c8a8d17e20ee444b85b901ea03cc3fb881f0cae018c0548aad01d206dc319814d0fa214141b288b8802f0c5c023801b17aa2c1a00ac85f028600dc00a80170c4219a40198077006e005c280867900520c5c01986271576011405984750b7216d43db849d0a0e006400f80530f71006601b80170a0219e4014831708ea12742838ab50b12011400a81650066010c3428627157602cc32c879d0772006402e8581091209540d7405d8b7216d43de8053835213aa00cc5b909f600644844043862e21dc029805c806700dc0148317002e140433c801502ca010c019805d960e223a019c01502ca00dc00b86271576140433c8029062e010c32c879d0772011405983fb07e20fa41fb805d00fe00cc048407f8b12188c1788037002a05b412a812f039a1604226858d092a07645f988ea80bb00dc0d18ab4808716dc2da820f0aba220c2c486828053005c2808679006e11d400a81650b6e16d402e802905a2010c107855d1106162446e81b1063e29e2021c62308d6068c021405d80ba00a6441847511660c745498b0b0a0e23cc01488c880ef16dc2da820f08d2158c1cc88b300db113c18e8ad680bb0bf4464404380860c7c24e85190f89010e2dc83fb051e0fc41f4887f118a239c297848b11d6238c2c6850d0935005e0228037002a059400b831d062e220c1ea81b0802f00dc00a81650b6e16d44418017041e15742c4805300861a0a029c01b00d9005e00a8165006e005c4418089012e010e022801502ca00dc00b88830cfe2aec059867907aa2bac02181ad11721f443d1807700fe159440f805d00a62b8c456407f917216e403f88c0812f00540b28037002e220c044867f1576006c04b40898f6e01141ea8475028a087c02181ad093a127c283858901da007c0d0801b0086074404b85e70cd2022456b41a18b6e230451688b881db029448240898b6a14ec29b875704be1d1a036c44f0b6e16d410784690ac615741cc858905b2))))) (q (q (q (ReplayFast.packedGroup 6 0x100c1b64095812a177c0894385816e0e121b6c0d506d90d5e1fa83e706ae1dca1d9c4db0765066e20483f28027004c0cd442f89ba10ba065c3e70195168e13b8b94877b168c387436393b628144bc89ba843b020c35741f987be1bda0c7c43d03f1042e08583630779052e10e81c70296063a2f3c315141d0c862e585a4826704cc19045e3937e0eec506420f841e05f22e8ca0b077626ea060c38b0181172e220843d0b0d04f609e891c8b4713d438a44a58a4a1294265456984ae19ba2acc4450c2112c626d813687ab05ec1ea86c483f312c40fc41d583aa10da2a3c5690dc1050e09b81430836136c2d18418828710b4285851902861432089c2b3022508fe13a823e8a571b9c49744ff80720baa27dc2c50ef513e603280e4894711845da84f081eb27fc4d080f512651226244844885b303a42af429d800a030a11bc275046d065e14e8196837f02dc07c82d9037d0f6e1c5828885b30f6c2fb4095812a0b62248c29f0a7a0414517840a884310842e8442f803214fc2b084a50a9e09940f681c9092216321cbc381072d100604f8b16812f151c2b04089881a020c0a48b93011100c6018809687f312b40af8a76854f2b040e241db854e076a1b6c245037f0db40df4189831206fa1edc3db0bc50ea614c82450f490de6057806c83ab07542ff4137826e1bda1bbc0e90125062605b824f0a5504de09b81888573092406c418983122d4a0eac667144d0626007818908020ae438383790dfe0f7c20f842f0ce6196c0ea42b983120ddc4e682b909f610621bbc1890a190db605b852a82870a840a14185853e06140cb418983120db44e68b5306ee0ae427c43778572003c37f84a307be107c132840107521804339842f06ee1c3425b84ff07350db600781890a321bfc20f836d0a3210b415283f9083e10041d486010ce61564217452d84ee0b3a0c4c1890dd610b415181428a0715542d6425384a62cca0edc12f03b513e6152804287f307b41fc44c781aa034c38844c387961692253c4b904ca16b2237c133030510ae150825f05c9052e0f184f902950ff627c83fc86db1004215855706da0524391843b0e4910ae20083a906db1804339836d085d0ea60df81490e3d0dd606882b10751003e20186f70ab2003c04181490c0a180432e867306e9003e00786bc823f042408f41978292020c0cb43cd879a0d0a1fec4a70a4902ce12780b287bf020c35e43cd898e0a420f9c29903e50c961928b1e85a3167416843a9816e0efa1c2c0b90e810dd61a483df085d0cae0bd86ed0301003e1958189001e19dc5a9432b96a6003c33b841883671b2c04a86a881bf12141e6400f885a047c00780df0313137428c40df96a60cac00740a1805e0bba007cb53054610b40f3800f08de028405180fd08560ae416783fd01be030c05281b30716062429641b3885a14b42b5870709ce0e141ba89990a2225f2007c42d023e10b45a981e705460ea41fe80fd08560ae400781b3071614340c4c4e7031106ce052842d018e15ac28684e7070a0dd44be899912b614440d986c888331c1c2e5870a83130a8c0f386410b6a10641ff85bd0986062428145e584be1e4c5144209931203bc4dc4207840e0822272c38b0b9e139403945cf805e00ac1d844e580ae016c5ce43e387ca0f8c2728b91079d1726242818081bf0a8c13281e70751003e00780090142037a0c4c189068517162e085ac802f0f941f180168b830ccc19c802f0ef516de5b183cc8b4f10f452543578aa20d5a2ccc08b15e5165656083cc8b27015458a458d84ca1a62282c52507ae1412029ca6100a516164bf89e901e226c2225c995125e03bc4df41f383e602dc350420184c6112a06ec0dd0401160e199802f067112be2a984ae8ab30db437b4483891e120c19c44178ab2105a2bec38b079a019455f40cb8986032a29cc5630b49134e29c84d30df10c2e07f85848487090c185456b817202dc368437586ea0db4379456586720cd422e82ee818b15ac06285650e9115ae0628251049a1cf22b2c24f0e6d13961f28b4a89a71c2429e86d2818b092c06244b389ca134c22441db830e076c0d544ab895612cc2244099857e02622aec39107a1150e222843d0ac5105e17184168a670e44299453b80b62d1a29bc18703be06aa296c52d0e12172c382452d8b8a170438145198e161704386450d8e1a1714383450b8dd61724386406180c20042281c2c704be14b227ec00d000a032227dc1e7029d13ae155865285b313d416c44e38922161a0cfc4411655066e0cd819f0521133e58d80e4817702ec26744d783c2035e12c864104ea035a0f5c2a303d61902250c2a30941101e203853d053504fe12f813e86570ae4195444b8972112c2d544cf8b4e16ea251c2a1008512860f58654893f119c173406d8aaa01b224ec5730ade112206fc42b01be046224bc6a70b5512562138abe832710441c5854f0326153414444938b6a28da23fc301060610f400282ea88db0bac0d0446b80ca0c121d9c411086a0fb42a68795135a0eca232c48f0435116e0b9817106750e5e1cb8434889b2e7c21b42f988260be21d0c42b17390e7e1cf83db0741026604c8118889707a4097832286570a8c0214229837e0cac1144439899e1122062c24504921d0a018c0310d0203121fdc34f0df50fde23084c3089108b62c7822c809f) (ReplayFast.packedGroup 6 0x9c019450d82da2a22281c50305c908261048928874b280c497831114190e5e28689ec8003163c000431f863e0e5a171c4ff074a10f4171800b06090e5e4cf80ef138106fe47683fe8167034c2118397016e093c05981bf04da17e42c5863a847329f45728238824b049438c43498e2e1734389407b80f60ffa171c43f05c60d0a0d8c577036105660338b0502b1095e12b85550d250abe1c082ae829310340a48b9306910d2e1a583a48a1b249418889ea8a1727c44f5830f13d9140e1398af4837b09640a381bc87030e0400744f58bc6286a1ddc97512be0eec4b54205840a266a212c5ad0dea10940d044e192d225ac187897089ab25a418e831112e2295c4b544cf92a602f64a6830f129d025e04b80bc8993287c1878a0a80c310441c58b9d00c20ffa24ec13700a101361c0804c864f05b43bb84ce830b1bdc35e86cb030a1c32100c5ad0b5612242924029805212841004271864e11dc260848904e10d260418348891314a42444499942628641868a088763109c1d88b9c89071744500431d863a1bc21b9c3730de10dae1b586f086370c6c378431986321bc218bc3170de10c5618a86f086270c4c378431186221bc2187c30f0de10c3618686f085ef0bdc37842f585ea1bc218fc31f0de1101e24c86f087b70f6c507414b83c6052a1bec1e3080d063e1be818e84df097c13740bd817a003a22ec54f001d116e596877f054d109622e84fe853b003414e441982da157a1d8c411084e12541c5878f091e0ec4182800508310dd62128374882b2afc1c585b687b302dc068818907b21e821e6c56f0ab900961e6802507b727041dd8a1e879b283c012c51700490ef60c382a3056e0a42179c2f30e0d038e1e683fe806b02a425e803504ca185c281876a806b0ef4071833707860dec01a40e3815229f403285ab04b6046c07143bd8b5a096c130833b818e0b6420883da85e713d436542e18606246c0068005027b030c079c2e101e604f2170c2e10279068e1de80d303450a9e153833b0de1050e596814281e703c407989128577105400741ff8576145c0ff42bb936a14244d941c385e61bc20dec2bb038607140c68b69037911560e0843784ee0b92217c0b701721c72214c429001d10b6386870b0b861baa201c37f001d0f7608d800e87870ce420186f0878301944e543b38ece1bc2169c2d30de101e61e183dd0781018603c8060875f099c0bd43a181c20b541d084650d710e5e05b83f4871f16b40b4821684df079c0978770833f03e41ee84550bf1065e116819f0b0d041e083826f032d077e1c7858b03bd0e3e50e859114410d961b2858b0b2e269a1b2c9a50b2226a213cc0a10a7103de05c80f7086d04de1f28b3082470c04222844306c90286007842f026e003c26e854f082a12e428684db04f202840c983b3075e2e2c291838d071e138c09183b50c5e030c015817c8247048c3594279801e10541cb40a1801e153c2b5800f0a1a132426a84db0972169424e827905ce1ccc050838109060b1213cc137001e143426a84c90a9e142c25c85a5093a031c13c84150b7a0a4c120842d0702116c193442d973210b427087a50eb51436007854f0a9a031c26e811d0852029c047856b03f224fa1b2c303001600341b2450b8972142c2d58a610ae61582285c50b026e003c2a784dd097216ac53085ad09c6148c0e4450b8a16003a09bc4b9026d09e6286800e826f13542648279026d13ee27d82968a1b147c285c415086a10a4217811c89c31d2c06a86fe89a70bac3d882e88833174c2338abd07460cfc1754407857e052a129c2a104a504160828a2f080d01ee03d829083e718f40f941bd850a06f2201c71b0806106449641ff8a222722072c53303fe0392236c5b5026900e601c846c89631c1c24bc6eb0b8e1c3223ec47d0e1500e60d080390f1d121e05b8744885b2644216899e88fb1c1c2e686ea8877245c28489148873144428b89a2800311f4000442d861e262a210c4f3018e15ac2698984883f26f44fc80f31259037607080dc8837138421c4419862624c2201c31f0bcd0fde4ee89e7077626ba10acb6d042a2e9a1fac24f0d8d0e4e131850281930e2c1c980c883af011c00c85450716109c20a85b507fe0d341fb857b03ae0bec1c140bd882a02f21f9c2630b550f3e1bd8366872b0784365422d887a16ca09ec13d136d088e0f0800282870c0409585c88003088c293822d0ada00043468629153904de12e85aa826b050c09b8134837f093c0df4371941a246c4df4095879e2c841e84087884a0252042c087010a163c363422f852a08bc21d4227882a089a16bc301173212142d542a78a560a9c50b831b14090a9e18f876c8437086c153400f801e1c020efc597143d050e3b287550b8e1d8209bc5c30b7e1d4a09ac7570b9a1d8a092c5c70e29044e0f082590c69003e0a186d7085a003c09240bb890e08ea007c0bb02261ad4152800f04061bf4201856b026e0e541f0841b0c0616f4331853501220e7437f83dd0ae604d451f82d68227003c28640bb8832003e258850b01761bfc007851904ca12e424b40bb826e1464201870d05320e540ef81130c121b8434d825b017612dc1b843898a8e1c2a1b8c3710de10db602b80e483bf107c09a410d83be28d2085c29f0b5e034c1c480b9086e0efc2ff860b0cce1084085810c8227)) (q (ReplayFast.packedGroup 6 0x4ce09b831506b2021c0bb82b300a20174119802b03ca05bc4ea8177032a0aec08e82d101c204cc102873904921cfa119c05d00a20c54015835903ca021c0b789d502ee0acc11981950576047416880e10266081439d82490e810aae00e804708fd007653d82e7035e0ba421e801d078508ce1698a0281d70dac37b4009836e1bfc0f282ab062a021c0bb816f02ea0acc4ea8359032a0f9415d83e300ba166402b8b1905a201cc0758205001208cc16782a30d9e25421acc1e506b10aae0f282ab078606bc1acc1c709c90aae0238a7a836f070c5064037862a0aac25c8153032a10a40f2851d0bb61bfc1af8037036e2832155c15306b20fbc0ca4037868a0c5417b817505560da4186831502ee058c0b782b313c227540138457006e286c54e86210cd2297c16d8b4f02520e644a88ac9132900de2c08afd043e00dc24c436985ea0c3418a84f5137e2bf424c817702c605bc15989e113aa145c578435f862a28040a9819507de10a413085db14060d7c4b44315874a0c54495830d12590c46188893286370d3c1c14315874a0c5418d8a00840f27f418789f6840b081c102436787ce065219ec99113160c3c4cf433b83ca065219bc9bd01e2264217cc1e505f1037e0f2810500be037a196c38b00910bf60bf818303c6292217cc15303290bc60e189f8856727e44fd830d13ed0aae4f689ef061a27aa043c087140628041898a04810f021c506830f142d021e1868319141d003e043800e8517146400742858f36003a13ec49d001d0136026800e84e309c4007405180a2003a024c049001d0186030800e806b00d400742778762003a137c3f1001d0986521800e84af2e8c007422b85f2003a09bc137001d08a6269800e807300e4007422785fa003a0c9c193001d075e0eb800e844b0f3c007421d86ce003a10dc227001d086624a800e842f0bc400741a18342003a00cc019001d08563d9800e814f029c0074201974a003a0fec369001d07c6347800e83d7291c00741e5884e003a0e3c411001d06c61bd800e832b10d4007418b8866003a0b0c431001d054e209800e82a327ac18e8924808f011c007414b890a086a02ec05d001d05260e081c714622a3a098c5b50859049e18789bc824b016c4e54121824a1c4a08fc3370765046e2aa85d4820b116425f41018ae207f205dc1c3137902d623182a68123060c0be859f0b29021e1558ba3044a14a42ae407980be02ec25f405f88b228ca018c56108360e0a014c25b054215540fa838f00fd004e02f825b00261ad437b840d0e1a0a7c01486ff0d26095c29a86d70bc216ea014c6f70052004c35a800f00be1c3408d86a904b6103421180d309de077436582b302620efc1bc86d6802700c43708013001e1bdc03c80190a6a021c37f86fd01221b5a043c6f70026096c03c85770b561bf400780190a7e004c2b580c700521c1c37b80870956134404486bc80f301e437e40138dee0a84130845d00be1954009870c81630a8432a82b5036205742b44013856a0a8414f81cb03ea103437e81010c121a6c2dd85351752085c0938bef0026065435e405f80621b82014c031001e1bdc0f6805f0162098401480b500fe023c10e87590dba0b4c4a640b180be028401886f70ad602c408286dd0d9a1b7c169853d073e1994304862a820b017c25080a10946129a058c05f014200c425b80b104b6128425185ac81631b7436681050dbd017e00781ed014200c4208805f05e20e0425b83ed07ae1cb425086e080bf003c02f811b00621bdc25385510162047c351833d06d612840a4869e823f07b403d84b9023d02c6050825b06ea1a8a018c3dd00621aa202fc2610aaa13da018c00f00be00c437b840d056201ec02381370dfe1e1436b841103da09842aa80b50e5e1dc202fc00f00621ad4208870707ba1bdc05882a104c215542d685a90d52017c0d08047065a109202fc5670dee1bfc02f870c81631aa40078411043e103415880d10dae1e140f982290dfe14d42b386f506761252018c6fd001e046c01840798dae12443864031817201e413082a10732087c00786f7085600c40148043011e09f405a821505a602c41ef893c816317ec05840b583da09842578270816312e40f68af70656054c0a88bbd08a500c603c845d08561b2c13082a107321bdc38380af04de079c09785530062062a057c1210d79021e1cc86fb01030b4c4c540798dae1aa406883a880bf0a7c06a82b108460a041df860d0c1e02bc05a80b10c021a5432185dd00be102c0408535043207c41158079010e18fa09fc5fb15ed047e1eb820081871734383407d8b7e1c1a03dc07d023e0dfc084813f011e07ac28f81ed037a14ac08f8433086204fc1bf808f00fa147c0f68109070210dc03580c3172a0714145807a8187027c539861d018624fc077894080f72b0415b81ed172a0a1413b828d00f607940b083b30df6118c1c6814a886f0adc28f81ed02120e0429984010bd62e540af84368a67047c09f837f011e01f4486452b823e04fc1bf807d0856023c08481eb814624e408481b2827f047c295853303d6148409f453386fe0e042cc452b854607b4299407d83da01f429582a30a6717940f5c4dd03d60dd636b870d06ea1b82295c11f06fe07e228cc0570a31149e5608a630765038e095815880f701ec0714519882201cc27280e88a2f) (q (ReplayFast.packedGroup 6 0x9e2084c00714ae0edc5b183748143005c00380a081fb1dfc5968b991652246c225831f045d03760038137002e173c36a40d5805e2e9a060c017000e116c050c4b9010d02562fd825a81231174063408b87ba039a041c2f3056501ee13f852c80bb05841ee8007173a24cc37f891d034606f426340398706001e290807b0702100c003806b01fa020c02e808b0072098c1f987590481022e035803904c616ac3ac8573023e2c141b54039818e15ac4cf8317063a200c4c8803913150176041807b03160e04201800700d603f4045838b06de0304131805d0dea0a2414e809480bb01ec041808b06de0e0420180fd0852001c03580c10142098c1c585410aa2167c2be86b900ba045408b80dd060a0df406a8091033a1cc206ac403039607a40c240c1871629842d585ad0ae60eb40a082fd099a014417382768117020c1c08403000e01ac04585ab17320eb408f84ff05fa03ca045c08304ba020c03d8007085203f420183810dfe098c04580d50dc1022e045847f018203a416c835705d606a41d18320818326f418b89c0811701ac08f891b13760c744e0408380f60f741c0800700d610a4041811f01160304110891b085a04642ab82bd04ce0b82060c08b0702001c0358083023e2b0403d83dd03420cb421683a109ba08442fe408b8702001c0358083023e2b0403d83dd080604c40c5842901fa048c21684dd018201940708305088a022c154852304ce0f52060c07b07ba0e042018007026201ac041811f031610a407e8123085a030456083d10722022c154823f018e099c079408b8702100c003807b07ba01ac041818b023e10b456085bd0ac2148c135820f011503060c5807b085203f41c083c9160a119424780cb04e60462041c381000e01ec1ee8403026203f401c8a630dee141c21684dd011e1af4041894312a62dc44a7408b8306149c0c040078a461484060808b00f610a407e84030702047c496893108e6141c56a86fb1262298c48f8451124a1e0c4868b770daa297c003867b1772126c1d1859712690306045828101820e0420185990dd60e0420181090a3e14842f7850b0586081c0af810d0b2606e4365410994c605ac0b7850b0586081a060c08b0a420e0420185990bde07e4267408b831601ec21480fd08060e04560808b0b320edc58e8b2d04922e4429d8443000e00b41a180c107fe0f1c0e6827304fe0d8408441cd87022cb403d8429080614ec0038b1d08860d0c07e8599005a0edc19480c107fe0f1c5c88249158204642c9810d02131cc405084030a0e04240fc89530b22255a084c6bb0626250a060c4030b6a09ec14683610e61022e1c08ac10806022c53181cd02f9022e290838102a22b04140807b0212100c2838923126224ac23a844f0116030408a8465123a24dc2c8804e818324c4491847500f6141c48882d515d6140433c849b0b1203042cb8267041e24d2045cac1124608841818911011617d4486428187ba01ea093c58107b6120c26381268177015c05d42718ca21af212dca51012909261ac81ae80f7047403d86a884870a9c15583c284832e6408f422f9582246c499891f124624c448e893708a2142402741bb888a11ac1e6418f96c60f3418040bf8716037c05f4043858a0d5414b4017802e010c0f6825b08ee1184138404380860e0406cc319044d010e00b84b70702097423b85ab0cde15d408e8429014e13ea00bc6e101421c34021801704de004c1cd853508ee1bac1c08043008e1bf412182630dad010e06c818f0b96010c37540d985821bfc0c784b70702047421480a7044e0364120868b091e17120c7c4b701420e042d58241031e10a41ee82270dfe06ec06cc6e1052a036437e41bb8db21ba4372829f01b1063e00b80a10dfe1c3437086a905020d44306401781421c340c782c7070210a40ca822707ba1bac37086fd052a0ab412482b9048608bc37f86d7039606ec15784d9099a083400b42c7823a137c009418f83f209bc053818f08520474021c1ed04e20b1c1658042863310a408e41f18b060ccc23181f0862725344a989451282255c22b804e85ff07a4278409583ca0252142c32d050a2c6408f42fd897216ac53e811f14c605fc0c181e3161d0b9e5de82fc809f11c424d8a91009d0b8e2148118838b05d40b1840103890486069812083ef031c54b82a103ed0306498859b124d02fe15381b105ce047c19680bf03420e2c0e381e5069a03020acc1ef0c360542060c3ff0b6a156414e8304817f06842a4838b038e28ac05f8417018207940d8840309ca037c08f8ac105c60b9c1ff85b9028211b41ee852f05fe0564528821885cf1e04476831d11610b8e19f834108920bfc0084133862604ca0fdc4f901ce07ec3184229870a121c0e9842e83a316fc386403988fe07941718229000e001418281d1087a0b9c1d1803885c70b8c2eb4313871a0c4c18c8986871b264c186898c86ff132450a437b84ca16aa055c38b01550de64b4896b061a25b21bac5fb08950dae07985fb06090da61cb8b630db50d7e1688b630a2224cc4e180ef81de2682188c0f50a221b8a082c43d096a0412174c51114aa0aca168c511056728441888a06826704cc4cb4207840e27e20a8c15113e108ce4de89bb061e2702099c98f061e2622086c53704e60432004c0eb062a00240db86ff02660816039805704f9) (ReplayFast.packedGroup 6 0x1aa40f283190dfe034c28380e70dc2144428d808508561b5c03b82450e1609944db40858852028c05281b302c225ba040c1b1020501e621480a30366259a03ac1e500e3001416b406f800e0872033c0e70b02271a017c017014200bc060403d814e090a017c00514f6127c2d6401d85ba0422006c007154e147405a4005803a001400683c3010e099401e825d01b200bc17685d3064100f600e8005001a0f0c043802f04090036002801d001a00f40af8171003a0014132826304ba04740038429057e019c17181c105162c645448187005e142c114833c80cf026c58b8af7005e0cf400582850ad500f603385930079019e002801d001a1b2c0b8815f0f3206e201ec005003a00360038383069e047a002c01d007a019c0038265000a00341c18007165a056427384b0801b019c1a7803900cd001601e826500ce246c181800d000a058404c811c80cf01bc01e801d00ce0a9c1818005174e01c45cc85a50a9a09942584071807a0c042228b991652007403382a70b1212942d28165165e03f2037c01d0486019e596803d84c600f4033806f064a0d6402d8af304c22bdc37b856b01021bf2037c03d003a090c01e82f880cf07941b3803d83ca001c1c181bb04c6099400e803d02e20d645c88b1d00b60ca457b85a5087a158c2738067045210e438340678ad625fa01ec00704ca007401e84c300ca0f1c182843d00ce064c258406784ca0794003838302a617c40dd82630926158a01ec01d000e0e0c0f28265023a098c03385a5051e0f4410c83a700e202640028a6b00de0d3c01e815104521c1c0ff851101de10ea01ec16506a600f2038cac1000e099400e806f02b207bc10a817c80df00742d28007070607940dd826309ce1b02033c0070706054c13285f108ca0d341e4811d050611e200ec4b904ca1c1c00e81e500de0e0c1a7806680df0874258401d84ca04740bb84b90efe1c1c2568173085200741c1834f05d20e5a00ec227032a0c540a9801c80cf05cc0bb82650a0e0794033869705a212140c7814b0966186a033c1e50b420e5c5b18a5707a200141b48263019101660f28153032a08ac02c81e50456141c033813f018e17ec07682b7014606cc11684d5121e0c14174406782a607940ca822b00ce01bc2c285ed056a15dc01285aa80df07941158067080201ec2838511007e2e540d9897280cf141c188803f946228e2012c2cf054a03b402c818b02c2001c08283dd02c612b401284e5163a1aac2b185a90aee17b41ee84010a0606cc019c033007d009611e802480bf0a0c1ae4059800e0c6a008c07100de004202ac42301a602e4204808504d201143d2858f03a9014605580508097120455840418096092c12780410dae07b403f86e08097012c027c24b0dc1012e02083dd0d520104383824f0dae194403f86bd02220e52022c44d0335010612886ea807f259c57b895d01e2257a019c0570057257c4b380f112b9009e0b1815707f20dec2bb84e8804b002c012869d0a1a10040e286ff0016017c0984025804a002c0b1817702ea143401386ff08020eec28181b2804f002c012859d00560064013819680570094005817702de05d403d82a303ba06ac1a3859906a606cc1bc40278016058c0bb81750a1a08dc32080258a1a002c22c816302de05dc37f802500f208ec11b80270b3a095c0904027843e01e411d89bd137626dc4d589af0b3a009c56780331389009637f800b02c605bc0ba80e7004a26f44dd89b1135626bc18682f508ae26fc015862114be2d3c020894103220d4c046402b827605e40d68246804b131c37f400b80161bfa010c4c1022d002e08f80250a1a008419e8233001603c4103825904ca049a005c087023e0094286823300420cf400581cb000e034c263802b03010096010833d010e002c08f8021007e069c022811f046603c4103815f0396162413180250b3e0ed42b5402584660dfc1ed848307ee0094227804e808b021c1ee800708f900fe1ee81cb000e11f4015c11f04ba081c2d580f1046602ec11a832a8043047c0438af70bf60a74003855700420e4c09a40218016047c57b80590dfe2c640e583dd00ce097c0bd812f177a16b4093400b810e142c08f86ff0046059c08f8af700b22c640b8820700960084005897906c60c3c4ee4021937a0c3c4dd400b823e05c41038b1900962bdc005802b0042011405e40218c4e047c57b805509c200fc03a81c31402008406785d88097047c57b805509c2016401f89d7141e28144e089e308ae009c32486210c4e19a452f8041025a064410184fd07320b6c1a2808d019e133c03a85d880471bfc08f850b02e2059c0ad8207033206142868a89022a03a4270821f0046262c18789908047008c50089d313ba04a423a804b050d008e187847305ee27444ed80230289066608f8a0f13ae28144cf89e3025203c430a89c10a022a24567821f01d106160c2830f066d06164dd80f1131506061a4871482d7070c37f414d83620be20a0cb6d165e07da098c1b307750496003814c8247118c1064119866a0c5206ec4b90232071c06e80c0823306bc0438689047a0fcc2a185a4822f1184244410d8366135448840f981f209b41054109800e054c05384df06760fbc0f58777033212ec19981250299028600b800703ca011c137801d01d602840dd810904862c745c8843d07e6)))) (q (q (ReplayFast.packedGroup 6 0xc9c13a823500c6123407284cb004e00ac2d88041129100ae00a80090116194412c8001097607b403f864107ba05b410b80170d8a060c0358293019a03dc3ae4027802a000410b84bb002e1aec2b58364803f005c2164009802a009c0038195003e000425d8009003a00a4091848b052d00a600084bb000e07c2004c015000e087400b8008804f00542228007032a000400f84bb004d007e000814d009a007c014844105fe00540038001026e0f4401485310af20cec1f583e904fa0bec026814d0976005c00e8025088e0ef408e82bf05c6073c0ce8b3b075d00a600a8001000e09f417d813707a2013425d80170afe00a401284d7085900a600b8001009a002200fc001009a12ec00b801f001307b42164001802a001c11386fd005600a40008007006e0022015c02b005200042548399000e295c58e8b6301d617ec37b82d3041100ae00a80a6805300540008399014e29ea000c399005203541cc8029027e001c00080eb01722652000c3990052005c26d84df005e2c7402d8b9115822cb4245855b00e6049401683b9073200a409f806b000e00ac05c872113aa266c4bd899d000203ea017c00700520e6409f80b9026500ae00b80eb09b610b2014c015000e00f2013c1c70085009600385048047002c0fe4021800e0ff200fc00707ad00760038524802f00540538016803700540374017802a001c113802e8027093c1fa80d304d203e2005c26500160f7400980150146089c0d980070045004e1ee8021002629cc30e809f002e1004215813c802f005411181dd0016008451f84bd05be0784215852900be072403084e2802700540ee800b044e001c35a803f0039002e010800b002e004c530801b003e0adc0f0842b00f6053c029861d087e052200fc01f0036002c00b802107ba11ec011c0a505e625ca00dc01b07ba008c051801f0055008e00982b703c210ac0a78030803f0f740d9401b802616ac2d6800b0042031c109842b0646079c00a80290456005c2774013897a002e00584b9002604fc06385fb02820a841ee802114a212b4172801b0dfe0c1c0e1841e803712b4182802114a2014404e810c8027002c25a8021003e0f7455c82ed002600840118b6303c2029404140138042006c00f800b00460f7404584b515720bb437180130e0e01641af81dd0095008e02b83dd0be5007e00a801f032a054c009401f801603cc0ba83dd004a0adc1a381b3006603ca00dc00b003216742c68015003214fc011400b802a16ac00d821d07f6002c10d83e1003d002e2b9848f0015007e00a80210b5a00d400d82a505ca08741fd80290a96117415d85b50b56007c276868b0196131418586c3004e0b24148856b0ffd009e2d585ad0d6207241e48027023d00d600a80a7005d00c653086c10b59006e2d585ad00420f7401880e71732002c597801b01e500c601083dd14c216ac2d6803108022e4400d83dd09c21b0421581b2806300c40798095165e0f1408f403195720f2c2e9811e8043005401085770b5628fc20a8015004215dc2d58a3f016212d42d4803102ba1adc2b181bb0d5500c600a80210aee16ac51f80b1096a16342d482b50202158c011c0310439008600a83dd0042008c11580a7006a100408980a5007500d600a83dd0042008c053803503c20294051803b836625cc0d1895e806b00541ee802101e6008c1158153032a029c03f86b100be035c0a1829d018e0d2c05280a30366135402e4023802a0f7401082b5006a008c003821d03da005c11384b901ba2cfc37d812b076500d6328808e8047194401184ef00531ad40484023802a0f7401080f309de006410e845d0d6e152c56d817503f224fc24389530a122552010c021005212f40114021802a00d4014822b002e00841b6832f0662194451f82df01fe02b4352804909de16d415d82a501960eaa01ac015005208ac113803500ae28fc25e82df149a170201ac015043a089c014822b002e05b42b280650b4e0c22014c01502da0ad40fd850d005200d411382ed023100d600383dd0042143401d803503c2051c2814035814a0bcc07a402382da008c01a85ab046a05fa014c2b5096a16b42d58467046200a201ac03508be11a42d640358ca204e2011c02102da00540fa82a10a2601b403f82b5004608ac17784bd005308e408f40238396094c07182ed02d2008a010c16d083200a4049401d8c9e07842d14015802a079418c84290dfe1aa438380d3000e07b400e816b06e203ac26d870d053e00d438584a709720764010837a806b0c6421486a903ca1bfc02080b30dae097c2158078803b0054383831903da10a435481e50dfe034c00b870b00aa1bf400e86f7081a062436b807f0712019a00ac1e50dfe058403b870b002a0dcc03a81b6802b0c640f284290d521bfc0698161010a00ec03b870b083a00d404086fd081202e40858801132a2574386835b003214d400a4085937e143c28a89c3036a270203bc31900ee0b3421486a903ca1bfc06980550dfa021402089b6810b0794214816d010a1b5c2af824f016e260a042c55703a1020618c86b50e1a0fb4009829f081e020408d85d50c121b5c29a869b053501de03b84290d52079418c86ff01a626c40b680e700fe1b5c2af80b712fd01de18c807704e20c6403b82b5039610a435481e502221b2c06b8259028e00ec22a40778852) (ReplayFast.packedGroup 4 0x934178401b8002155c25840118002004400a800d0036117411280050dae031c2b5824d1305006e000801a803b0b04258401b801a005e160847c801b00343754013800200463838497001b002c3858001001a053438384070016004438685b509ce006435e853500261bf405c840902aa180c331839d070e000400a8153032a037c1a681be802700040058359008e0d3c05f4011800201f2006c0010e0e1bfc1ee86a903a2002602a86fd0032155c29a86d7016e004a003c0150455000600d800103c6008400380970856007a003c0150002002410b84bb002e001c008800d01ce013419d84f300520f2c0ef870a801b00540008011001a085c00b83dd018a099c00e8025002a005c00883dd04ce0314000821709b61082012c08f0ad607e449d401d802e13742164011803600040f184bb003a00240038025023a045407080db00d20f040c680110671009600d81470002078c25d82590ca20f52006c0150002085c0638015001202a400082171592006c0f18021097600740ed8097004a09541bb814d0ed60032012c015001202a400d81e30002085c25d80930ed611ba00dc017004a006c2164025800212ec00381ed004e0cec01482fb0049009e00a800103da12ec09283dd0036002410b8017011605b412c807f0ca2190457c84f307aa)) (q (ReplayFast.packedGroup 3 0xf6436b85570dfa02e40cf810e801b0004005807d0e15001e00386ea8017001c00586ea800f0004383800d0022001c275801303a61af2009c0050022003400380130dee093427581070d79001e00386fc80270004006801109d6117400286f70e0e022435640118002005a003c2c1023a001c37f8001001a001437b8707052a022402280110d79001e0008015000a003400386f70e0e004c070870b011208741e986bd00720bec10d40138002001437b8405001a0b0438386e108fa117404486d70d7a07cc008c53504010036000801c800f000406140058002004400682c10026001c23e801b0326001436b86ff00e2) (q (ReplayFast.packedGroup 2 0x1b5c127800f0dfa075c0238003034a0b343cf865103f1003e0008015000a001c00986d70532002c385824f001a1c341ee86a900121bfc00c83990f4a008c13580cd001d004e0008007000a1bdc008870700fe194405783948023001c006870d07ba1aa400c853500161c2c00286f70dc2013c15880d1081a) (ReplayFast.packedGroup 0 0x20044003800d0e1a0f74354800b0e16001400486ff0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18631 : (runProg 6 (evenMask 217) (s18631,get4 s18631 0) p18631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h44 h63 h64 h72 h76 h78 h80 h84 h103 h108 h118 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4045 u8 8) u63 63) u72 72) u127 127)
  have u81 := (R (R (R (R Z4046 u8 8) u63 63) u72 72) u127 127)
  have u33 := (R (R (R (R Z4047 u8 8) u63 63) u72 72) u127 127)
  have u97 := (R (R (R (R Z4048 u8 8) u63 63) u72 72) u127 127)
  have u14 := (R (R (R (R (R Z4767 u8 8) u63 63) u72 72) u78 78) u127 127)
  have u39 := (R (R (R (R (R Z4882 u8 8) u63 63) u72 72) u103 103) u127 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s18631 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6207 u44 44) u108 108),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1304 u81 81),(R (R Z7734 u44 44) u108 108),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u45 Z2331 45),Z3452⟩,⟨⟨(R u14 Z256 14),(R (R Z6466 u44 44) u108 108),(R u14 Z256 14),(R u14 Z256 14)⟩,(R u93 Z1491 93),(R u113 Z2602 113),Z3800⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6666,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R (R Z1812 u97 97) u103 103),(R (R Z2837 u103 103) u127 127),(R (R (R (R Z4897 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R u84 Z1040 84),Z7240,(R u84 Z1040 84),(R u84 Z1040 84)⟩,Z2073,(R Z3048 u127 127),(R (R Z6002 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6258,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1368,(R (R Z7830 u44 44) u108 108),Z1368,Z1368⟩,(R u45 (R u39 Z2393 39) 45),Z3500⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z6508 u44 44) u108 108),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R u93 Z1527 93),(R Z2653 u20 20),(R (R Z4770 u8 8) u72 72)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z6809,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,Z1845,(R u118 Z2878 118),Z5462⟩,⟨⟨Z1133,(R (R Z7274 u44 44) u108 108),Z1133,Z1133⟩,(R Z2162 u44 44),Z3087,Z6062⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6368,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1413,(R u113 Z2508 113),Z3572⟩,⟨⟨Z505,Z6564,Z505,Z505⟩,Z1606,(R u118 (R u113 Z2708 113) 118),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R (R Z6925 u44 44) u108 108),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,(R u109 Z1906 109),Z2975,Z5601⟩,⟨⟨Z1195,(R (R Z7377 u44 44) u108 108),Z1195,Z1195⟩,(R Z2213 u44 44),(R u64 Z3276 64),Z6106⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6426,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1452,(R u118 (R u113 Z2553 113) 118),Z3708⟩,⟨⟨Z557,Z6614,Z557,Z557⟩,Z1751,(R u118 Z2777 118),(R (R (R (R Z4848 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R u84 Z1024 84),(R (R Z7088 u44 44) u108 108),(R u84 Z1024 84),(R u84 Z1024 84)⟩,(R u39 Z1987 39),Z2996,(R (R Z5870 u63 63) u127 127)⟩,⟨⟨(R u84 Z1232 84),(R (R Z7605 u44 44) u108 108),(R u84 Z1232 84),(R u84 Z1232 84)⟩,(R u45 (R Z2312 u13 13) 45),Z3337,Z6154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6220,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1327,(R (R Z7751 u44 44) u108 108),Z1327,Z1327⟩,(R u45 (R u14 Z2336 14) 45),Z3458⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z6478,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,(R u93 Z1495 93),(R u113 Z2612 113),Z3854⟩,⟨⟨Z724,Z6696,Z724,Z724⟩,(R (R Z1817 u97 97) u103 103),(R u64 Z2845 64),(R (R Z4901 u8 8) u72 72)⟩,⟨⟨(R u93 Z1076 93),Z7249,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u45 Z2084 45),Z3052,Z6014⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6268 u44 44) u108 108),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1383,(R u109 Z2412 109),Z3506⟩,⟨⟨(R u65 Z434 65),Z6528,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1533 93),(R u84 Z2661 84),(R (R (R (R Z4783 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z6840,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,Z1851,(R u113 Z2921 113),Z5526⟩,⟨⟨(R u118 Z1140 118),Z7290,(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z2179,(R (R Z3101 u108 108) u128 128),Z6070⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6390,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u12 Z1419 12),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3613⟩,⟨⟨(R Z509 u76 76),(R (R Z6576 u44 44) u108 108),(R Z509 u76 76),(R Z509 u76 76)⟩,(R u80 Z1640 80),(R u118 Z2762 118),(R (R Z4822 u8 8) u72 72)⟩,⟨⟨(R u84 Z968 84),Z6989,(R u84 Z968 84),(R u84 Z968 84)⟩,(R Z1948 u54 54),Z2982,Z5660⟩,⟨⟨Z1199,Z7384,Z1199,Z1199⟩,Z2232,(R u64 Z3280 64),Z6122⟩⟩,⟨⟨⟨Z139,Z6438,Z139,Z139⟩,(R u29 Z1468 29),(R u113 Z2557 113),Z3719⟩,⟨⟨(R Z562 u76 76),Z6622,(R Z562 u76 76),(R Z562 u76 76)⟩,(R Z1760 u97 97),(R u118 Z2781 118),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨(R u84 Z1028 84),(R (R Z7130 u44 44) u108 108),(R u84 Z1028 84),(R u84 Z1028 84)⟩,Z2030,Z3009,Z5939⟩,⟨⟨(R u84 Z1240 84),(R (R Z7636 u44 44) u108 108),(R u84 Z1240 84),(R u84 Z1240 84)⟩,(R u109 Z2316 109),Z3353,Z6164⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6238,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1349,(R (R Z7778 u44 44) u108 108),Z1349,Z1349⟩,(R u109 Z2356 109),Z3464⟩,⟨⟨(R Z298 u78 78),Z6486,(R Z298 u78 78),(R Z298 u78 78)⟩,(R u93 Z1499 93),(R u113 Z2616 113),Z3866⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z6741 u44 44) u108 108),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,Z1822,(R u64 Z2849 64),(R (R Z5257 u63 63) u127 127)⟩,⟨⟨Z1095,(R (R Z7258 u44 44) u108 108),Z1095,Z1095⟩,(R u109 Z2121 109),(R u64 Z3057 64),Z6032⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6280,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1402,(R u80 Z2470 80),Z3542⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R (R Z6542 u44 44) u108 108),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,(R u29 Z1565 29),Z2666,(R (R Z4802 u8 8) u72 72)⟩,⟨⟨(R u84 Z921 84),(R (R Z6863 u44 44) u108 108),(R u84 Z921 84),(R u84 Z921 84)⟩,Z1863,(R u113 Z2934 113),(R (R Z5550 u63 63) u127 127)⟩,⟨⟨Z1155,(R (R Z7336 u44 44) u108 108),Z1155,Z1155⟩,(R Z2184 u108 108),(R u45 (R u29 Z3124 29) 45),Z6078⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6410,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u12 Z1432 12),(R u49 Z2526 49),Z3633⟩,⟨⟨(R u12 Z518 12),Z6588,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1712,(R u118 Z2769 118),(R (R Z4831 u8 8) u72 72)⟩,⟨⟨(R Z988 u81 81),(R (R Z7009 u44 44) u108 108),(R Z988 u81 81),(R Z988 u81 81)⟩,Z1963,Z2986,(R (R Z5706 u63 63) u127 127)⟩,⟨⟨Z1210,(R (R Z7524 u44 44) u108 108),Z1210,Z1210⟩,(R Z2238 u108 108),Z3317,Z6132⟩⟩,⟨⟨⟨(R u84 Z183 84),Z6450,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u29 (R Z1483 u13 13) 29),(R u49 Z2577 49),Z3756⟩,⟨⟨(R u12 Z568 12),(R (R Z6638 u44 44) u108 108),(R u12 Z568 12),(R u12 Z568 12)⟩,Z1765,(R u118 Z2785 118),(R (R (R (R Z4867 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R u84 Z1032 84),(R (R Z7152 u44 44) u108 108),(R u84 Z1032 84),(R u84 Z1032 84)⟩,(R u39 Z2035 39),Z3029,Z5974⟩,⟨⟨Z1254,(R (R Z7667 u44 44) u108 108),Z1254,Z1254⟩,(R u109 Z2320 109),Z3375,Z6184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6248,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1356,(R (R Z7800 u44 44) u108 108),Z1356,Z1356⟩,(R u109 Z2361 109),Z3491⟩,⟨⟨Z340,Z6498,Z340,Z340⟩,(R u29 (R u14 Z1506 14) 29),Z2645,Z3878⟩,⟨⟨Z776,Z6766,Z776,Z776⟩,Z1830,Z2859,(R (R Z5312 u63 63) u127 127)⟩,⟨⟨(R Z1121 u54 54),Z7268,(R Z1121 u54 54),(R Z1121 u54 54)⟩,Z2136,Z3067,Z6046⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6354,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1408,(R u49 Z2492 49),Z3550⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z6556,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,(R u93 Z1582 93),(R u84 Z2672 84),(R (R Z4809 u8 8) u72 72)⟩,⟨⟨(R Z934 u81 81),(R (R Z6894 u44 44) u108 108),(R Z934 u81 81),(R Z934 u81 81)⟩,(R Z1869 u108 108),Z2959,Z5589⟩,⟨⟨Z1167,Z7354,Z1167,Z1167⟩,Z2189,(R u109 (R u93 Z3151 93) 109),Z6092⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6418,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u84 Z1444 84),(R u118 (R u113 Z2549 113) 118),Z3649⟩,⟨⟨Z531,Z6596,Z531,Z531⟩,(R Z1736 u33 33),(R u118 Z2773 118),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R u84 Z1019 84),Z7025,(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z1972,Z2992,Z5754⟩,⟨⟨(R (R Z1227 u8 8) u20 20),(R (R Z7571 u44 44) u108 108),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,(R u45 Z2297 45),Z3325,(R (R Z6142 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6458,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u93 Z1487 93),(R u49 Z2588 49),Z3793⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R Z6648 u44 44) u108 108),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,(R Z1789 u33 33),Z2820,(R (R Z4886 u8 8) u72 72)⟩,⟨⟨(R u84 Z1036 84),(R (R Z7208 u44 44) u108 108),(R u84 Z1036 84),(R u84 Z1036 84)⟩,Z2044,Z3041,Z5992⟩,⟨⟨(R u93 Z1287 93),(R (R Z7698 u44 44) u108 108),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2324 109),Z3433,Z6198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z6208 u44 44) u108 108),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1307,(R (R Z7741 u44 44) u108 108),Z1307,Z1307⟩,(R u45 (R u14 Z2333 14) 45),Z3454⟩,⟨⟨(R u14 Z267 14),(R (R Z6468 u44 44) u108 108),(R u14 Z267 14),(R u14 Z267 14)⟩,(R u93 Z1492 93),(R u113 Z2603 113),Z3823⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z6668,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,(R (R Z1813 u97 97) u103 103),(R (R Z2838 u103 103) u127 127),(R (R Z4898 u8 8) u72 72)⟩,⟨⟨(R u84 Z1041 84),(R (R Z7241 u44 44) u108 108),(R u84 Z1041 84),(R u84 Z1041 84)⟩,(R (R Z2079 u72 72) u103 103),Z3049,(R (R Z6004 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6260,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1369,(R u45 Z2395 45),Z3501⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z6512,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,(R u93 Z1528 93),(R Z2654 u20 20),(R (R Z4772 u8 8) u72 72)⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R (R Z6811 u44 44) u108 108),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,Z1847,(R u118 Z2882 118),(R (R Z5463 u63 63) u127 127)⟩,⟨⟨(R u118 Z1134 118),Z7279,(R u118 Z1134 118),(R u118 Z1134 118)⟩,Z2170,Z3093,Z6064⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6374 u44 44) u108 108),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1414,(R u113 Z2511 113),Z3575⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z6570,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,(R u64 Z1624 64),(R u118 (R u113 Z2713 113) 118),(R (R Z4816 u8 8) u72 72)⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z6952 u44 44) u108 108),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,(R (R Z1920 u97 97) u103 103),Z2976,Z5605⟩,⟨⟨Z1196,(R (R Z7379 u44 44) u108 108),Z1196,Z1196⟩,(R Z2214 u44 44),(R u64 Z3277 64),Z6114⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6428,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u84 Z1454 84),(R u118 (R u113 Z2554 113) 118),Z3710⟩,⟨⟨(R Z559 u76 76),Z6616,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1755,(R u118 Z2778 118),(R (R Z4849 u8 8) u72 72)⟩,⟨⟨(R u84 Z1025 84),(R (R Z7100 u44 44) u108 108),(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R u39 Z1990 39),Z2997,(R (R Z5871 u63 63) u127 127)⟩,⟨⟨(R u84 Z1234 84),(R (R Z7612 u44 44) u108 108),(R u84 Z1234 84),(R u84 Z1234 84)⟩,(R u109 Z2313 109),Z3341,Z6156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6222,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1330,(R (R Z7752 u44 44) u108 108),Z1330,Z1330⟩,(R u45 Z2337 45),Z3460⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z6480,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,(R u93 Z1496 93),(R u113 Z2613 113),Z3855⟩,⟨⟨Z741,Z6704,Z741,Z741⟩,Z1818,Z2846,(R (R (R (R Z4902 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R u93 Z1077 93),(R (R Z7250 u44 44) u108 108),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 Z2110 109),(R u64 Z3053 64),Z6016⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6270,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1386,(R u109 Z2421 109),Z3527⟩,⟨⟨(R u65 Z441 65),Z6534,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u93 Z1535 93),Z2662,(R (R Z4799 u8 8) u72 72)⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z6841 u44 44) u108 108),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,Z1854,(R u113 Z2927 113),(R (R Z5531 u63 63) u127 127)⟩,⟨⟨Z1142,(R (R Z7313 u44 44) u108 108),Z1142,Z1142⟩,Z2180,(R (R Z3103 u108 108) u128 128),Z6072⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6394,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u12 Z1423 12),Z2522,Z3615⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z6578,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,(R u80 Z1644 80),(R u118 Z2763 118),(R (R (R (R Z4825 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R u84 Z969 84),Z6990,(R u84 Z969 84),(R u84 Z969 84)⟩,Z1951,Z2983,(R (R Z5671 u63 63) u127 127)⟩,⟨⟨Z1201,(R (R Z7494 u44 44) u108 108),Z1201,Z1201⟩,Z2235,(R u64 Z3281 64),Z6126⟩⟩,⟨⟨⟨Z141,Z6440,Z141,Z141⟩,(R u29 Z1470 29),(R u113 Z2558 113),Z3733⟩,⟨⟨(R Z563 u76 76),Z6624,(R Z563 u76 76),(R Z563 u76 76)⟩,(R Z1761 u97 97),(R u118 Z2782 118),(R (R (R (R Z4858 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R u84 Z1029 84),(R (R Z7138 u44 44) u108 108),(R u84 Z1029 84),(R u84 Z1029 84)⟩,(R u39 Z2031 39),(R Z3021 u63 63),Z5954⟩,⟨⟨Z1242,(R (R Z7645 u44 44) u108 108),Z1242,Z1242⟩,(R u109 Z2317 109),Z3357,Z6172⟩⟩⟩,⟨⟨⟨⟨Z35,Z6242,Z35,Z35⟩,⟨Z1353,(R (R Z7779 u44 44) u108 108),Z1353,Z1353⟩,(R u109 Z2357 109),Z3465⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z6488,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,Z1500,(R u113 Z2617 113),Z3868⟩,⟨⟨(R Z750 u13 13),(R (R Z6757 u44 44) u108 108),(R Z750 u13 13),(R Z750 u13 13)⟩,Z1824,Z2850,(R (R Z5267 u63 63) u127 127)⟩,⟨⟨Z1107,Z7259,Z1107,Z1107⟩,(R u109 Z2122 109),(R u64 Z3059 64),Z6034⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6286,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1405,(R u80 Z2476 80),Z3545⟩,⟨⟨(R u14 Z466 14),(R (R Z6544 u44 44) u108 108),(R u14 Z466 14),(R u14 Z466 14)⟩,(R u29 Z1567 29),Z2668,(R (R Z4803 u8 8) u72 72)⟩,⟨⟨(R u84 Z923 84),(R (R Z6865 u44 44) u108 108),(R u84 Z923 84),(R u84 Z923 84)⟩,(R Z1865 u108 108),Z2942,Z5555⟩,⟨⟨Z1158,Z7337,Z1158,Z1158⟩,(R Z2185 u108 108),(R u45 (R u29 Z3125 29) 45),Z6086⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6412,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1440,(R u49 Z2530 49),Z3639⟩,⟨⟨(R u12 Z519 12),Z6590,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1723,(R u118 Z2770 118),(R (R Z4835 u8 8) u72 72)⟩,⟨⟨(R u84 Z1016 84),(R (R Z7016 u44 44) u108 108),(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R u118 Z1966 118),Z2987,(R (R Z5749 u63 63) u127 127)⟩,⟨⟨Z1216,(R (R Z7532 u44 44) u108 108),Z1216,Z1216⟩,(R Z2239 u108 108),Z3318,Z6134⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z6452,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,(R u93 Z1484 93),(R u49 Z2578 49),Z3759⟩,⟨⟨(R u12 Z573 12),(R (R Z6640 u44 44) u108 108),(R u12 Z573 12),(R u12 Z573 12)⟩,(R u39 Z1770 39),(R u118 Z2786 118),(R (R Z4872 u8 8) u72 72)⟩,⟨⟨(R u84 Z1033 84),(R (R Z7154 u44 44) u108 108),(R u84 Z1033 84),(R u84 Z1033 84)⟩,(R u39 Z2036 39),Z3033,Z5978⟩,⟨⟨(R u29 Z1255 29),(R (R Z7669 u44 44) u108 108),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2321 109),Z3382,Z6186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6252,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1357,(R (R Z7801 u44 44) u108 108),Z1357,Z1357⟩,(R u109 Z2363 109),Z3495⟩,⟨⟨Z343,Z6500,Z343,Z343⟩,(R u29 Z1507 29),(R Z2650 u20 20),Z3879⟩,⟨⟨(R u80 Z813 80),Z6770,(R u80 Z813 80),(R u80 Z813 80)⟩,Z1831,(R u64 Z2860 64),Z5421⟩,⟨⟨Z1122,Z7269,Z1122,Z1122⟩,Z2156,(R u64 Z3070 64),Z6050⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6358,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1410,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3564⟩,⟨⟨(R u12 Z475 12),Z6558,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u93 Z1590 93),(R u84 Z2673 84),(R (R Z4810 u8 8) u72 72)⟩,⟨⟨Z936,Z6906,Z936,Z936⟩,(R Z1870 u108 108),Z2962,Z5591⟩,⟨⟨Z1172,(R (R Z7355 u44 44) u108 108),Z1172,Z1172⟩,Z2209,(R Z3183 u54 54),Z6094⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6420,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1446,(R u113 Z2550 113),Z3672⟩,⟨⟨Z550,(R (R Z6602 u44 44) u108 108),Z550,Z550⟩,(R Z1737 u33 33),(R u118 Z2774 118),(R (R Z4840 u8 8) u72 72)⟩,⟨⟨(R u84 Z1021 84),Z7045,(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R u39 Z1981 39),Z2993,(R (R Z5773 u63 63) u127 127)⟩,⟨⟨(R u84 Z1228 84),(R (R Z7590 u44 44) u108 108),(R u84 Z1228 84),(R u84 Z1228 84)⟩,(R u45 Z2298 45),Z3328,(R (R Z6144 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6460,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u93 Z1488 93),(R u49 Z2589 49),Z3794⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z6658,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,Z1799,(R (R Z2834 u103 103) u127 127),(R (R Z4887 u8 8) u72 72)⟩,⟨⟨(R u84 Z1037 84),Z7219,(R u84 Z1037 84),(R u84 Z1037 84)⟩,Z2067,Z3045,Z5994⟩,⟨⟨(R u93 Z1292 93),(R (R Z7705 u44 44) u108 108),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2325 109),Z3434,Z6200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6210,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1321,(R (R Z7748 u44 44) u108 108),Z1321,Z1321⟩,(R u45 Z2334 45),Z3455⟩,⟨⟨(R Z270 u8 8),Z6470,(R Z270 u8 8),(R Z270 u8 8)⟩,(R u93 Z1493 93),(R u113 Z2604 113),Z3830⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z6692,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,(R (R Z1814 u97 97) u103 103),(R (R Z2839 u103 103) u127 127),(R (R Z4899 u8 8) u72 72)⟩,⟨⟨(R u29 Z1044 29),Z7245,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R Z2080 u72 72) u103 103),(R Z3050 u127 127),Z6006⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6262,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1370,(R u45 (R u39 Z2397 39) 45),Z3503⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z6518,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,(R u93 Z1530 93),Z2659,(R (R Z4774 u8 8) u72 72)⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R (R Z6822 u44 44) u108 108),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,Z1848,(R Z2891 u128 128),(R (R Z5493 u63 63) u127 127)⟩,⟨⟨(R u118 Z1137 118),Z7280,(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z2171,(R (R Z3099 u108 108) u128 128),Z6066⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6378,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u12 Z1416 12),(R u113 Z2512 113),Z3589⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z6572,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,(R Z1627 u16 16),(R u118 (R u113 Z2714 113) 118),(R (R Z4817 u8 8) u72 72)⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z6964 u44 44) u108 108),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,Z1924,Z2978,(R (R Z5649 u63 63) u127 127)⟩,⟨⟨Z1197,(R (R Z7380 u44 44) u108 108),Z1197,Z1197⟩,Z2229,(R u64 Z3278 64),Z6118⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6434,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u84 Z1457 84),(R u118 (R u113 Z2555 113) 118),Z3715⟩,⟨⟨(R Z560 u76 76),Z6618,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1756,(R u118 Z2779 118),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨(R u84 Z1026 84),(R (R Z7111 u44 44) u108 108),(R u84 Z1026 84),(R u84 Z1026 84)⟩,(R u39 Z1996 39),Z2998,(R (R Z5872 u63 63) u127 127)⟩,⟨⟨Z1236,(R (R Z7614 u44 44) u108 108),Z1236,Z1236⟩,(R u109 Z2314 109),Z3351,Z6158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6226,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1347,(R (R Z7769 u44 44) u108 108),Z1347,Z1347⟩,(R u45 (R u14 Z2338 14) 45),Z3462⟩,⟨⟨(R Z296 u72 72),Z6482,(R Z296 u72 72),(R Z296 u72 72)⟩,(R u93 Z1497 93),(R u113 Z2614 113),Z3857⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z6724 u44 44) u108 108),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,Z1819,Z2847,(R (R (R (R Z4903 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R u93 Z1082 93),Z7251,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2115 109),Z3054,Z6024⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6272,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1394,Z2435,Z3531⟩,⟨⟨(R u65 Z447 65),Z6536,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u29 Z1554 29),(R u84 Z2663 84),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z6849 u44 44) u108 108),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,Z1856,(R u113 Z2928 113),Z5542⟩,⟨⟨Z1148,Z7323,Z1148,Z1148⟩,Z2182,(R (R Z3104 u108 108) u128 128),(R (R Z6074 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6402,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u12 Z1425 12),(R u49 Z2524 49),Z3620⟩,⟨⟨Z512,Z6580,Z512,Z512⟩,(R u80 Z1649 80),(R u118 Z2764 118),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨(R u84 Z971 84),(R (R Z6994 u44 44) u108 108),(R u84 Z971 84),(R u84 Z971 84)⟩,(R u118 Z1953 118),Z2984,(R (R Z5697 u63 63) u127 127)⟩,⟨⟨Z1203,(R (R Z7505 u44 44) u108 108),Z1203,Z1203⟩,(R Z2236 u108 108),(R u64 Z3282 64),Z6128⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z6442,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,(R u29 Z1473 29),Z2575,Z3737⟩,⟨⟨Z564,(R (R Z6630 u44 44) u108 108),Z564,Z564⟩,(R Z1762 u97 97),(R u118 Z2783 118),(R (R Z4862 u8 8) u72 72)⟩,⟨⟨(R u84 Z1030 84),(R (R Z7145 u44 44) u108 108),(R u84 Z1030 84),(R u84 Z1030 84)⟩,(R u39 Z2032 39),Z3023,Z5958⟩,⟨⟨(R u84 Z1245 84),(R (R Z7653 u44 44) u108 108),(R u84 Z1245 84),(R u84 Z1245 84)⟩,(R u109 Z2318 109),Z3359,Z6178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6244,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1354,(R (R Z7780 u44 44) u108 108),Z1354,Z1354⟩,(R u109 Z2358 109),Z3488⟩,⟨⟨(R u39 Z320 39),Z6494,(R u39 Z320 39),(R u39 Z320 39)⟩,(R u29 (R u14 Z1503 14) 29),Z2626,Z3874⟩,⟨⟨(R u80 Z755 80),Z6758,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1825,(R u64 Z2857 64),(R (R Z5309 u63 63) u127 127)⟩,⟨⟨(R Z1118 u54 54),(R (R Z7265 u44 44) u108 108),(R Z1118 u54 54),(R Z1118 u54 54)⟩,(R u109 Z2128 109),Z3061,Z6038⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6288,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1406,(R (R Z2482 u108 108) u128 128),Z3546⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z6546,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,(R u93 Z1580 93),(R u84 Z2669 84),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨(R u84 Z924 84),(R (R Z6866 u44 44) u108 108),(R u84 Z924 84),(R u84 Z924 84)⟩,(R Z1866 u108 108),Z2946,(R (R Z5576 u63 63) u127 127)⟩,⟨⟨Z1160,Z7339,Z1160,Z1160⟩,(R Z2186 u108 108),(R u109 (R u93 Z3141 93) 109),Z6088⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6414,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u84 Z1441 84),(R u49 Z2531 49),Z3641⟩,⟨⟨(R u12 Z522 12),Z6592,(R u12 Z522 12),(R u12 Z522 12)⟩,(R Z1734 u33 33),(R u118 Z2771 118),(R (R Z4836 u8 8) u72 72)⟩,⟨⟨(R u84 Z1017 84),(R (R Z7018 u44 44) u108 108),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u118 Z1967 118),Z2988,(R (R Z5751 u63 63) u127 127)⟩,⟨⟨(R (R Z1224 u8 8) u20 20),(R (R Z7539 u44 44) u108 108),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,(R Z2240 u108 108),Z3319,Z6136⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6454,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u93 Z1485 93),(R u49 Z2579 49),Z3763⟩,⟨⟨(R u12 Z579 12),(R (R Z6644 u44 44) u108 108),(R u12 Z579 12),(R u12 Z579 12)⟩,Z1773,(R u39 Z2797 39),(R (R Z4873 u8 8) u72 72)⟩,⟨⟨(R u84 Z1034 84),(R (R Z7156 u44 44) u108 108),(R u84 Z1034 84),(R u84 Z1034 84)⟩,(R u39 Z2038 39),Z3034,Z5980⟩,⟨⟨(R u93 Z1281 93),(R (R Z7671 u44 44) u108 108),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2322 109),Z3385,Z6194⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6254,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1359,(R (R Z7820 u44 44) u108 108),Z1359,Z1359⟩,Z2382,Z3496⟩,⟨⟨(R Z347 u72 72),Z6502,(R Z347 u72 72),(R Z347 u72 72)⟩,(R u29 (R u14 Z1508 14) 29),(R Z2651 u20 20),Z3881⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R (R Z6772 u44 44) u108 108),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,Z1834,(R u118 Z2867 118),Z5436⟩,⟨⟨(R u118 Z1128 118),Z7270,(R u118 Z1128 118),(R u118 Z1128 118)⟩,(R Z2159 u44 44),Z3080,Z6054⟩⟩,⟨⟨⟨Z87,Z6362,Z87,Z87⟩,Z1411,(R u113 Z2506 113),Z3566⟩,⟨⟨(R u14 Z478 14),Z6560,(R u14 Z478 14),(R u14 Z478 14)⟩,(R u93 Z1591 93),(R u84 Z2674 84),(R (R (R (R Z4812 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨Z953,Z6907,Z953,Z953⟩,(R u45 (R u39 Z1873 39) 45),Z2965,Z5595⟩,⟨⟨Z1186,(R (R Z7363 u44 44) u108 108),Z1186,Z1186⟩,(R Z2211 u44 44),(R Z3207 u128 128),Z6096⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6422 u44 44) u108 108),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u84 Z1448 84),(R u113 Z2551 113),Z3675⟩,⟨⟨Z551,(R (R Z6604 u44 44) u108 108),Z551,Z551⟩,Z1749,(R u118 Z2775 118),(R (R Z4842 u8 8) u72 72)⟩,⟨⟨(R u84 Z1022 84),(R (R Z7046 u44 44) u108 108),(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R u39 Z1983 39),Z2994,(R (R Z5851 u63 63) u127 127)⟩,⟨⟨Z1229,(R (R Z7598 u44 44) u108 108),Z1229,Z1229⟩,(R u45 Z2302 45),Z3333,Z6146⟩⟩,⟨⟨⟨Z247,Z6462,Z247,Z247⟩,(R u93 Z1489 93),(R u49 Z2590 49),Z3795⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6660,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1800,(R Z2835 u127 127),(R (R (R (R Z4888 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R u84 Z1038 84),Z7230,(R u84 Z1038 84),(R u84 Z1038 84)⟩,Z2068,(R Z3046 u127 127),Z5996⟩,⟨⟨(R u93 Z1293 93),(R (R Z7712 u44 44) u108 108),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2326 109),Z3437,Z6202⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6218,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1322,(R (R Z7750 u44 44) u108 108),Z1322,Z1322⟩,(R u45 Z2335 45),Z3456⟩,⟨⟨Z292,Z6472,Z292,Z292⟩,(R u93 Z1494 93),(R u113 Z2605 113),Z3850⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z6694,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,(R Z1815 u97 97),Z2840,(R (R (R (R Z4900 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R u93 Z1070 93),Z7248,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2083,(R Z3051 u127 127),Z6008⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6266 u44 44) u108 108),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1380,(R u109 Z2409 109),Z3505⟩,⟨⟨(R Z352 u103 103),Z6520,(R Z352 u103 103),(R Z352 u103 103)⟩,(R u93 Z1531 93),Z2660,(R (R Z4775 u8 8) u72 72)⟩,⟨⟨Z883,(R (R Z6832 u44 44) u108 108),Z883,Z883⟩,Z1850,(R u49 Z2895 49),(R (R Z5507 u63 63) u127 127)⟩,⟨⟨(R u118 Z1139 118),Z7281,(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z2172,(R Z3100 u128 128),Z6068⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6386,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1417,(R u113 Z2515 113),Z3594⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z6574 u44 44) u108 108),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,(R u80 Z1638 80),(R u113 Z2726 113),(R (R Z4820 u8 8) u72 72)⟩,⟨⟨(R u84 Z967 84),Z6986,(R u84 Z967 84),(R u84 Z967 84)⟩,Z1937,Z2979,(R (R Z5652 u63 63) u127 127)⟩,⟨⟨Z1198,(R (R Z7381 u44 44) u108 108),Z1198,Z1198⟩,Z2230,(R u64 Z3279 64),Z6120⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6436,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1462 u76 76),(R u113 Z2556 113),Z3716⟩,⟨⟨(R Z561 u76 76),Z6620,(R Z561 u76 76),(R Z561 u76 76)⟩,(R Z1759 u97 97),(R u118 Z2780 118),(R (R Z4855 u8 8) u72 72)⟩,⟨⟨(R u84 Z1027 84),(R (R Z7121 u44 44) u108 108),(R u84 Z1027 84),(R u84 Z1027 84)⟩,(R u39 Z2001 39),Z2999,Z5907⟩,⟨⟨(R u84 Z1238 84),(R (R Z7616 u44 44) u108 108),(R u84 Z1238 84),(R u84 Z1238 84)⟩,(R u109 Z2315 109),Z3352,Z6162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6228,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1348,(R (R Z7776 u44 44) u108 108),Z1348,Z1348⟩,(R u45 (R u14 Z2339 14) 45),Z3463⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z6484,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,(R u93 Z1498 93),(R u113 Z2615 113),Z3861⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z6736,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,Z1821,(R u64 Z2848 64),(R (R Z5234 u63 63) u127 127)⟩,⟨⟨(R u93 Z1083 93),Z7257,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2116 109),Z3056,Z6030⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6278,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1395,(R (R Z2457 u16 16) u44 44),Z3540⟩,⟨⟨Z459,Z6538,Z459,Z459⟩,(R u29 Z1564 29),Z2665,(R (R Z4801 u8 8) u72 72)⟩,⟨⟨(R u84 Z920 84),(R (R Z6856 u44 44) u108 108),(R u84 Z920 84),(R u84 Z920 84)⟩,Z1857,(R u113 Z2933 113),Z5547⟩,⟨⟨Z1154,(R (R Z7325 u44 44) u108 108),Z1154,Z1154⟩,(R Z2183 u108 108),(R u45 (R u29 Z3115 29) 45),(R (R Z6076 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6408,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u12 Z1429 12),(R u49 Z2525 49),Z3632⟩,⟨⟨(R u12 Z516 12),Z6586,(R u12 Z516 12),(R u12 Z516 12)⟩,(R Z1654 u128 128),(R u118 Z2768 118),(R (R Z4829 u8 8) u72 72)⟩,⟨⟨(R u84 Z972 84),(R (R Z7002 u44 44) u108 108),(R u84 Z972 84),(R u84 Z972 84)⟩,(R u118 Z1962 118),Z2985,(R (R Z5704 u63 63) u127 127)⟩,⟨⟨Z1205,(R (R Z7515 u44 44) u108 108),Z1205,Z1205⟩,(R Z2237 u108 108),(R u64 Z3283 64),Z6130⟩⟩,⟨⟨⟨(R u84 Z177 84),Z6444,(R u84 Z177 84),(R u84 Z177 84)⟩,(R u29 Z1474 29),(R u49 Z2576 49),Z3738⟩,⟨⟨(R u12 Z567 12),(R (R Z6632 u44 44) u108 108),(R u12 Z567 12),(R u12 Z567 12)⟩,(R Z1763 u97 97),(R u118 Z2784 118),(R (R Z4864 u8 8) u72 72)⟩,⟨⟨(R u84 Z1031 84),Z7148,(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u39 Z2033 39),Z3028,Z5968⟩,⟨⟨(R Z1251 u72 72),(R (R Z7660 u44 44) u108 108),(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R u109 Z2319 109),Z3373,Z6182⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6246,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1355,(R (R Z7797 u44 44) u108 108),Z1355,Z1355⟩,(R u109 Z2360 109),Z3489⟩,⟨⟨(R Z321 u8 8),Z6496,(R Z321 u8 8),(R Z321 u8 8)⟩,(R u29 Z1505 29),Z2628,Z3875⟩,⟨⟨(R u80 Z756 80),Z6760,(R u80 Z756 80),(R u80 Z756 80)⟩,Z1828,(R u64 Z2858 64),(R (R Z5311 u63 63) u127 127)⟩,⟨⟨(R Z1119 u54 54),Z7266,(R Z1119 u54 54),(R Z1119 u54 54)⟩,(R Z2133 u97 97),(R u64 Z3063 64),Z6040⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6350,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1407,(R u49 Z2490 49),Z3547⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z6554,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,(R u93 Z1581 93),Z2671,(R (R Z4806 u8 8) u72 72)⟩,⟨⟨(R u84 Z925 84),(R (R Z6867 u44 44) u108 108),(R u84 Z925 84),(R u84 Z925 84)⟩,(R Z1868 u108 108),Z2958,Z5587⟩,⟨⟨Z1165,(R (R Z7346 u44 44) u108 108),Z1165,Z1165⟩,(R Z2188 u108 108),(R u109 (R u93 Z3150 93) 109),Z6090⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6416,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1443,(R u49 Z2532 49),Z3642⟩,⟨⟨Z524,Z6594,Z524,Z524⟩,(R Z1735 u33 33),(R u118 Z2772 118),(R (R (R (R Z4837 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R u84 Z1018 84),(R (R Z7020 u44 44) u108 108),(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u118 Z1969 118),Z2991,(R (R Z5752 u63 63) u127 127)⟩,⟨⟨(R (R Z1226 u8 8) u20 20),(R (R Z7546 u44 44) u108 108),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,Z2241,Z3320,Z6138⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6456,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1486 93),(R u49 Z2587 49),Z3765⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z6646 u44 44) u108 108),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,Z1774,Z2817,(R (R (R (R Z4875 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R u84 Z1035 84),(R (R Z7181 u44 44) u108 108),(R u84 Z1035 84),(R u84 Z1035 84)⟩,Z2041,Z3035,Z5990⟩,⟨⟨(R u93 Z1286 93),(R (R Z7690 u44 44) u108 108),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2323 109),Z3432,Z6196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6256,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1360,(R (R Z7821 u44 44) u108 108),Z1360,Z1360⟩,(R u45 Z2383 45),Z3498⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z6506 u44 44) u108 108),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,(R u29 (R u14 Z1510 14) 29),(R Z2652 u20 20),(R (R Z4769 u8 8) u72 72)⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R (R Z6799 u44 44) u108 108),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,Z1837,(R u118 Z2869 118),(R (R Z5442 u63 63) u127 127)⟩,⟨⟨Z1132,(R (R Z7272 u44 44) u108 108),Z1132,Z1132⟩,(R Z2160 u44 44),Z3082,Z6058⟩⟩,⟨⟨⟨Z88,Z6366,Z88,Z88⟩,Z1412,(R u113 Z2507 113),Z3569⟩,⟨⟨Z495,Z6562,Z495,Z495⟩,(R u93 Z1593 93),Z2675,(R (R Z4814 u8 8) u72 72)⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z6910 u44 44) u108 108),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,(R u109 Z1905 109),Z2973,Z5599⟩,⟨⟨Z1193,(R (R Z7370 u44 44) u108 108),Z1193,Z1193⟩,(R Z2212 u44 44),(R u64 Z3275 64),Z6102⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6424 u44 44) u108 108),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u84 Z1450 84),(R u113 Z2552 113),Z3684⟩,⟨⟨Z556,Z6606,Z556,Z556⟩,Z1750,(R u118 Z2776 118),(R (R Z4847 u8 8) u72 72)⟩,⟨⟨(R u84 Z1023 84),(R (R Z7061 u44 44) u108 108),(R u84 Z1023 84),(R u84 Z1023 84)⟩,(R u39 Z1984 39),Z2995,(R (R Z5859 u63 63) u127 127)⟩,⟨⟨Z1231,Z7599,Z1231,Z1231⟩,(R u45 Z2303 45),Z3335,Z6148⟩⟩,⟨⟨⟨(R u14 Z255 14),Z6464,(R u14 Z255 14),(R u14 Z255 14)⟩,(R u93 Z1490 93),(R u49 Z2591 49),Z3799⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6662,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1811,(R Z2836 u103 103),(R (R (R (R Z4893 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R u84 Z1039 84),(R (R Z7231 u44 44) u108 108),(R u84 Z1039 84),(R u84 Z1039 84)⟩,Z2070,(R Z3047 u127 127),Z5998⟩,⟨⟨(R u93 Z1299 93),(R (R Z7714 u44 44) u108 108),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2328 109),Z3451,(R (R Z6206 u44 44) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18631 ok18631)
