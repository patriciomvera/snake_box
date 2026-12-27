import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s35044 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9372063017957162926262) (lf 8560118002699601379364) (lf 57349)) (node (lf 88859811120682653817520134) (lf 3424633) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 1135006070465789968) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 1080962874132299828) (lf 843877) (lf 843877))) (node (node (lf 22541129293829) (lf 17114783983) (lf 22541129293829) (lf 22541129293829)) (node (lf 11142112669538808283150) (lf 1335360) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535388921925) (lf 112161729380396) (lf 44535388921925) (lf 44535388921925)) (node (lf 57731273269289) (lf 1130504670667014152) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 783713206178758790) (lf 3195173) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759956) (lf 139648916504616) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 132506252353741) (lf 139651667968076) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127393965) (lf 1044926383417786406) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 33537050976269) (lf 3359063) (lf 33537050976269) (lf 33537050976269)) (node (lf 516139) (lf 112155823800387) (lf 516139) (lf 516139)) (node (lf 1007711) (lf 136347495432232) (lf 1007711) (lf 1007711)) (node (lf 16309182643) (lf 7969876220142187741192) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1335431) (lf 16712130805) (lf 7674728331454972461094) (lf 1335431)) (node (lf 31338833158153) (lf 3473791) (lf 31338833158153) (lf 31338833158153)) (node (lf 1761481) (lf 10469310492) (lf 1761481) (lf 1761481)) (node (lf 1990887) (lf 138546787287104) (lf 1990887) (lf 1990887))) (node (node (lf 2885804043) (lf 139654890193120) (lf 2885804043) (lf 2885804043)) (node (lf 8781505959233624260750) (lf 16107462768) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871749) (lf 131953073193006) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835899593) (lf 1130522263121756172) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013723795) (lf 3457325) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 819750794189783086) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632852) (lf 136355548954736) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13503521126143666995246) (lf 1130517868833275972) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10551816850382935736334) (lf 3408225) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056363) (lf 1008923970718318659) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 1135043453861691432) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 112434528969722038816768052) (lf 7969930265536739541004) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 9463472261) (lf 16712016057) (lf 8707908139066776682552) (lf 9463472261)) (node (lf 15772000427) (lf 10939269136) (lf 15772000427) (lf 15772000427)) (node (lf 48933166948361) (lf 94568603549726) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778560549) (lf 9298276015816687157320) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217707533) (lf 3514795) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308953267) (lf 1144003926019784732) (lf 16308953267) (lf 16308953267)) (node (lf 1712331) (lf 109963377180726) (lf 1712331) (lf 1712331)) (node (lf 16040943787) (lf 1130517865612050452) (lf 16040943787) (lf 16040943787))) (node (node (lf 85771907383428) (lf 3391803) (lf 85771907383428) (lf 85771907383428)) (node (lf 135801968320663) (lf 1008905279020490804) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134423) (lf 900805693018800156) (lf 14430134423) (lf 14430134423)) (node (lf 9372026984762366017710) (lf 1130538760359821392) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1335331) (lf 3309929) (lf 1335331) (lf 1335331)) (node (lf 16980091061) (lf 1135039055815114819) (lf 16980091061) (lf 16980091061)) (node (lf 14832738461) (lf 8855337969871575646252) (lf 14832738461) (lf 14832738461)) (node (lf 66528440377399) (lf 8781325797102559870990) (lf 66528440377399) (lf 66528440377399)))) (node (node (node (lf 2617368583) (lf 14020088513050675216444) (lf 9076770976141740277840) (lf 2617368583)) (node (lf 130303739125901) (lf 10940022812) (lf 130303739125901) (lf 130303739125901)) (node (lf 14564270217) (lf 12080021544) (lf 14564270217) (lf 14564270217)) (node (lf 7986864231) (lf 1144037459110920276) (lf 7986864231) (lf 7986864231))) (node (node (lf 7527046286980775231620) (lf 3277077) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716973740181) (lf 1116982328389730334) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395921) (lf 16912449600) (lf 53331750395921) (lf 53331750395921)) (node (lf 110016824881924623630630988) (lf 936838887815544859) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 100615985488007) (lf 3293509) (lf 100615985488007) (lf 100615985488007)) (node (lf 66524279119913) (lf 117658683621440) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691900407449987498056) (lf 9150548917749667250206) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16175177961) (lf 1130538762238869612) (lf 16175177961) (lf 16175177961))) (node (node (lf 88255274414894044026257412) (lf 3482023) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292335) (lf 14362001424) (lf 12819292335) (lf 12819292335)) (node (lf 1826975) (lf 900815588623450158) (lf 1826975) (lf 1826975)) (node (lf 140204444672231) (lf 7969930266636251168782) (lf 140204444672231) (lf 140204444672231))))) (node (node (node (node (lf 548869) (lf 66528440393817) (lf 8707800041680603316260) (lf 548869)) (node (lf 127005338427527) (lf 3219847) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926681079912863791333380) (lf 5637668880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942183) (lf 9298276004821570879540) (lf 942183) (lf 942183))) (node (node (lf 79791760605864921497911300) (lf 17114833145) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11142328850567594819598) (lf 13690830883) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928820162629) (lf 131952938975276) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642281) (lf 972862740790706184) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 44531361882121) (lf 3211559) (lf 44531361882121) (lf 44531361882121)) (node (lf 1499191) (lf 94568939257900) (lf 1499191) (lf 1499191)) (node (lf 102158438002440724053245970) (lf 16643981396) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9298226494919463764140) (lf 1130537658029604902) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10537312397) (lf 3178841) (lf 10537312397) (lf 10537312397)) (node (lf 94905178124558540946620442) (lf 1080976068271767587) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 1080973869248479272) (lf 1810643) (lf 1810643)) (node (lf 66528306159701) (lf 8560262102494514708488) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 729663413244969092) (lf 16712130777) (lf 7969876246530466807864) (lf 729663413244969092)) (node (lf 10920724715757726105608) (lf 112161125400643) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14430052487) (lf 100066027552796) (lf 14430052487) (lf 14430052487)) (node (lf 1990819) (lf 1135043453861691456) (lf 1990819) (lf 1990819))) (node (node (lf 11476787339) (lf 3162371) (lf 11476787339) (lf 11476787339)) (node (lf 16107552940) (lf 16643981379) (lf 16107552940) (lf 16107552940)) (node (lf 130306155323589) (lf 100067638165556) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080992019110461640) (lf 698140415144149006) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1220629) (lf 3277107) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 963865983540813870) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232775720983) (lf 139654620758136) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175194343) (lf 1130531062973005892) (lf 16175194343) (lf 16175194343))) (node (node (lf 12819095703) (lf 3514795) (lf 12819095703) (lf 12819095703)) (node (lf 4362575925) (lf 1135024764781297750) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 9297942734051098345516) (lf 8389402717) (lf 8389402717)) (node (lf 139104933028069) (lf 8707908114877520871436) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 10000375941) (lf 2056315) (lf 8781713129760258621496) (lf 10000375941)) (node (lf 1417261) (lf 112155286855696) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 10603724830) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 1117004865827668044) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000834017446539126980612) (lf 3227913) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638579237) (lf 810737553727979550) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040730767) (lf 123157516910646) (lf 16040730767) (lf 16040730767)) (node (lf 62129722712141) (lf 1130537656821645332) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 98966516703364) (lf 3350935) (lf 98966516703364) (lf 98966516703364)) (node (lf 9076626847213796245654) (lf 1144013272338382900) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 8265060165114212745244) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 62129856913489) (lf 1130534362850115672) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 417827) (lf 3195245) (lf 417827) (lf 417827)) (node (lf 1135011022027194524) (lf 1144052854756982908) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 6510338079) (lf 9150503889449974857772) (lf 6510338079) (lf 6510338079)) (node (lf 69826975260759) (lf 7674584203072756809742) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 11208302727) (lf 16980549821) (lf 9003056061838852423768) (lf 11208302727)) (node (lf 12684992653) (lf 1335336) (lf 12684992653) (lf 12684992653)) (node (lf 128107668906181) (lf 13690830888) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 9372063005305799114848) (lf 16577798375) (lf 16577798375))) (node (node (lf 17043571204103) (lf 3293463) (lf 17043571204103) (lf 17043571204103)) (node (lf 134702322573461) (lf 94568939094056) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843385361) (lf 117661166649416) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057873069) (lf 1130522264732368932) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 963857191810515078) (lf 3162443) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 136901614297269) (lf 131952334995520) (lf 136901614297269) (lf 136901614297269)) (node (lf 136904298930377) (lf 94563637493800) (lf 136904298930377) (lf 136904298930377)) (node (lf 1974505) (lf 6125057697579801018376) (lf 1974505) (lf 1974505))) (node (node (lf 125906229436549) (lf 3228021) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325167) (lf 16912449552) (lf 17114325167) (lf 17114325167)) (node (lf 12986944728738600517712) (lf 9371909855430677545006) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905775440055) (lf 9076861011850404134926) (lf 136905775440055) (lf 136905775440055))))) (node (node (node (node (lf 548883) (lf 66528440164409) (lf 8560262117887677497380) (lf 548883)) (node (lf 1035927981061849222) (lf 3441021) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713432342661) (lf 918844280247222288) (lf 112713432342661) (lf 112713432342661)) (node (lf 942147) (lf 9298077847537477845046) (lf 942147) (lf 942147))) (node (node (lf 9195012228) (lf 17114800353) (lf 9195012228) (lf 9195012228)) (node (lf 11745419407) (lf 688195) (lf 11745419407) (lf 11745419407)) (node (lf 59929625468997) (lf 98967723868206) (lf 59929625468997) (lf 59929625468997)) (node (lf 108807751488355205487820840) (lf 1130533257969762312) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1204243) (lf 3326247) (lf 1204243) (lf 1204243)) (node (lf 65424767508503) (lf 963864884029186092) (lf 65424767508503) (lf 65424767508503)) (node (lf 133055269986450) (lf 131955757547606) (lf 133055269986450) (lf 133055269986450)) (node (lf 62129856929839) (lf 972878680487821339) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14832345229) (lf 3342681) (lf 14832345229) (lf 14832345229)) (node (lf 2056381) (lf 1144026463994478659) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 112155823800360) (lf 1827027) (lf 1827027)) (node (lf 68727597867061) (lf 7674584201973245181964) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 2483101701) (lf 136905775325369) (lf 8707800052675719594040) (lf 2483101701)) (node (lf 3154485291) (lf 89620801110032) (lf 3154485291) (lf 3154485291)) (node (lf 1892487) (lf 10469670940) (lf 1892487) (lf 1892487)) (node (lf 7852597349) (lf 9298077857433082495048) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740152582155) (lf 3260675) (lf 24740152582155) (lf 24740152582155)) (node (lf 3691421747) (lf 17046683683) (lf 3691421747) (lf 3691421747)) (node (lf 121509793800333) (lf 12080283700) (lf 121509793800333) (lf 121509793800333)) (node (lf 1925227) (lf 1130511268139532302) (lf 1925227) (lf 1925227))) (node (node (lf 29139004465157) (lf 3359031) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107859607) (lf 1144009973803499566) (lf 101717107859607) (lf 101717107859607)) (node (lf 12617996333166656897046) (lf 8264916049926136627228) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 16175194287) (lf 1130538759554515012) (lf 16175194287) (lf 16175194287))) (node (node (lf 8191210140077751713934) (lf 3228003) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074925) (lf 1080987063388209219) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 810742496564248620) (lf 6241820701) (lf 6241820701)) (node (lf 1135043461982863588) (lf 6051207674188580175886) (lf 1135043461982863588) (lf 1135043461982863588)))) (node (node (node (lf 13221666949) (lf 2072827) (lf 8560226106682844512324) (lf 13221666949)) (node (lf 11068532865973856059428) (lf 123156241842192) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14027399365) (lf 117658348077086) (lf 14027399365) (lf 14027399365)) (node (lf 16443547845) (lf 9150593979034708475980) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293049477) (lf 3195149) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339638464533) (lf 918823944785068062) (lf 31339638464533) (lf 31339638464533)) (node (lf 1826959) (lf 139650191573046) (lf 1826959) (lf 1826959)) (node (lf 62129722662989) (lf 1130531059885998102) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 47830836371463) (lf 3473729) (lf 47830836371463) (lf 47830836371463)) (node (lf 35737953558581) (lf 1008906383028650038) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 900806791724859422) (lf 53332287348809) (lf 53332287348809)) (node (lf 1657386792527921232) (lf 1130534363923857512) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1466531) (lf 3211631) (lf 1466531) (lf 1466531)) (node (lf 4362592287) (lf 11543085072) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 9150548925446248644652) (lf 15101321431) (lf 15101321431)) (node (lf 69826975031351) (lf 7969741115451901263886) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1171591) (lf 2089087) (lf 9076897081329353392216) (lf 1171591)) (node (lf 130304812884133) (lf 11543273516) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 16643981352) (lf 1663051) (lf 1663051)) (node (lf 1958119) (lf 1130480481410842632) (lf 1958119) (lf 1958119))) (node (node (lf 9961448974183116652550) (lf 3473693) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973625493) (lf 109962102112296) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396716465226405969936) (lf 138551887888456) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507057823949) (lf 1130534359360454692) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7896026205551422750854) (lf 3391821) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 136351858475188) (lf 139648916504640) (lf 136351858475188) (lf 136351858475188)) (node (lf 136354006221000) (lf 900818886352863272) (lf 136354006221000) (lf 136354006221000)) (node (lf 7986913395) (lf 8560027915313891016712) (lf 7986913395) (lf 7986913395))) (node (node (lf 1026919682161262724) (lf 3162487) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1441187619047702584) (lf 112155286634512) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401323098192) (lf 1135006070465888308) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 140204310323415) (lf 7674584207470803320854) (lf 140204310323415) (lf 140204310323415))))) (node (node (node (node (lf 1204357) (lf 66527500640313) (lf 8560118003799113007142) (lf 1204357)) (node (lf 57727112241189) (lf 3359103) (lf 57727112241189) (lf 57727112241189)) (node (lf 112163609419908) (lf 1080976068271767568) (lf 112163609419908) (lf 112163609419908)) (node (lf 1925349) (lf 1144024264971190336) (lf 1925349) (lf 1925349))) (node (node (lf 13422895238) (lf 16980517089) (lf 13422895238) (lf 13422895238)) (node (lf 16040452239) (lf 15033172003) (lf 16040452239) (lf 16040452239)) (node (lf 100344827885064449117683724) (lf 112161863598126) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807751488355205353373736) (lf 1130494775330652172) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5570224147) (lf 3309867) (lf 5570224147) (lf 5570224147)) (node (lf 34638307581975) (lf 1116987273641484332) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327403610133) (lf 131956428636256) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826438324271) (lf 1130534360702631992) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 8117414155484147122316) (lf 3490139) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466539) (lf 136350381572180) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 1135019264605519912) (lf 2056403) (lf 2056403)) (node (lf 68727329169461) (lf 8707610877302113878028) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630618117) (lf 136905641238745) (lf 8560262128882793775160) (lf 4630618117)) (node (lf 7181033515) (lf 94562496643088) (lf 7181033515) (lf 7181033515)) (node (lf 48933703852101) (lf 136349911810076) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693637) (lf 1135017065582329928) (lf 7315693637) (lf 7315693637))) (node (node (lf 24740152582149) (lf 3350935) (lf 24740152582149) (lf 24740152582149)) (node (lf 12282405043) (lf 89620667170844) (lf 12282405043) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 136351522422836) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 109412288176133265261412394) (lf 1130533258372415502) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10182981046450943836164) (lf 3211577) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968418983) (lf 98961684193332) (lf 135801968418983) (lf 135801968418983)) (node (lf 16577667287) (lf 7896017197248293535772) (lf 16577667287) (lf 16577667287)) (node (lf 17114718439) (lf 1130531063778312272) (lf 17114718439) (lf 17114718439))) (node (node (lf 15033680028) (lf 3178857) (lf 15033680028) (lf 15033680028)) (node (lf 8389107757) (lf 1144037459110920259) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 94563637657644) (lf 15101305037) (lf 15101305037)) (node (lf 1135041812513980596) (lf 7674521152677973508110) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1006706695) (lf 2072701) (lf 8560262142076933308496) (lf 1006706695)) (node (lf 11611234469) (lf 138549404860432) (lf 11611234469) (lf 11611234469)) (node (lf 14564335817) (lf 138549069316126) (lf 14564335817) (lf 14564335817)) (node (lf 1892455) (lf 1117010363385823316) (lf 1892455) (lf 1892455))) (node (node (lf 774704907278172292) (lf 3457297) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337380) (lf 963857187447791646) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750395977) (lf 14362001472) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722466349) (lf 747687708499165220) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10256777044238822162438) (lf 3178821) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 66524816023607) (lf 1144014371850010678) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426865737) (lf 7379508364282998194206) (lf 66526426865737) (lf 66526426865737)) (node (lf 16175194345) (lf 1130537662727225452) (lf 16175194345) (lf 16175194345))) (node (node (lf 88253503491431971867082756) (lf 3342703) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341879) (lf 524304) (lf 8523341879) (lf 8523341879)) (node (lf 1827031) (lf 7379508373079091216430) (lf 1827031) (lf 1827031)) (node (lf 113038991888536552793096246) (lf 9002758783581515202574) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 1122313) (lf 14093884496544902529086) (lf 9076897092324469669996) (lf 1122313)) (node (lf 25841409253391) (lf 12080930868) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980235) (lf 98967589650476) (lf 13758980235) (lf 13758980235)) (node (lf 1892519) (lf 738675560167014408) (lf 1892519) (lf 1892519))) (node (node (lf 96217938911367) (lf 3408159) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859460773) (lf 10939433000) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101206729) (lf 123158993305676) (lf 15101206729) (lf 15101206729)) (node (lf 132507057627309) (lf 1130511269750145062) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1302683) (lf 3244369) (lf 1302683) (lf 1302683)) (node (lf 499755) (lf 1135017065582231619) (lf 499755) (lf 499755)) (node (lf 761931) (lf 1135007169977434152) (lf 761931) (lf 761931)) (node (lf 16443662547) (lf 8560036922513145774088) (lf 16443662547) (lf 16443662547))) (node (node (lf 30239724199943) (lf 3277175) (lf 30239724199943) (lf 30239724199943)) (node (lf 565315) (lf 819754091852234768) (lf 565315) (lf 565315)) (node (lf 1843421) (lf 918833285667848244) (lf 1843421) (lf 1843421)) (node (lf 9372063017957968363734) (lf 7674593222366639472676) (lf 9372063017957968363734) (lf 9372063017957968363734)))))) (node (node (node (node (node (lf 90117) (lf 9372058511608756486326) (lf 7674728330355460833316) (lf 90117)) (node (lf 88859811120685952352403462) (lf 3449251) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55531042021381) (lf 1116992771199516688) (lf 55531042021381) (lf 55531042021381)) (node (lf 942181) (lf 1116991671688134708) (lf 942181) (lf 942181))) (node (node (lf 40134926016521) (lf 17114718431) (lf 40134926016521) (lf 40134926016521)) (node (lf 11142328850567594852390) (lf 548928) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388921869) (lf 11543412780) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528037642341) (lf 1130511267736879112) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9346855575561) (lf 3309861) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002839869819446395028) (lf 783720897659125804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1080987069898653896) (lf 14362001492) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9298240007368016167116) (lf 1130531060959739942) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10478020865789331144716) (lf 3408215) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516123) (lf 963882481382768716) (lf 516123) (lf 516123)) (node (lf 778267) (lf 918844280247222312) (lf 778267) (lf 778267)) (node (lf 9224480056519836713138) (lf 8560172030501967134728) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1204363) (lf 136905775554793) (lf 7969930279830390702118) (lf 1204363)) (node (lf 57728185999397) (lf 3506559) (lf 57728185999397) (lf 57728185999397)) (node (lf 1892553) (lf 94568469331996) (lf 1892553) (lf 1892553)) (node (lf 1892515) (lf 139646433132608) (lf 1892515) (lf 1892515))) (node (node (lf 5033287691) (lf 139654890127584) (lf 5033287691) (lf 5033287691)) (node (lf 16174669997) (lf 16107044931) (lf 16174669997) (lf 16174669997)) (node (lf 112713566560397) (lf 136351119769646) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803273) (lf 1130531059214909452) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14161207443) (lf 3522861) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 95668450885678) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726246480931749908) (lf 138554572243056) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13503584176538450182190) (lf 972885277557686299) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10551960982613777399830) (lf 3440993) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056347) (lf 1080981565829988419) (lf 2056347) (lf 2056347)) (node (lf 1810525) (lf 1144050653250650152) (lf 1810525) (lf 1810525)) (node (lf 112434676557187076642734132) (lf 8707800028486463782924) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 10000343173) (lf 16711884985) (lf 8781695115361749106744) (lf 10000343173)) (node (lf 11745452171) (lf 4496818192) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 95668115193886) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 9372062992111659581512) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217805837) (lf 3547567) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308920467) (lf 89620801191966) (lf 16308920467) (lf 16308920467)) (node (lf 1827025) (lf 112162400469046) (lf 1827025) (lf 1827025)) (node (lf 9224444023324234301610) (lf 1130522263658627092) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 98966516703378) (lf 3473723) (lf 98966516703378) (lf 98966516703378)) (node (lf 7010591510958326464662) (lf 1080962877555081268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577716439) (lf 9150485866255372320796) (lf 16577716439) (lf 16577716439)) (node (lf 1974385) (lf 1044953871208480856) (lf 1974385) (lf 1974385))) (node (node (lf 303139) (lf 3342697) (lf 303139) (lf 303139)) (node (lf 12684992669) (lf 1144046255204073539) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 9371846803936382615596) (lf 16980353181) (lf 16980353181)) (node (lf 69827109511255) (lf 9002686725987477143566) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 2617434119) (lf 14020088513050138345532) (lf 9003056057440805912656) (lf 2617434119)) (node (lf 12684992677) (lf 10469531676) (lf 12684992677) (lf 12684992677)) (node (lf 15638012041) (lf 12214255656) (lf 15638012041) (lf 15638012041)) (node (lf 7449927719) (lf 1144052852273938516) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828892453707908) (lf 3162391) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702591025331) (lf 1134996726899245086) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843418129) (lf 17046683712) (lf 62127843418129) (lf 62127843418129)) (node (lf 110016824881924623630630956) (lf 936838892849070116) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 118208171532423) (lf 3342661) (lf 118208171532423) (lf 118208171532423)) (node (lf 66524816023593) (lf 117653516083264) (lf 66524816023593) (lf 66524816023593)) (node (lf 12691900407449987481672) (lf 9371909846634584522782) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 16175177961) (lf 1130537662861443182) (lf 16175177961) (lf 16175177961))) (node (node (lf 99517413499013) (lf 3359091) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292319) (lf 15033171984) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 9298077843139431333934) (lf 17114587295) (lf 17114587295)) (node (lf 140204444672215) (lf 8560226076996030562318) (lf 140204444672215) (lf 140204444672215))))) (node (node (node (node (lf 286727) (lf 66528440393785) (lf 8781587017975575740452) (lf 286727)) (node (lf 127005875298439) (lf 3375485) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115941660810297348) (lf 131948912050192) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843843) (lf 900819985864589366) (lf 843843) (lf 843843))) (node (node (lf 9740205152082650513412) (lf 17114833137) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11745452199) (lf 13691543628) (lf 11745452199) (lf 11745452199)) (node (lf 44535388872717) (lf 136350985551916) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129453998121) (lf 1130522262853320712) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1225023080250851340) (lf 3227943) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 31339772796967) (lf 94562496806956) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309215443) (lf 16912449620) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007367613317292) (lf 1130538757541249062) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12684861589) (lf 3211609) (lf 12684861589) (lf 12684861589)) (node (lf 1564861) (lf 1080976068271767619) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 1117002666804314152) (lf 1810635) (lf 1810635)) (node (lf 68727329415253) (lf 9076861008551869251592) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1089541) (lf 16712130745) (lf 8560172056890246201400) (lf 1089541)) (node (lf 10920940896786378440740) (lf 123156241842243) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 15503794311) (lf 10469507100) (lf 15503794311) (lf 15503794311)) (node (lf 1089999768121016482) (lf 918844280784126024) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1966254) (lf 16912449571) (lf 1966254) (lf 1966254)) (node (lf 114912724033677) (lf 12080119860) (lf 114912724033677) (lf 114912724033677)) (node (lf 1117020816129425608) (lf 1130485979371716622) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 29139004465171) (lf 3326259) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669491) (lf 1008901984982138926) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426915254295) (lf 139654889193596) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192058031) (lf 1130533261996294212) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12819095695) (lf 3539297) (lf 12819095695) (lf 12819095695)) (node (lf 4362575917) (lf 1144031964036055126) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 9371729710346070769708) (lf 6510321693) (lf 6510321693)) (node (lf 139104933028021) (lf 9076861010750892507148) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 11074117765) (lf 1024123) (lf 9076861034940148318264) (lf 11074117765)) (node (lf 59926403964965) (lf 5637693456) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333745161) (lf 109961766567966) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443613413) (lf 1135019264605585484) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049483) (lf 3260681) (lf 95118293049483) (lf 95118293049483)) (node (lf 29140480991253) (lf 819744752982736926) (lf 29140480991253) (lf 29140480991253)) (node (lf 1958091) (lf 131953610063926) (lf 1958091) (lf 1958091)) (node (lf 68726792478797) (lf 1130494776001740822) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1237015) (lf 3375425) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 100066497396790) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 963856087936303132) (lf 1777753) (lf 1777753)) (node (lf 62129722695761) (lf 1130537661385048152) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1351843) (lf 3244397) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 10469212176) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 1008900880974118956) (lf 8523604055) (lf 8523604055)) (node (lf 69826975260727) (lf 6789149494732342476814) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1122439) (lf 16980484285) (lf 9076843038133824847960) (lf 1122439)) (node (lf 15906349229) (lf 548904) (lf 15906349229) (lf 15906349229)) (node (lf 128106595131529) (lf 14362001448) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908967) (lf 137997836312584) (lf 1908967) (lf 1908967))) (node (node (lf 25840603766799) (lf 3326231) (lf 25840603766799) (lf 25840603766799)) (node (lf 103916265447589) (lf 98966985670696) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192721) (lf 123158724870216) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104127639757) (lf 1044925283906158628) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 963870386419851410) (lf 3260747) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12416630964) (lf 131948912074816) (lf 12416630964) (lf 12416630964)) (node (lf 1117015867454570696) (lf 819750793317302312) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16175145169) (lf 6789140484234552836104) (lf 16175145169) (lf 16175145169))) (node (node (lf 810742502000967812) (lf 3277173) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17114325151) (lf 17046683664) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348696) (lf 819754093865517108) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 136905775308983) (lf 7674584206371291693076) (lf 136905775308983) (lf 136905775308983))))) (node (node (node (node (lf 77978150488493595035746308) (lf 66528306077785) (lf 9076861023945032040484) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 3473789) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907571875973) (lf 109956800512016) (lf 125907571875973) (lf 125907571875973)) (node (lf 942115) (lf 8265105215404137693238) (lf 942115) (lf 942115))) (node (node (lf 109960357789828) (lf 17114734817) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040452263) (lf 14362001443) (lf 16040452263) (lf 16040452263)) (node (lf 59928551661581) (lf 100067235512366) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807456308923179341512744) (lf 1130534357481406472) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1543675923) (lf 3457321) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 1008900885470511148) (lf 30239992635415) (lf 30239992635415)) (node (lf 46734814781461) (lf 136353804124246) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826572574823) (lf 1130522266074546232) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14832607389) (lf 3359067) (lf 14832607389) (lf 14832607389)) (node (lf 1564851) (lf 123151745450051) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 963882476215304232) (lf 1827019) (lf 1827019)) (node (lf 66528305913909) (lf 8707601870102859120652) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 4630585349) (lf 16712114409) (lf 8781587028970692018232) (lf 4630585349)) (node (lf 3020251147) (lf 86865915133968) (lf 3020251147) (lf 3020251147)) (node (lf 15503908999) (lf 117658213859356) (lf 15503908999) (lf 15503908999)) (node (lf 7047258181) (lf 9371864833728054919240) (lf 7047258181) (lf 7047258181))) (node (node (lf 42332338626571) (lf 3293443) (lf 42332338626571) (lf 42332338626571)) (node (lf 3557187603) (lf 17046986878) (lf 3557187603) (lf 3557187603)) (node (lf 130305886822541) (lf 117659824472116) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 936833944174329870) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801187861) (lf 3408183) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669479) (lf 98966985769012) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 7895990175650529263644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114718443) (lf 972891879123910736) (lf 17114718443) (lf 17114718443))) (node (node (lf 15100797085) (lf 3260771) (lf 15100797085) (lf 15100797085)) (node (lf 4094074909) (lf 1117015863829921888) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 8855247897879028072492) (lf 8389369933) (lf 8389369933)) (node (lf 9298276040563618513076) (lf 6124994650483552600078) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 13221798021) (lf 2089211) (lf 8560262135479863541828) (lf 13221798021)) (node (lf 11068532857727317475340) (lf 131948912074768) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14564270277) (lf 123155906297886) (lf 14564270277) (lf 14564270277)) (node (lf 16443547813) (lf 9150666036628746534988) (lf 16443547813) (lf 16443547813))) (node (node (lf 112710479093893) (lf 3162383) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864357) (lf 89620801552414) (lf 64325255864357) (lf 64325255864357)) (node (lf 1958031) (lf 13422362688) (lf 1958031) (lf 1958031)) (node (lf 62129722662957) (lf 1130533258909286422) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 47832447049751) (lf 3506497) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772813353) (lf 1080963977066709046) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526963769431) (lf 1116979577059868702) (lf 66526963769431) (lf 66526963769431)) (node (lf 132507192107241) (lf 1130537662458789992) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1351717) (lf 3244399) (lf 1351717) (lf 1351717)) (node (lf 8523358271) (lf 11677319184) (lf 8523358271) (lf 8523358271)) (node (lf 1843423) (lf 9371909854331165917228) (lf 1843423) (lf 1843423)) (node (lf 113039213253971786519593046) (lf 8560036925811680657422) (lf 113039213253971786519593046) (lf 113039213253971786519593046)))) (node (node (node (lf 11208417415) (lf 69826975227999) (lf 9076861061328427384936) (lf 11208417415)) (node (lf 130303739076749) (lf 11677319203) (lf 130303739076749) (lf 130303739076749)) (node (lf 12175328511995280900106) (lf 16912449576) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040911015) (lf 1130481580922486792) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911371) (lf 3490077) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025317) (lf 109955995164712) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027432137) (lf 139651399532616) (lf 14027432137) (lf 14027432137)) (node (lf 132507057823917) (lf 1130537657895387172) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 237595) (lf 3457357) (lf 237595) (lf 237595)) (node (lf 16644513974) (lf 139646432993344) (lf 16644513974) (lf 16644513974)) (node (lf 1117015867454570696) (lf 900819985864507432) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7986896947) (lf 6789149491433807593480) (lf 7986896947) (lf 7986896947))) (node (node (lf 8412526040113556504708) (lf 3211639) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926223028284) (lf 94563637493776) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101321425) (lf 8855337974269622157364) (lf 15101321425) (lf 15101321425)) (node (lf 140204310323383) (lf 7674593214670058078230) (lf 140204310323383) (lf 140204310323383))))) (node (node (node (node (lf 1335429) (lf 13872496543863466164280) (lf 8707691956389057855526) (lf 1335429)) (node (lf 31338833174537) (lf 3383707) (lf 31338833174537) (lf 31338833174537)) (node (lf 1026932878649892996) (lf 1135019264605519888) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1990885) (lf 1144026463994478656) (lf 1990885) (lf 1990885))) (node (node (lf 13422895236) (lf 16712081633) (lf 13422895236) (lf 13422895236)) (node (lf 96218744414351) (lf 15033720928) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 11677630510) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835915977) (lf 1130511268005314572) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10134659219) (lf 3326251) (lf 10134659219) (lf 10134659219)) (node (lf 65425170161703) (lf 1135001675037114412) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327135043605) (lf 136354475212896) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826438291503) (lf 1130537659237564472) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1302559) (lf 3539291) (lf 1302559) (lf 1302559)) (node (lf 1466523) (lf 139648916504660) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 1144026463994478632) (lf 1728667) (lf 1728667)) (node (lf 112434676557187077582389332) (lf 7969822179145682452492) (lf 112434676557187077582389332) (lf 112434676557187077582389332)))) (node (node (node (lf 2483200005) (lf 136905641238713) (lf 8781623057767711047736) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 95662008287248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 138548935098396) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 9150548940839411433544) (lf 7315693605) (lf 7315693605))) (node (node (lf 42332338626565) (lf 3416479) (lf 42332338626565) (lf 42332338626565)) (node (lf 12148170899) (lf 85767544659996) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 138550545711156) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960235) (lf 1130493676355878932) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182981059645083369476) (lf 3277113) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135801968418967) (lf 963869287243235380) (lf 135801968418967) (lf 135801968418967)) (node (lf 14564384919) (lf 9150395794262824747036) (lf 14564384919) (lf 14564384919)) (node (lf 140203773452463) (lf 1130533262801600592) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 15033680028) (lf 3211625) (lf 15033680028) (lf 15033680028)) (node (lf 8389107741) (lf 1117024659922944112) (lf 8389107741) (lf 8389107741)) (node (lf 16980386013) (lf 1135001672419377196) (lf 16980386013) (lf 16980386013)) (node (lf 1135043461982748852) (lf 7969669057857863204878) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 1543577607) (lf 68727329366077) (lf 8707836094666878156880) (lf 1543577607)) (node (lf 11611234445) (lf 138546787147792) (lf 11611234445) (lf 11611234445)) (node (lf 15638077641) (lf 139648580960286) (lf 15638077641) (lf 15638077641)) (node (lf 7449944167) (lf 1144031961552699476) (lf 7449944167) (lf 7449944167))) (node (node (lf 918820095354028164) (lf 3490065) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93091568025198314593337364) (lf 1008895937332641822) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843418185) (lf 15033172032) (lf 62127843418185) (lf 62127843418185)) (node (lf 68726792429645) (lf 1130494776941264932) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10256777044239291965446) (lf 3195205) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 66524279136297) (lf 112161125400640) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769417) (lf 900806792530427934) (lf 66526963769417) (lf 66526963769417)) (node (lf 16175194345) (lf 1108015258624950299) (lf 16175194345) (lf 16175194345))) (node (node (lf 88255274414894044227608610) (lf 3375473) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228243487) (lf 13422362640) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 7379517380278345973806) (lf 17114587351) (lf 17114587351)) (node (lf 140204444672243) (lf 9076545759876487626766) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 22541129293831) (lf 14093884496544902398014) (lf 22541129293831) (lf 22541129293831)) (node (lf 61026049810471) (lf 12080144436) (lf 61026049810471) (lf 61026049810471)) (node (lf 1925323) (lf 100067101294636) (lf 1925323) (lf 1925323)) (node (lf 1908841) (lf 1130493675550572552) (lf 1908841) (lf 1908841))) (node (node (lf 10671480967) (lf 3473695) (lf 10671480967) (lf 10671480967)) (node (lf 134702322458773) (lf 117658683621416) (lf 134702322458773) (lf 134702322458773)) (node (lf 16174948553) (lf 131955086458956) (lf 16174948553) (lf 16174948553)) (node (lf 139104127590605) (lf 936839992360697894) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1269907) (lf 3342675) (lf 1269907) (lf 1269907)) (node (lf 499739) (lf 1144024264971190339) (lf 499739) (lf 499739)) (node (lf 761883) (lf 1144014369366392872) (lf 761883) (lf 761883)) (node (lf 16443662515) (lf 7969822176946659196936) (lf 16443662515) (lf 16443662515))) (node (node (lf 88858040197222780681601030) (lf 3309943) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 614467) (lf 98960341893136) (lf 614467) (lf 614467)) (node (lf 15101272273) (lf 8855355988668131672116) (lf 15101272273) (lf 15101272273)) (node (lf 9372063017957968363702) (lf 7969741127546529169444) (lf 9372063017957968363702) (lf 9372063017957968363702)))))) (node (node (node (node (node (lf 155653) (lf 2039929) (lf 7969930278730879074340) (lf 155653)) (node (lf 100617059360903) (lf 3506553) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115943860034904130) (lf 109955995140112) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 827459) (lf 1135006070466052148) (lf 827459) (lf 827459))) (node (node (lf 9740061023700435124228) (lf 17114718399) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11142328842320922066958) (lf 13422362659) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928551710789) (lf 117659287601196) (lf 59928551710789) (lf 59928551710789)) (node (lf 66527500738633) (lf 936833943771676680) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 44531361898509) (lf 3326245) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857884217955877012) (lf 810742501865848876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 15033172052) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167084) (lf 1130533259983028262) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10478164998020038606868) (lf 3424599) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1007679) (lf 1008918477656555596) (lf 1007679) (lf 1007679)) (node (lf 104576584825608356753915930) (lf 109956800512040) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2007157) (lf 7969930263337716285448) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1335435) (lf 136905775554745) (lf 8560262118987189125158) (lf 1335435)) (node (lf 57727112224777) (lf 3539327) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646727) (lf 95667980976156) (lf 1646727) (lf 1646727)) (node (lf 1990891) (lf 1117010363385823296) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 139654621692128) (lf 9597722763) (lf 9597722763)) (node (lf 1425580) (lf 16643981347) (lf 1425580) (lf 1425580)) (node (lf 130305886871693) (lf 138550143057966) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150666052579048063176) (lf 1130533258238197772) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14161436819) (lf 3359023) (lf 14161436819) (lf 14161436819)) (node (lf 93696104703966975552176150) (lf 918829992434565166) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 139654083887216) (lf 1761367) (lf 1761367)) (node (lf 16175194347) (lf 972885279906660420) (lf 16175194347) (lf 16175194347))) (node (node (lf 10551960982613777399822) (lf 3473761) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9224227824150015983770) (lf 1117010366271782998) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321749) (lf 1144052852273938472) (lf 6510321749) (lf 6510321749)) (node (lf 136905641320629) (lf 8707836057283482812428) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 11074084997) (lf 136904835801273) (lf 9003056044246666379320) (lf 11074084997)) (node (lf 15772016811) (lf 109955995164688) (lf 15772016811) (lf 15772016811)) (node (lf 57730333810761) (lf 98966650126366) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443580645) (lf 1008918473160163404) (lf 16443580645) (lf 16443580645))) (node (node (lf 80999653353768227677749252) (lf 3178761) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8929043885775664726162) (lf 774708756708950046) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1958097) (lf 12214501430) (lf 1958097) (lf 1958097)) (node (lf 1941613) (lf 1130531059751780372) (lf 1941613) (lf 1941613))) (node (node (lf 98966046916740) (lf 3506491) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653869361651925158) (lf 1116991674574110772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967038103) (lf 9298059818845317169180) (lf 14967038103) (lf 14967038103)) (node (lf 62129856946281) (lf 1130531064315183192) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 319523) (lf 3359083) (lf 319523) (lf 319523)) (node (lf 16980091053) (lf 1144050655733727352) (lf 16980091053) (lf 16980091053)) (node (lf 6510338135) (lf 918828887621337132) (lf 6510338135) (lf 6510338135)) (node (lf 69827109511223) (lf 9076473702282449567758) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 9597689991) (lf 114852565098911132447113276) (lf 9076843033735778336848) (lf 9597689991)) (node (lf 11611185293) (lf 10940039198) (lf 11611185293) (lf 11611185293)) (node (lf 119311039013061) (lf 524328) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986798631) (lf 9150593984532266614870) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171471) (lf 3211543) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 1144003926154002462) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192777) (lf 112163608428616) (lf 62128917192777) (lf 62128917192777)) (node (lf 110016382146554406048989228) (lf 936838890701586468) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118209782210711) (lf 3408201) (lf 118209782210711) (lf 118209782210711)) (node (lf 11511308765289750364200) (lf 123156241842240) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 136904298930391) (lf 810742494416699432) (lf 136904298930391) (lf 136904298930391)) (node (lf 1974509) (lf 1130538762373087342) (lf 1974509) (lf 1974509))) (node (node (lf 125906229502117) (lf 3391859) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325175) (lf 16107044880) (lf 17114325175) (lf 17114325175)) (node (lf 1843297) (lf 963865983540953134) (lf 1843297) (lf 1843297)) (node (lf 140204444672183) (lf 8781587005880947834894) (lf 140204444672183) (lf 140204444672183))))) (node (node (node (node (lf 548871) (lf 66528440295513) (lf 9002947946860493013028) (lf 548871)) (node (lf 1035927981531652258) (lf 3391869) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681115943859833552900) (lf 138546787123216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843811) (lf 9150485880549023481910) (lf 843811) (lf 843811))) (node (node (lf 9740205152083120300038) (lf 17114833121) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11745452175) (lf 13690830915) (lf 11745452175) (lf 11745452175)) (node (lf 51132727140365) (lf 138550008840236) (lf 51132727140365) (lf 51132727140365)) (node (lf 66527500509225) (lf 1044920334828765192) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1225023080250851336) (lf 3260711) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 31339772698647) (lf 94563637682220) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 17046683732) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 1130511270958104632) (lf 1957999) (lf 1957999))) (node (node (lf 14832345237) (lf 3277145) (lf 14832345237) (lf 14832345237)) (node (lf 1548467) (lf 1117004868713644108) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 1135017065582231592) (lf 2056413) (lf 2056413)) (node (lf 68727329415221) (lf 6789041407241773760524) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 872488965) (lf 136905775456473) (lf 7969930289725995352120) (lf 872488965)) (node (lf 10920940896786378440712) (lf 1335312) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1892567) (lf 109961632350236) (lf 1892567) (lf 1892567)) (node (lf 1876069) (lf 8855355999663247949896) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3195139) (lf 1155085) (lf 1155085)) (node (lf 1966252) (lf 16912769148) (lf 1966252) (lf 1966252)) (node (lf 121510062301325) (lf 109963242962996) (lf 121510062301325) (lf 121510062301325)) (node (lf 1117024664621465800) (lf 1130493675953225742) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 46731190509587) (lf 3375413) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015777091751) (lf 1080959575597277230) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426781003799) (lf 7895918118056491204636) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114734831) (lf 1130534361507938372) (lf 17114734831) (lf 17114734831))) (node (node (lf 14966841503) (lf 3162467) (lf 14966841503) (lf 14966841503)) (node (lf 4362575901) (lf 1144031961552699459) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 810742495222071340) (lf 6241820749) (lf 6241820749)) (node (lf 136905641205941) (lf 9076870017950147264524) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 13221601413) (lf 1040507) (lf 9076897063737167347768) (lf 13221601413)) (node (lf 59926403915789) (lf 117658683621392) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101532535098593321028) (lf 112160789856286) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15906676933) (lf 1144026463994544204) (lf 15906676933) (lf 15906676933))) (node (node (lf 112710479093899) (lf 3293449) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987412517) (lf 89620801388574) (lf 64324987412517) (lf 64324987412517)) (node (lf 1663119) (lf 136351656640566) (lf 1663119) (lf 1663119)) (node (lf 68726792478765) (lf 1130504671606538262) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 30238650327059) (lf 3408193) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653868811560468630) (lf 918834390481076278) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 9150548916650155622428) (lf 53332287348821) (lf 53332287348821)) (node (lf 1657386792662171728) (lf 1130538760896692312) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1368227) (lf 3309933) (lf 1368227) (lf 1368227)) (node (lf 4362592311) (lf 10603446288) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 1080958476085788716) (lf 6376054815) (lf 6376054815)) (node (lf 69826975162455) (lf 7231871352502177021966) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 10134610055) (lf 16980353213) (lf 9076861052532334362712) (lf 10134610055)) (node (lf 15906218125) (lf 11543085091) (lf 15906218125) (lf 15906218125)) (node (lf 128107668971721) (lf 15033172008) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257831) (lf 138002668584987) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603750411) (lf 3375389) (lf 25840603750411) (lf 25840603750411)) (node (lf 103916265447573) (lf 100066497314856) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716473473078755400) (lf 131954818023496) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104127639725) (lf 1130531060825522212) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 963870385950048390) (lf 3293515) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136351858475188) (lf 138549404860480) (lf 136351858475188) (lf 136351858475188)) (node (lf 123159866687688) (lf 900815587817930792) (lf 123159866687688) (lf 123159866687688)) (node (lf 1974481) (lf 7674584199774221926408) (lf 1974481) (lf 1974481))) (node (node (lf 1026919682631049378) (lf 3309941) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1441187619047702584) (lf 900806791724777488) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 98961684168756) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204310421719) (lf 8560226080294565445652) (lf 140204310421719) (lf 140204310421719))))) (node (node (node (node (lf 1106053) (lf 66528306077753) (lf 7674674288259443916838) (lf 1106053)) (node (lf 31338833174565) (lf 3506557) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907840311429) (lf 1080973869248479248) (lf 125907840311429) (lf 125907840311429)) (node (lf 106994141370981130044981282) (lf 9150593966940080570422) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 109960357789828) (lf 16980582641) (lf 109960357789828) (lf 109960357789828)) (node (lf 12819226767) (lf 14362632278) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114947140) (lf 11677466670) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751456828358694338600) (lf 1130537656016338952) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3422724115) (lf 3195179) (lf 3422724115) (lf 3422724115)) (node (lf 65424633258023) (lf 1080958476085649452) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327403610181) (lf 138552827412566) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856897071) (lf 1130531062167699512) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 103914386137229) (lf 3391835) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564843) (lf 131952334995540) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 1080976068271767592) (lf 2056415) (lf 2056415)) (node (lf 68727329300565) (lf 6789149493632830849036) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 1409392645) (lf 16712114393) (lf 9002947957855609290808) (lf 1409392645)) (node (lf 7181017131) (lf 10939072528) (lf 7181017131) (lf 7181017131)) (node (lf 126458200129670) (lf 123155772080156) (lf 126458200129670) (lf 126458200129670)) (node (lf 7047258149) (lf 1080973869248577608) (lf 7047258149) (lf 7047258149))) (node (node (lf 24740957888523) (lf 3318163) (lf 24740957888523) (lf 24740957888523)) (node (lf 7717969971) (lf 17046683715) (lf 7717969971) (lf 7717969971)) (node (lf 8707854109071898132676) (lf 123157382692916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960523) (lf 1130517865209397262) (lf 7449960523) (lf 7449960523))) (node (node (lf 46732801122309) (lf 3424567) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802102669463) (lf 918833290969448500) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384979) (lf 9297942725255005323292) (lf 14564384979) (lf 14564384979)) (node (lf 140203773485231) (lf 1130522267685158992) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1294492) (lf 3309923) (lf 1294492) (lf 1294492)) (node (lf 8389107765) (lf 1135030262339436640) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 9297969755648862617644) (lf 6241755165) (lf 6241755165)) (node (lf 1135043461982863540) (lf 6789077437138304417806) (lf 1135043461982863540) (lf 1135043461982863540)))) (node (node (node (lf 7231862348606289805445) (lf 2056435) (lf 8707836088069808390212) (lf 7231862348606289805445)) (node (lf 11068532865973856059404) (lf 136350381572112) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15638012101) (lf 131951999451166) (lf 15638012101) (lf 15638012101)) (node (lf 15369543845) (lf 9298276018015710412876) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835717) (lf 3244303) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864341) (lf 86867056287774) (lf 64325255864341) (lf 64325255864341)) (node (lf 1071978771065159822) (lf 13690830912) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 68727060930637) (lf 1130534358420930582) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10256632915856606773254) (lf 3522881) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 66524279136309) (lf 1116992774085738550) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287332425) (lf 7379472335485979164702) (lf 53332287332425) (lf 53332287332425)) (node (lf 16175194349) (lf 1130538761970434152) (lf 16175194349) (lf 16175194349))) (node (node (lf 29140078370853) (lf 3285391) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309039) (lf 12080021520) (lf 4228309039) (lf 4228309039)) (node (lf 17114603743) (lf 9150593961442522431532) (lf 17114603743) (lf 17114603743)) (node (lf 113039213253971786519593014) (lf 8707610878401625505806) (lf 113039213253971786519593014) (lf 113039213253971786519593014)))) (node (node (node (lf 1237127) (lf 69826975227967) (lf 9076897090125446414440) (lf 1237127)) (node (lf 8707709974640019669132) (lf 11678277678) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679563) (lf 17046683688) (lf 1679563) (lf 1679563)) (node (lf 2023655) (lf 1130484879457419272) (lf 2023655) (lf 2023655))) (node (node (lf 10671480971) (lf 3522845) (lf 10671480971) (lf 10671480971)) (node (lf 134702591025301) (lf 112155286634531) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206733) (lf 13690896460) (lf 15101206733) (lf 15101206733)) (node (lf 139104396091597) (lf 1130538757407031332) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 253979) (lf 3490125) (lf 253979) (lf 253979)) (node (lf 16644513972) (lf 109956800512067) (lf 16644513972) (lf 16644513972)) (node (lf 136354476007624) (lf 1080963973643681832) (lf 136354476007624) (lf 136354476007624)) (node (lf 111830139851395719213236274) (lf 7674593206973476683784) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1368103) (lf 3228023) (lf 1368103) (lf 1368103)) (node (lf 175926223028280) (lf 1135001672419213328) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843423) (lf 9150485879449511854132) (lf 1843423) (lf 1843423)) (node (lf 140204310192311) (lf 9076861016248450646038) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 1138823) (lf 13872496543863466033208) (lf 8781478932684030279718) (lf 1138823)) (node (lf 57728185999399) (lf 3408255) (lf 57728185999399) (lf 57728185999399)) (node (lf 125357748953220) (lf 138546787287056) (lf 125357748953220) (lf 125357748953220)) (node (lf 1876131) (lf 131948912214080) (lf 1876131) (lf 1876131))) (node (node (lf 1138699) (lf 1144052860462170336) (lf 1138699) (lf 1138699)) (node (lf 131403384971431) (lf 15033172035) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114897932) (lf 117659421818926) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905372803301) (lf 1130517865075179532) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12013707411) (lf 3375405) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 1144008874291871788) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632900) (lf 138553498501216) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13503584177088541573222) (lf 1130538758749208632) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 34636696838159) (lf 3318163) (lf 34636696838159) (lf 34636696838159)) (node (lf 2056371) (lf 139646433132611) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 117653516222504) (lf 2056395) (lf 2056395)) (node (lf 112434676557187077582389300) (lf 8707691942095406694412) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 4630683653) (lf 136905641107641) (lf 9002983986652628320312) (lf 4630683653)) (node (lf 11745468587) (lf 98966985670672) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 139648446742556) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 9371909869724328706120) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957921293) (lf 3449251) (lf 24740957921293) (lf 24740957921293)) (node (lf 16308936883) (lf 1080953531236483100) (lf 16308936883) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 139650057355316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 1130494775867523092) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339626131) (lf 3309881) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642742935) (lf 963869282075697204) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415255) (lf 9297969746852769595420) (lf 135804250415255) (lf 135804250415255)) (node (lf 16040911023) (lf 1130534362313244752) (lf 16040911023) (lf 16040911023))) (node (node (lf 1835166) (lf 3228009) (lf 1835166) (lf 1835166)) (node (lf 12685058221) (lf 1117024657037197379) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 7527172396562072010796) (lf 15101304989) (lf 15101304989)) (node (lf 2023543) (lf 8559964868217642598414) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617319431) (lf 14020088513050675347548) (lf 8781623070961850581072) (lf 2617319431)) (node (lf 15906218155) (lf 139648916504592) (lf 15906218155) (lf 15906218155)) (node (lf 14027399305) (lf 11543085096) (lf 14027399305) (lf 14027399305)) (node (lf 7986815079) (lf 1117015860944044116) (lf 7986815079) (lf 7986815079))) (node (node (lf 918828891447050372) (lf 3522833) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593222676) (lf 1080953531370700830) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 44535388905489) (lf 16107044928) (lf 44535388905489) (lf 44535388905489)) (node (lf 68726792429613) (lf 1130504672546062372) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 100615985488019) (lf 3227973) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953542185) (lf 112155286855744) (lf 35737953542185) (lf 35737953542185)) (node (lf 12691792317210438565960) (lf 9150485867354883948574) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1974511) (lf 1108015261108060268) (lf 1974511) (lf 1974511))) (node (node (lf 88255274378863047984037892) (lf 3408241) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341871) (lf 13690830864) (lf 8523341871) (lf 8523341871)) (node (lf 14967038111) (lf 8264961095818015064110) (lf 14967038111) (lf 14967038111)) (node (lf 136905775538391) (lf 7674674275065304383502) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 40133315338247) (lf 14093884496544365527102) (lf 40133315338247) (lf 40133315338247)) (node (lf 34637770711055) (lf 12215148598) (lf 34637770711055) (lf 34637770711055)) (node (lf 1663115) (lf 11543248940) (lf 1663115) (lf 1663115)) (node (lf 66528037642343) (lf 747682759421771784) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11745222791) (lf 3490079) (lf 11745222791) (lf 11745222791)) (node (lf 6936804533563976614036) (lf 136350381572136) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16175079633) (lf 136353133035596) (lf 16175079633) (lf 16175079633)) (node (lf 139104127590573) (lf 1130517866820010022) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1269899) (lf 3391829) (lf 1269899) (lf 1269899)) (node (lf 1007677) (lf 112155823800355) (lf 1007677) (lf 1007677)) (node (lf 778323) (lf 109955995140136) (lf 778323) (lf 778323)) (node (lf 16577880275) (lf 8560117987306438590472) (lf 16577880275) (lf 16577880275))) (node (node (lf 88859811120685952419553314) (lf 3342711) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 680003) (lf 98961684070416) (lf 680003) (lf 680003)) (node (lf 1843417) (lf 9150503893848021368884) (lf 1843417) (lf 1843417)) (node (lf 9372063017957968232630) (lf 8560036937906308562980) (lf 9372063017957968232630) (lf 9372063017957968232630)))))) (node (node (node (node (node (lf 286725) (lf 66528440393833) (lf 8560226089090658467876) (lf 286725)) (node (lf 127005875364007) (lf 3187075) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926090784102505085681668) (lf 112155286831120) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827427) (lf 9298239976024551850036) (lf 827427) (lf 827427))) (node (node (lf 9740205138888510980100) (lf 9408965512754617893054) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11142328850567594852366) (lf 13422362691) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 42336231399437) (lf 123156845821996) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642313) (lf 1130517864806744072) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 44531361898505) (lf 3162407) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857885867424645268) (lf 819749701120606252) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 16107044948) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368015970476) (lf 1130534359494672422) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10478164998020038606860) (lf 3490135) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 417835) (lf 1008918473160097859) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 963880277192015912) (lf 1827037) (lf 1827037)) (node (lf 68727597867123) (lf 8560226073697495678984) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 1335443) (lf 16712130793) (lf 9076861025044543668262) (lf 1335443)) (node (lf 57728185999369) (lf 1335363) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503909065) (lf 98966515908636) (lf 15503909065) (lf 15503909065)) (node (lf 1925283) (lf 1135039055815114816) (lf 1925283) (lf 1925283))) (node (node (lf 11476770955) (lf 138555110064352) (lf 11476770955) (lf 11476770955)) (node (lf 16107552940) (lf 16644333688) (lf 16107552940) (lf 16107552940)) (node (lf 121510062301381) (lf 139649654702126) (lf 121510062301381) (lf 121510062301381)) (node (lf 1117024664621465828) (lf 1130538755796418572) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 7748434236364146507923) (lf 3457327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 918829986596020270) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106587159) (lf 138555109113976) (lf 48934106587159) (lf 48934106587159)) (node (lf 132507192090799) (lf 1130522266879852612) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671546511) (lf 3490145) (lf 10671546511) (lf 10671546511)) (node (lf 1548349) (lf 1117010363385823299) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 7379481350381815316524) (lf 6510321741) (lf 6510321741)) (node (lf 139104664576181) (lf 9002983962463372509196) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 13221568645) (lf 9187586568371679461560) (lf 9076843020541638803512) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 112161125400592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852041) (lf 100066161770526) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241477) (lf 1080976068271833164) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000833945388945089052676) (lf 3211529) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 783715955963707422) (lf 1482805) (lf 1482805)) (node (lf 1712271) (lf 117659958689846) (lf 1712271) (lf 1712271)) (node (lf 68727060930667) (lf 1130533258775068692) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 810733704834072708) (lf 3522875) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 1116991671687995444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577650839) (lf 918820091528314908) (lf 16577650839) (lf 16577650839)) (node (lf 62129856946257) (lf 1130533263338471512) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 352291) (lf 3178861) (lf 352291) (lf 352291)) (node (lf 16980091037) (lf 1144050653250650179) (lf 16980091037) (lf 16980091037)) (node (lf 8523620447) (lf 8265060173910305767468) (lf 8523620447) (lf 8523620447)) (node (lf 66528440148023) (lf 6125057700878335901710) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 10134560903) (lf 16980549869) (lf 9076861048134287851600) (lf 10134560903)) (node (lf 15906218149) (lf 10603749406) (lf 15906218149) (lf 15906218149)) (node (lf 128107132035269) (lf 13422362664) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 9150666042126304673878) (lf 16040927463) (lf 16040927463))) (node (node (lf 17043571204107) (lf 3277079) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702322573477) (lf 94560953106467) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750363153) (lf 13422461000) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057873101) (lf 1130517866685792292) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 819742003734659206) (lf 3457353) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11511308769138242404392) (lf 123151745310784) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 136903762043081) (lf 918828887084204072) (lf 136903762043081) (lf 136903762043081)) (node (lf 16175177937) (lf 1130538762775740532) (lf 16175177937) (lf 16175177937))) (node (node (lf 125905692565637) (lf 3195253) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819226783) (lf 16643981328) (lf 12819226783) (lf 12819226783)) (node (lf 12986944728738600517712) (lf 1135002771931168814) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905775440087) (lf 9076734911060837531662) (lf 136905775440087) (lf 136905775440087))))) (node (node (node (node (lf 286739) (lf 66528440295481) (lf 9076734923155465437220) (lf 286739)) (node (lf 1035923583015338118) (lf 3416479) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907840344261) (lf 139646432968720) (lf 125907840344261) (lf 125907840344261)) (node (lf 942187) (lf 9371846809433940754486) (lf 942187) (lf 942187))) (node (node (lf 9740205152083120300036) (lf 17114800369) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12819226791) (lf 1335380) (lf 12819226791) (lf 12819226791)) (node (lf 59928820162573) (lf 139649520484396) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751488355205487820872) (lf 1130531058946473992) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1225023080250834952) (lf 3309863) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 65424767508519) (lf 963864889196724268) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309182611) (lf 123159664394326) (lf 16309182611) (lf 16309182611)) (node (lf 69826572574827) (lf 1130517868027969592) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12684861581) (lf 3293529) (lf 12684861581) (lf 12684861581)) (node (lf 1548459) (lf 1144026466477916236) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 1144024264971190312) (lf 1810587) (lf 1810587)) (node (lf 68727597867093) (lf 8707529812508821061644) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1409359877) (lf 136905775456441) (lf 8560226100085774745656) (lf 1409359877)) (node (lf 1400875) (lf 548880) (lf 1400875) (lf 1400875)) (node (lf 1761415) (lf 112160655638556) (lf 1761415) (lf 1761415)) (node (lf 7315726437) (lf 9150503904843137646664) (lf 7315726437) (lf 7315726437))) (node (node (lf 15944059559947) (lf 3219847) (lf 15944059559947) (lf 15944059559947)) (node (lf 1466419) (lf 16912449603) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 112162266251316) (lf 130306960629957) (lf 130306960629957)) (node (lf 1117024664621449416) (lf 1130494775464869902) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 46732801122323) (lf 3391797) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802505339063) (lf 1135002774548742190) (lf 135802505339063) (lf 135802505339063)) (node (lf 12618104422856315822162) (lf 900805692213231644) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140203907735727) (lf 1130537660042870852) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 105014031999119) (lf 3195235) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389140541) (lf 1080987066810892384) (lf 8389140541) (lf 8389140541)) (node (lf 8389369941) (lf 7527082324569524437036) (lf 8389369941) (lf 8389369941)) (node (lf 139104664461493) (lf 7674512145478718750734) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11074183301) (lf 1007731) (lf 7969930296323065118788) (lf 11074183301)) (node (lf 11068316684945203691532) (lf 117653516083216) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 99135754527527676485861384) (lf 10603888670) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676901) (lf 8855401037858544992332) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835723) (lf 3326217) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987412501) (lf 86865915412510) (lf 64324987412501) (lf 64324987412501)) (node (lf 1958111) (lf 138550679928886) (lf 1958111) (lf 1958111)) (node (lf 68727060930661) (lf 1130522263792844822) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 47830836371475) (lf 3440961) (lf 47830836371475) (lf 47830836371475)) (node (lf 1515577) (lf 963870386754863158) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 9371909845535072895004) (lf 66526426882133) (lf 66526426882133)) (node (lf 1657386792662138960) (lf 1130533264412213352) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1400995) (lf 3162479) (lf 1400995) (lf 1400995)) (node (lf 4362592303) (lf 327696) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 8855401020266358947884) (lf 8523603999) (lf 8523603999)) (node (lf 69826975162423) (lf 7674593210272011567118) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 11208351879) (lf 9335178535360133824700) (lf 9076870059731589120088) (lf 11208351879)) (node (lf 103915460010125) (lf 11544059948) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560262142083443753096) (lf 16107044904) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577847527) (lf 138004682096667) (lf 16577847527) (lf 16577847527))) (node (node (lf 9961376916589078724614) (lf 3391773) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134702859493557) (lf 10939269160) (lf 134702859493557) (lf 134702859493557)) (node (lf 12396644407632368042000) (lf 136352864600136) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 130307900154029) (lf 1130533259848810532) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 963870386419851398) (lf 3375437) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 136351858475188) (lf 138546787147840) (lf 136351858475188) (lf 136351858475188)) (node (lf 136354476007638) (lf 819754091852234792) (lf 136354476007638) (lf 136354476007638)) (node (lf 1990771) (lf 7969732104954111623176) (lf 1990771) (lf 1990771))) (node (node (lf 1026915284114751620) (lf 3342709) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1441187619047702584) (lf 109955994943504) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457315920) (lf 1116991671687970868) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 140204310421687) (lf 9076861015148939018260) (lf 140204310421687) (lf 140204310421687))))) (node (node (node (node (lf 1138821) (lf 66528305946681) (lf 7969822193439333613606) (lf 1138821)) (node (lf 22542605918217) (lf 3539325) (lf 22542605918217) (lf 22542605918217)) (node (lf 125358017413317) (lf 112155823800336) (lf 125358017413317) (lf 125358017413317)) (node (lf 1892581) (lf 9371954895824997842998) (lf 1892581) (lf 1892581))) (node (node (lf 109960357789828) (lf 16980582625) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040583343) (lf 14362001475) (lf 16040583343) (lf 16040583343)) (node (lf 100344237589254090412032012) (lf 109962840309806) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807751488355205487591464) (lf 1130538755527983112) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5570207763) (lf 3244331) (lf 5570207763) (lf 5570207763)) (node (lf 65424633258007) (lf 1116987276527599660) (lf 65424633258007) (lf 65424633258007)) (node (lf 48933972254741) (lf 139652339056726) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826572574767) (lf 1130533261190987832) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 121506572181645) (lf 3440987) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056383) (lf 131948912214083) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 1117004865827602472) (lf 1728715) (lf 1728715)) (node (lf 68727329300533) (lf 7231871351402665394188) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 2483134469) (lf 16712114361) (lf 9076734934150581715000) (lf 2483134469)) (node (lf 3154468875) (lf 94568939094032) (lf 3154468875) (lf 3154468875)) (node (lf 1646665) (lf 131951865233436) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 1117002666804412488) (lf 7852630117) (lf 7852630117))) (node (node (lf 15944059559941) (lf 3326211) (lf 15944059559941) (lf 15944059559941)) (node (lf 92487031301390908245950482) (lf 774708756574732316) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8117504253868195217548) (lf 131953475846196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960491) (lf 1130531059349127182) (lf 7449960491) (lf 7449960491))) (node (node (lf 10182836931262867980292) (lf 3178809) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 100617327796375) (lf 98966985932852) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967054551) (lf 9371729701549977747484) (lf 14967054551) (lf 14967054551)) (node (lf 16040943791) (lf 1044949473161969744) (lf 16040943791) (lf 16040943791))) (node (node (lf 15033680028) (lf 3342691) (lf 15033680028) (lf 15033680028)) (node (lf 4094009373) (lf 1144037461594194016) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 8264961094718503436332) (lf 8389369885) (lf 8389369885)) (node (lf 1117027414004498612) (lf 7231799294908138962958) (lf 1117027414004498612) (lf 1117027414004498612)))) (node (node (node (lf 1105927) (lf 2056427) (lf 9076861041537218084932) (lf 1105927)) (node (lf 11068532865973856010252) (lf 136347495456784) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 13490495625) (lf 136350046027806) (lf 13490495625) (lf 13490495625)) (node (lf 9003074085041038983332) (lf 1080981565829988436) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552966797) (lf 3260687) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987297813) (lf 963859941058854942) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 688192) (lf 1712209) (lf 1712209)) (node (lf 68727060930605) (lf 1130537656955863062) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10256777031044682629126) (lf 3547567) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35737953558569) (lf 1135007172595253302) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526963769429) (lf 7379481342685233922078) (lf 66526963769429) (lf 66526963769429)) (node (lf 16175194349) (lf 1130534364192292972) (lf 16175194349) (lf 16175194349))) (node (node (lf 55528894341157) (lf 3309935) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228309023) (lf 12214255632) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 9372080991117006307372) (lf 15101321375) (lf 15101321375)) (node (lf 113039213253971786519461942) (lf 8781397854696597929998) (lf 113039213253971786519461942) (lf 113039213253971786519461942)))) (node (node (node (lf 1368199) (lf 14093884496544902529118) (lf 9076870070726705397868) (lf 1368199)) (node (lf 1433647) (lf 11677491246) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 95669054717996) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 1130485978969063432) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222795) (lf 3359007) (lf 11745222795) (lf 11745222795)) (node (lf 103915996881045) (lf 112161125400616) (lf 103915996881045) (lf 103915996881045)) (node (lf 16174948557) (lf 117661435084876) (lf 16174948557) (lf 16174948557)) (node (lf 139104396091565) (lf 1130504672680280102) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1286299) (lf 3539277) (lf 1286299) (lf 1286299)) (node (lf 516157) (lf 1008916278633300040) (lf 516157) (lf 516157)) (node (lf 778333) (lf 1116992771199516712) (lf 778333) (lf 778333)) (node (lf 16577896691) (lf 7969741112153366380552) (lf 16577896691) (lf 16577896691))) (node (node (lf 30239724216359) (lf 3252619) (lf 30239724216359) (lf 30239724216359)) (node (lf 175926223011896) (lf 95661806960656) (lf 175926223011896) (lf 175926223011896)) (node (lf 15101305049) (lf 9298059832039456702516) (lf 15101305049) (lf 15101305049)) (node (lf 135805189939383) (lf 6789149506826970382372) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 1204359) (lf 13872496542763149099064) (lf 9076626837863919976486) (lf 1204359)) (node (lf 57727112241161) (lf 3441023) (lf 57727112241161) (lf 57727112241161)) (node (lf 125358017388676) (lf 86871887822876) (lf 125358017388676) (lf 125358017388676)) (node (lf 1925351) (lf 136347495596096) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 139654890193136) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 16107044899) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323595) (lf 123156980039726) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789388489) (lf 972862741059141644) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14161191059) (lf 3391789) (lf 14161191059) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 1144008871808360492) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762089264516544363790356) (lf 139653010145376) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 110621361578709332567834670) (lf 936856480001851419) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 52228882882575) (lf 3375457) (lf 52228882882575) (lf 52228882882575)) (node (lf 1400987) (lf 1008923975214694486) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 138546787287080) (lf 1663131) (lf 1663131)) (node (lf 112434676557187077582258228) (lf 7969876222341210996748) (lf 112434676557187077582258228) (lf 112434676557187077582258228)))) (node (node (node (lf 4630814725) (lf 16712016089) (lf 9076770962947600744504) (lf 4630814725)) (node (lf 11611234443) (lf 100066497314832) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 10603528222) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564517) (lf 9298239987019668127816) (lf 7852564517) (lf 7852564517))) (node (node (lf 42333143965709) (lf 3482023) (lf 42333143965709) (lf 42333143965709)) (node (lf 12282388627) (lf 1116978477548462108) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 12214337590) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943819) (lf 1130504671472320532) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339626117) (lf 3359035) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802505322663) (lf 1008905283517022260) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577650899) (lf 7896026204447548293148) (lf 16577650899) (lf 16577650899)) (node (lf 17114718383) (lf 1130537660848177232) (lf 17114718383) (lf 17114718383))) (node (node (lf 1835164) (lf 3260777) (lf 1835164) (lf 1835164)) (node (lf 12685058205) (lf 1135039058432458864) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 900814489111822380) (lf 16980353229) (lf 16980353229)) (node (lf 69827109511283) (lf 8707538820807587446798) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 1543626759) (lf 14020088513050675347516) (lf 9002983999846767853648) (lf 1543626759)) (node (lf 130303739125925) (lf 139646432993296) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638143177) (lf 11677319208) (lf 15638143177) (lf 15638143177)) (node (lf 7047274535) (lf 1135030259721961556) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828892453707914) (lf 3195157) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101716973740197) (lf 1080950779504255006) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192781) (lf 16643981376) (lf 62128917192781) (lf 62128917192781)) (node (lf 68726792233005) (lf 1130511269615927332) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118208171532435) (lf 3260741) (lf 118208171532435) (lf 118208171532435)) (node (lf 66524816023605) (lf 10939433024) (lf 66524816023605) (lf 66524816023605)) (node (lf 12691900403601495457864) (lf 963857187447930910) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16175194321) (lf 1108015258960576620) (lf 16175194321) (lf 16175194321))) (node (node (lf 88255274414891845003001860) (lf 3457393) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341855) (lf 688144) (lf 8523341855) (lf 8523341855)) (node (lf 2089183) (lf 9371765740242601426990) (lf 2089183) (lf 2089183)) (node (lf 136905775538359) (lf 7674728318260832927758) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 40134925950983) (lf 115457101795695841518534718) (lf 40134925950983) (lf 40134925950983)) (node (lf 61026049777679) (lf 12214362166) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 109962706092076) (lf 1679437) (lf 1679437)) (node (lf 66527500755017) (lf 1130494775062216712) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11745353871) (lf 3178789) (lf 11745353871) (lf 11745353871)) (node (lf 9002857885867424759972) (lf 138549404860456) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085556937) (lf 138552156323916) (lf 123709085556937) (lf 123709085556937)) (node (lf 130307497500845) (lf 1130522264866586662) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1286173) (lf 3424597) (lf 1286173) (lf 1286173)) (node (lf 516147) (lf 112161125466188) (lf 516147) (lf 516147)) (node (lf 778315) (lf 112155286831144) (lf 778315) (lf 778315)) (node (lf 16577880243) (lf 7674728314962298044424) (lf 16577880243) (lf 16577880243))) (node (node (lf 88859811084653856798556166) (lf 3375481) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 1116991671687872528) (lf 1613893) (lf 1613893)) (node (lf 1843409) (lf 9298077846437966217268) (lf 1843409) (lf 1843409)) (node (lf 9150697582724241866934) (lf 7674674287159932289060) (lf 9150697582724241866934) (lf 9150697582724241866934)))))))
set_option maxRecDepth 524288 in
private def p35044 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4486028841ca22f199c3535113940e22a2506c3cf07dd22ee50688bb134217aa500ca11103a22f645e8a00a20f0ebc42f510587f21022865c30f1ae542ee0e181dc90bf212c42f506180ce024a42ec84b10b93f8e42a8fe29fe70fe4319843b08113f9e12e83a49fc71de42d04fdd8c6610fc34a4fdb86ca241c503893681c7046c0a040df81be005c0714fd98af217aa759c3cf1d6521de42687c310ed3f5e1dc86df10c53f4e1d785a90b8a3f462f6857987e612764d389a912a5126624c857909393f3e2d285550bcd3f162d986d5211d3f0e0b985eb0a3206120a1c1430032052204dc1cb008a194c17981f08133026c00a80989f83014420c48af802622bc4564fbf8bda21f47ded083133d3eee1f488869f73191c20b4fb58c921aa27d9c63503b93ec60e68331042101f63b682aa8017002c084805b00ba016402b807d1fe63ee4755c1cd0cf2083a03ec00b00b6017402c807d1f653aa641b88a480fb01f4005805b00b2131c2628fc080fb19e40e68057041e19e4005805b00b2015c1488eab1d5201f440291071f6e3ef47d88fb506660ca47e290f7101a201c7dd8fc30bf61db443488a69f6f1dac22d86ac9f6320644078fbb1f8a1164482c539086901f6148800b00f601f402d805918ce116c2288fbd1f6e196c86589050182124c7d88c5d04ce3efa7e6c1cd0cda083a7e3c1a722413bee3ec86030d29002e084807b00fa017402c805700163f1c77d8fcf1dfa3f8c7e5c1a702d2048c26684d10b4206f42de81b49f8f002c02e805900ae131c7e388051f9a3f747e98fcb1fa217ec22c85729f972014406881910263f6c7e58fd90cea1ddc19a87fe9f9b201429d85471fa23f6c40688091fa63f643b5845b21753f1e02c805d0016131c8918fc71fa217ec8824fc7898e0164005805d098a3f5c02b91231fba3f4c03d807d1f8e3f327f2c5a11fab048c2884fc78cb6017402c807b00fa003400086332196241434a849301823f1c4dd8fd504ce22bc63f8c8512b613e4205854d190d3f8e2108c669fbf0b041d24fdd88b63ebe33584349d6b0ae41a2400b80ae073433c800b041d3ace1d783f28017445c19b833d06820cc4894810900f601f402c829105260a2c7598eb51fba3f9c7f283a518ce1984005845308be3f7c7f1880f120a432c7e480c104c63172005c109225201641488eb5222e0cdc19e8eb305160e9403e807b18ce0a4c7f283411fce0cc47ee81cd015a3f844088c710016115435182ad078606fc61090f3017e31a2005c0591fc23f7403c8fe308de211c8308fc90016444c1638faf023641960288144a0c31944029826305f207ca81bd061205a40bc4069036a0c3418482c881120c9418640c880f20c124e64808938a25319e40e68057041e19e402b9123086a13ec27c84f30986131403d828f222e0d0419b888718d202fc0608c2118ba05dc1e190f710a2228a893c1cd0421449608d816ca247108403d807d18cd44862ff81bc910f214c443511f93aa24ea88ec1cb00a600a288dc41f09e61072889c2d10017002c000865b103218d48894fcd9f9a114463351198c9a12bc20f511780ae441a4e7ca07139d22d645a89eca22b130426185410b41444e34a81df222324044dd510f8caa014c20d510d834e059c0118100a2171dac1554fb3898e3eca480ca0912014426292855ea20f073486d510588b215b2881c2c706dd44061a88c60a1ff14ec22c8434a1fb04741d250fb809e438617d8144920b196c319800b0002438434a80c11386077445cc8b9120943e601480ab82fa02aa87bc28f05160e924c6c9d5131943d616a8e029f733ee41488ff2a1e716e423a84f5096d439e17386530ef61ee20b8c02302e123de87388f6a1e3214c10986730cee221a877c677042143b60908166a1d7046c0b350e9989206cc61550e79436267a872d0d30bd9438e0e686790425438632d90caa1bf275447049cb93ee272a86eca0912b5436e33c8210a1b3272c4fb895ca1af267c4c0ca1b1301435647789a0923f283c48f50d3a11a26824c3c9a9130d434645e8984a19f25844ce8902a19b16fc25e50818c2a42044ac50cb801a0004319840921931a54863c95b141226ea862c791076a2182861c6bb0e09277e4ef874c8d5f185c3fd46ad8d5a185c3574a1987ee28524efca191436276a45fc8bf13bd42ae1db90aaa183420c50550b7876642da85fc791195942f60e781d1074942ee32286aea17321441e2870110dd4276425909ca16f212c2db879110c1427e1e6909ea16b2534477ca0f11dd42ce85183ee91b7254c08588c19182236a497ca0f125d42c62a785070a4142be2838532a15b03540f1827493bb27743a850ab8b6e1b5c43150a98572429a6a2c3af075a3512853c23d077a0e92852c1730b6e0612851d08d1299428628885a09bb70f3c1e68ddaa13f0ac4191509d8b6e218284dc6510839426647f9097940e241a84aca25135b0fbc461c8c312a922ae45589ad0c29249e4f08926a1270a1c4ed892594362492848c11b0051423e3a6886313bb2774846ca0f1419422e0ba83d107e60694844c94b210f286c47b5085944623f64d488fca107286c50c5081940e26b283fc3f320fb286450d894aa0f70f3c479c3ad02e60fcc05e8953030e0fde46088f287eb0fdc1bb83f48be305cc2d583ad030917be2f885770bdd) (ReplayFast.packedGroup 6 0x403c4009002a3df479c802805d011a231c504895b119a267448791fb118a281c471893d061a0d9416391eea3d3479c802805d011a231c504895b119a267448791fb127a0714184820106ca1994163900f23ee33bc40091e8a3f701744028811102e403c80687770c8a1d648fcc309061a47b48f5c5471fe11d660e2866b0402198c805875911021a9421087f8832b40248f390050cd607340ca8fff04220ccc80791eb108231c28f5c805101247aa0cac1952011476628a8519200644847f54195832a47628f9c245074947b633584350ffe11543bb900323e640321b3c47b0d8506568f39005039a0c248f683671fe20cdc19e8195200611546334195806606540479131a262256a0cacee71dc60fe4019840b0812145c04784931fd623347c8811b133a012449e802906ca029c16383a5032a051a1b3c30923ce401402d808d118e233c46688c5141225244ce8a0712b626444fe893d11c60d9c1b282c723de47dc807852b0abe15840ad85a50b920f443ebcee5106640343b887d90fae19847df51f78cd61fac8fac823086a403422a900323e700cc8d351ef80b640148f7900307f200cc20584091002145c249900f1fd63e44295804902b204448f8c189028d47be22a8cee900300cc8d3900d0c8a20028f6d1e7200a201440b91eba01a19148f051e988aa400a8f3c66b08be10d429d85391fe2403c02d808d119e23344628949133a281c4ec89fd121e24f447191e31ff20714332831d0401478e0e691e30612436a8f1c66b08be10d429c900f23c606e47ff88451b1506e6335845f086a14ec7f8805b0a72403c29a85370a4a3b9c771836502b60564163819b02263fac8f387d90cc2402c26585a10bfa06340dc51e78ede1dc4806883923cb19143db51e3839a201410786ad04ee1d0c398900b0d661984390446980a211a28f0c66d23bf1da435351dd8cda3ec28edc881201547663369126a3af00ac01990030c8e11a6234841c983b307404651d58d66402a071c1890092038a8e9c2931f994746149820ea3830b1c1b2466f8cde01ac7b651ad886e0262337c66f043e01dc7fc466fa38219bc21b844b200a01dc03a80711ff23fc47e481031f22473480691ad1fd6473c8e88805100e403c29c85738bfa15ca8e8cfff12ab40144218954a327464c4884955a00a337c1fa85fd12aa346c4ab89ab0bdd473e186881505aa3f6c8c051cd802a426a337d00900ae01dc03a80711ff23fc47e4865f02063e448d68feb005e022c46788cd129226744e1890f0d2a1a4c402866ea397197c1868819230244bc8d951c1a01201ac8018f6d088600cc02b91c100ee01d47fc91c71fe147262fe856ea38f087c32f88050116233c4668949133a270c48786930cdf1d0c3a2866f20154716134825b0749470e19a8372a383400c0358f6d088600cc804805700ee3fe432f821f231646ca8d6c015003e46b28dfc68f237b09dc3a182aa8cdf0714100919503fe0c2480782770cde220489c91bb8c4a1d028dcc26d01ba11fc2599003006610228dac015003a18bc8da51b7a3661a548dad0090c6609b480184b301b946ce3178694a36300bc7f591af8236463401591ad831205028d5c1c50cbe18528d4c8670e0a18943d851a787f218f48d2c515081544a622b9128a347197411387d906ca1dbc16387b6a3431ddc328862aa33f145c205519d8aea10842b7519b80b60564002808aa33300cc04551978092062489b5195863a46028c9c94913861a428c8c43708a61a543199002a31f20644098fff05ea40328c6c031005a3e428c5c9c1011646264ce88cc869719d4035843486930d241c9834aa30f191441c86aaa30b191441d86aaa307017c04f8012a30307148b5517f808a45f60358096a2f70714187821d040244bc34b5179921623564fb88d4a2ef18848bac53b086945ce00a8168a2e3071410d916f83fe45b6600808aa2d7197c0318200a2d31ddc41287fe860f27544734303860e0e3418150db80ee436a6d6d1671be20ee46d65167875e0ea41d58db482df0104048801d01b905ae0b7801f02d51ed61ae87b4a2cb197431887710d1e26e450389f10fa9458e0e5804b03d51eee1e885c91fb11ed665c836319551c2e3dd861b0f691c1e38586190e0d458627f85b9097d457e42585b301823f5c36f8255142624864f089209c431e443c98e209247255c491515d84620a1a0f9c65503e5456e05280d89f471b6427180c11f4545561f08342a29718a40145063a29645548319058a2b3046c0b451578c2e18643a05155a29640ba8a9c64d09661c2a831c81720c5454681790330e8a40c28a7c9491385453632690c283bb070c01b824d03b9452e8a5905f102a40b28a5c819102640d28a4c11b0289451e0528100a28b029406e514390a6214445048018eee1eda3fec7fd0c4220028a0c677042544fe2dc841ea27b0e244ab8946926b280c49a513b8f8e1f0c66851398cde22043fd5137814a036a838ca0913cd41360e7823f005122161878200852f0a5c4428740a07f413440a8813207d4136826881920e127ae4ea89eaa26b0ae41d251339016202481c4c1d8402300684b88c497fb3074600878f17f930763c88793183944c650488c6a25f425c4dc4ec99e360b44764512d8a3a44ae508897f940625fa847c84b211d44a6023841ca24718ac42a877d0b41)) (q (ReplayFast.packedGroup 6 0x402c8fcc6b30dc90a2e334808100f60a2c7fc821b1ffe48c48fc524387f21914321900d20121dc48d390818d6642028fcd217200a3fe48078665243e400c1fc81c506e60c248fc827704062424504895b0816469c28b900d1fd6062417a8142a46319a490f900307f219ac1458ff904363ffc03d8ee71dc6484c4829009200a47dc4b0899d136a243c4eb92311f9246941568373247b0cac19791c4a34b07143a1875b2016198c13f86b3234a080c38f830910e21fea918c1c523f209dc14c900b0cc648c410151f98ed20aaa8f2c11302b145be16382ed05de3fac806851b022604ea145c66901023b9c77181cd0cda083c10883e123a60a2c805921f2006485c80291f923ca0cdc8b751e5a01e19847738ee323ca0ca48b7d16f074947967f8900f0a560c247ff834710220ae4160923d12c226744fd87d90ee2479291ed1a723cb479480651f98cda0734107828b04223b9c771922f22df09a4886c769055919a6334880180ba01648fc8ff88cd319a4807910d1ff245bc7c8918d02063f2491e8ff122da19940e281ff100208028b7d10d1ff219a4807923b22de3f248b68665038a07fc13b827f201649063ad82aaa47f06240da516fa47619a4807910d1ff219940e2923f1fe2069c8a3827722dd48e63359238a47f48ec91ec665038a0c748b68200a21b443491dc02b0066400c32391fea21b47ec8868f90a473117c8ba52018c8e01348ffc455083947ee08191f9a3c63f22886c08b243e400c1fc8fcd0cd6231c8868a09200a256c8d384090816403423f85170c8a3fac35381890546037a8f1c2911f9944364628a0711c623344ce893d119e25244fe89d90cd6117c8f19201201120061848277221919a633491ff10014616259841a983b016c0454801a01230747fc88010cd23b9c771802b00664634801864708aa10d420d853f0a8612c425185a090032414802805d100246147ff4801920a401402e808b118e2334504899d12b6243c49e91fb23f201740e2866904020d9433182c7201620043ad9003240f191c9035185a30a022a911c5d90b4148760d39146983b19a47738ee3039a2414802820f0422487c19c834120063fc4019805b0116231c504895b1002469c80686450eee1ec41e090f6920b19a422f8904832b401c0ca8c1d23ea488c90e9008a44747d460e8637201a20e441d90051ffe086c9118ff8a4670a3412e80a9048d48c61848372983b181c30091f52466403c9188ff9242201741878c1ca46348c480491f50ec219b431686a908aa48de80188330c7a403291ac4a10b4148ce41391f48fb71f6c3155231a3ea18dc905522d8612084a8fac66b245a18b48fa522f86720cfc1d2522da01218e44f6d21f2005065680389ed0329482622a86a893db27b4904921da43a484290dc05b24354876321821b1ff20734336820f0ec60a443548fc900b220fc8028455243a400a904d20913d948ae4a489fca45309dc1555225941226bc30a52138c8619a48fa49ed93da489490948b5916a2582913ca0713e148964f6883f200a488e33581cd041e0a447e48059243a400c910c4552433191c90c521d8066021c4638a0912b6469c90552198cd647863b486a886cf19ac773882f1ffe086c7fc81cd0422083c8e987eb0fbe0a2c21a86a106ce18aa4f6c66b2012485c802921f200600cc90c900f23c23fe402e821b1ffe48743b486a70c8a403440487710a2a469c4b0899d13da440c3d0521da01e19940e283f9200a0c243b486a70c32191480688090ee2469c4b0899d136a243c4fd861504061f54359827710e21d0480551e1a42e401433591e0a433487c8018033200a48747fc805d04363ffc90c91f6a43b19ac0e6921d0421487e335845523f947860e6820f05223f2402c91e0a43b40141a08ff100b647868f086470c8a400c806921b8066469c90cd131010d485e22f92158ed21ab2909cff9043648464208ffea41f000c078520d9fd6480e17a87b6a3b3191c80151d580920624053825b01b1469630d876f0d4e18543ad91d4832b401c9018194a21319ac884845520060fe401991a4a21310d48ec9108a407480c8029209011a231c504895b0cd6190c3b086a908aa400c01983f908161454905c833201948263b1866b0c861a9a442c1c500ba023e3328884811b0234000808ea40f1154352520586660842901c66b08be10d429d85391fe2403c02d808d119e23344628949133a281c4fe893d11c6480440288451ffe0c440dc52018c861d8435251ff8c8647d63b086a6a3d31ddc8f3c8670f610656803900923ce40140ca8ff900ba47a47ff808d108246168c288c71412256c8fa91ff1b1546164638a0912b620148fa918523ff115480183f90066102c20491a70a2e47dc249900d1fd6403c7c882f5063a01248a48ff0a30b19ac8ff900f1012461480651ff900a47dc80191fd8c8e1aaa8fbc3f923ed47d602e81c5118e2334504899d12b6243c100860b0cca198c807900b23ea115480191f78066102c8d385171002403417a8feaa3eb1d6c35651e980ba479c802866b011a231c4668a09133a256c48791e923ee0c341878ff1201e151c8fa51f7838a08048f7c66523db209c80751e9a3d2479c802805d011a231c504895b119a267448791fb127a47bc7f891f7061e403c2a391eca3ef01740e2820106ca383433282c708aa) (ReplayFast.packedGroup 6 0x3c7fc90070cd601ec21b86a500d610d41458525120a403c332819d100a20e480687710fb227cc50489e7065e47648018feb05aa47ba0cec6a500d60672352c07b086e401c7b686a5105e005441f9005088248c2417c6a51eda003c7fc8fff200e19ac03d8437086a1494145882f201a3ee480789050fd6401422090030c8e44847f5830305aa32a2417d00710661a960078ff91ffe3db480389ed00ea01c47f8830d0d4a1914806882f201e0d244058ccc905f01ec80386472006110480286432012186c7ff8ff1001e3fe41868fc90436017433585390ff221c48ed81c50cc609fc3598201105e1c8a352cfff1eda27b403a8ff1001e3fe418680711f92086c02e81c5200e19ac03d84370d4a1d0c3ad876320164024331827f0d66469410049ed801e3fe47ff8f6d200e19ac03d8437086a14941458195201a3ee4807890513da40127dcc21b00ba19944059108832b01ec21b90070cd619143b486a4801f3ffc03d843700ee003c0ca8fb923a640348fb8feb06060b54197900d200a400c28a8cb0a3ef01dc8ec51d39066401a7dcd00700ee474c7dc4fbf8b8e3efa7dcc1951eda401c335807b086e01dc21a90050882400c2ec8fb9200e478e03b91e2832b47dc007c07b086e401c33580771ffe003c0ca86ab0c8a40340ce9005102e43d68ec90f4833b401c03d84370cd61aac322900d1ffe24148ec900f1fd60c0c0ce400f9eda003c802900700f627b622089eca3eb15546844fb989aa11d47dc400fa00e01dc7ff866b00f610dc21a8525120a48e48078ff10622016c8fa91d3243e1ab48c3900b20061d8c80683f920121dc44058661001d48c6801922b8c8e107290dc2d510163f6a4e4ca091391485e1979002a423209c80351fb88ea16828fbc83f200d47be31e851b0f4147b60cd81689fb7086c1878fdb011d477e07888d3940e234a4e9c9f713a5475e03d8437242a401a8d2c721105f24444a489d888d3191c234482d8bee15d23acc19f1f210cbe02380928657286c49f8388833b0b544058cb8801f1acc3ec89f313fa28244a489af11d61854007815882b7239c4ea88ca80f7401c03d805700ee01d403580711ff23fc47b68fc9038a1d640ce8805108a20bc41d9005201e403418e86650a561dc43ec89f913fa27544a4890d119623ac101815902b600140758086833b1d640388fc900d63db403a8ff100ee3fe43358057242e401490f9003242a10a4195900f063a14ac8ef83f91dce3b8c31691fb02e2040c7f5819d1f210cae1fc832b0ec6402431c91f712c2256c504899d121227444da91a486573b9c77186a70c3647ec3ff810306560cbc7c891c505591d6603b8ff900d63db403a8ff100ae3ffc3ac91ef105a4014186821b038a0804483890d140e275446288e7233614ac8f6482d8436475c41647599ff23ffc10d8ff1061a48443328663201e402c3ad921b200a481c80180330116231c4668a09133a256c48791a7201a19143bb8758a40f19ac903521b8cd6117c29c86a50c36484e44087f8a423086c18681c50402241c50388c5011600cc4f6520b8226145c01e813aa3fb14642af516d877a0c12416c82d201e45b404751fb8c8e1914801921b201901ee803807b1eda47ae2318098a3b3010c04951d590ce1c0a87ad00520063fac28b8fff201a0c0c87a5185839a436a8bcd17901e1442604787710fb248ac48850d98a2e00f42af898b131e28244ce895b13f6102c30187d8939b00ac023804320063fac31e82d50a36102c45a87a09047208c4c4c1130a2e05642af88eb12922642411cfeb1003010c04847d7a28e3f22235c0410121067e0208092832b19b423591fc82e300f428b8113081605644ac8a0711c501ee80381950cd601ec3168171100220ec80686370c7a40248018455033d05c691d807b0c0e18047ff88231f22002c08191fb1f923fe410d9171011609dc466899d121e1f5c1008ff106120a2c0d381710201208e400807b240248da400d1f500f51f5e30386010cd30c341004367809a46120ced1d5031206d41ba837307c6020617682e1074901ee03d8841033a01ec7738ee31ffe086c7fc81cd0cda47ec7e691d323c608447c8828f01020cdc87b91c5031e0ab406f86a3086a15140dcc47509a902060ce8fff04363fe48e9900b00f647ec7c880810372403c330866d039a084441f9005061220147f8852b24161dc43ec89f313e22824503895b131219a20dccfcd051e19b40e682111dce3b8c19c8367238a1d8c156419f8ec61aa20cec07b1002484491d807b011623344ce890f1046403c0478ff923f606747c8408f838a023a0cec07b2476022c411900f118a281c47188cd133a24f4467894913fa264433588051dce3b8c0e682111f9a478c18483e11f9206e4802819d1fe20cdc8e282ad0d46319a0cec8050a56056c0ce819f0abe15842d287d69047233c4a48991118e28244ad923b100a20b44119005201a19a688491a723b10a2e187830d23d6403a03dc66900f602041458f91020647ec7e48ff9038a086c7ff866b243e485c801900507f20dcc18489cd201e199486c82770532080c805890924862824353895b0ec610242499008a1b30fe415587632012124c20490d92461273610d8fff038a484c8fb900912c2124c4ce89cd121e48c413b82990406198c805523185560a943a1875b0492))) (q (q (ReplayFast.packedGroup 6 0x3db47ff800f10323fc402d84cf201e0cfc7fc865f0cd2472c48889072012252450389c3118a1a5c0458743135f4634358c26d0559133e29586b0867f003c33d840900ee19e421a846f039a3db47f8805b200a3ffc40c8ee71dc6133c8d2808b1fd646344d7860d0c02196c34c900b0e860a4c8a0833f0672471415449af9eda10248028ff100b6133c8d28feb1ffe022c8c681890056003c40c8ee71dc626fc4ea893b135e46128c8c189037d26be184833f06720d948e282c7110303640118146899f003c33d840900ee19e421a846f039a40147ff88191dce3b8c46788cd129226744e1893d200e180432d869920161d0c14984cf09964504184888106ca1d044d782c70c32208480682d51fd601440a18145083e170408f85a0a00f23344ce893d119e25244e1800f0d2a46cc3168631201240343bb882110ce1ffc8e087b2935f46ec3fc460d80a2003c34a91b30c5a18c4804900d0eee468420f86eb10421ec2204cf6d001e102429285390a76403c7f889af0c1a3bee184831d230a3fe24d7c00f1eda10242928539201e14ec7f886b11ffe3b9c7718805100e40344d78ff9232a0c74483890d140e275446288e7233526be0e680770cf2436c107832921ee0bbc1ba46b1901e0c44306d1e10ae3197477d44099eda18344cb860d1eda003c8038ff108124724358900f0cba15c48d28fea8ae301d4007912506120cc47fc81c5040224444a489c30ae11ac68e490071fe201d43068f6d001e19d419a91691f6244948068ff91fd618c432f802f0d2a431c9014409a00e3fc403a860d1eda003c46388cf119a46a45048949133a3fe44d7895b1386243c0e2865f04020c24892816d1fd600640179203201e102434a91910c5a18cc20e90028813003c3e08807201a102480184532135102600783f90c66102430a869308fe1ac43a186c92012192c8ea520380ea44947f5800f0cea06548b48453201a400c31891b58a3646ae1fc840aa00f183400791ab1ff2197c901900f232a24444a489c3200e15c634a91910c62403441e8570a00f480c8078f6d0c1a401c0078805100e403404591b5005e188430b920ca407401c33a91b4a357401c33c91b4a00f183400788c7119e23345048949133a26bc4e1890f23523fe40e2865f232a07fc8c0900f061220c433a91690ffa1ffc806876f0c621a4c440900b04fe1c447e491ab00e20fe48038434a353233c4a489c30c1a003c7738ee3039a01dc33c843521b6083c229833306520a4c87b9003201e402c319865d0d2646443a18745100a201c804900d0c9609ac8d4460d9ffe18349018f6d00ba3fe402d8ff100ae01647e48291011a002c90e8f90a407003c7ff9233201e203c32e92030cf23fe404789111292270c8c886951b1618c441a900ca4673db4919805d00b601647fc8ff11f920a4490252338cea480e30691b59eda003c046808b006600bc8c690031fd6114c7e08435096646d4337460d9eda003c467860d1292015c02e805b00b2270c7fc8ff11f9219e41488435240a403c32e880f2321183600788cf119a25244ce89c3121e183403a9203201e1974407808f23223fe4909c6790869480e0078675032a480c8c8865b0cbe402c9188ff8a407003c901921306120d048058ff90cb6479e0e282008c1b23344ce890f119e25244e1800f1fe2479c3348ff900ee19e43068435201e19748c84669838a197c334460d8cea3fc47b691e7119e25244e188c71412003c7718077086a114c8c890030c16183432d803320160a4c26984cf21c63f2419f81b1105222b46518c571a26053c0768012a3cf23344ce890f119e25244e1800f100a2054407900d201e19d43bb920324260c2480591810cb63fe403b843508a6400c31986930e8a402432591e6a3731af491947d7a372066c07587d6a46f0f041d251c9900a4722918c293240948460719210a427003c4028815201a1ddc90952119f224634907c1030111481603981cd068245028dccf6d001e00748da91b90cdd480e0078805102a1ffc3bb900ca3830c248e051f78cbe0714100891112923bee4e189fd1df5475e007844b039a436c6f5830923ae3fc48f0c949119e23ac8cd51d793fa270c00783090666403c32e880d1df5056e02d91a502b647928e9cfdd0d2a400c318900d05ea41926f5c1cd1bd546c60e690db0666403c2958c6aa34b00bc045514f81ee00a2898d1b10115442603a8434a1eb003c7738ee318ce110c80180511f8210742b6861b0c2e3ee62dc8435003e11d42e990a09407003c03b91cd1ff2473c806499780ba3ee40e68ff8930b14bc2c289851406265a803c45320053ee602e805b1ff23fc46f5c33121b527ce3bb89ed8ca2480a4f3c67724092416467914f0d2517de0078ee71dc6201c80685f70ca2168423a84169073453c467479b8e7e3eea352d1310115003e803800f1082475a206c0752471067626885a0832b01d42a3843480f7483c042400fa00e19ac03d84371ffe003c7fc81c50d4a01ac21a8525051606748028195100a241431686470c8a190c801900d20120fe428a8839201e1dc44f686650fb227cc50489af12b6279c30a840d0d961e6a4f6c02b01292416803866b00f610dc8f04839a4220652417d00d1ffe3fac18182d51bd506560ce90051ffe401c03d84370d4a01ac0ca900d102e487c87a419d9ffe) (ReplayFast.packedGroup 6 0x10dc00784432006112c80280091fe2044c0b585250a72403c32e831102b223ac4748949133a27f449e87d90ee240343288835234505ae0028437001e3db47ff8feb0886400c7f88a03086a19d433c900f06920c44631415b9342055e507897c8013003c40a880f201a403c8e685390cea10d2002cf6d04263fe402e800f04263fe432f818302d6149420490051eda056c19f8feb000a3fc42a085470a8a01d480791f7061243ac0ab900300120a2a0abc00f1fba00264e0899d119a069c9088fc8800b0cfc7f58f6d081240140b5818304263fe40ad800f0cbe401c80180050d2a1a5c8d986310e86402480689af231a022c466899d121e4654807882513e5001619f8feb001e3db4204900502d6060c1098ff902b6197c803900300a2071429289bb137227045048a07133a256c4718907119a07fc045808d04ee0024002918d0fae055a19fcf6d081240140b5818304263fe40ad800f0cbe14948d288cf129226444e189fd23fa158434a8697201a17943018743067e3fc42a3900f0fa621c4754433f9eda1024802816b0306084c7fc815b001e197c8039003234a233c4a489c30d2a1a5c3a18525132247f480691b3201226bc7c881c5119a267448781ff04ee18144628a0711c6231c50488ad005e044c0098157230602740cd8fc900e204020adc525001e20144068813201e40342a387771fe2056c7f5918f13e6400c3198033238e402432588670f65084e0c1816b0a4a102480291d71ed9056e3bb800f005e46940ad88c7119e0c2450489492272256c4e1900b0cb606bc8018213201218bc3a28692842719448f441af87f218cc8cf418382d6149420490051eda003c7ff88190306015c02e805b00b23fe47f88fc9039a19e42a38291201e084c18481650ae22524467808d0016451c7c841839ffe10248028f6d001e20640b581af030615042a38545201e19748039003051627044ce88cd235e022a145c051001e3b9c7718695236618b4804841f223248d20c1cfff001e1024802881902d63db47f884cf201e060c21480771ff20a2c6c587eb1ae5060e0b5800f081240147ff88191eda3fc4267900f067e19d429f8543035e3b9c77181830bf2180432d865f0d32402c7fc87430526084c3f587f50e821b0435f922f0b4221b444f45f9801e401c30690028307003c7b68ff102d614944dc89c1140e26744718907119a19a40c1919a867f3ffc0e68ff905162bf43f58aec835f3ffc20490051eda003c40c816b0a4a3fac8d288cf119a25244ce890f035e151c807808f030615c20d7c16b0a4a3db47ff800f1fd64694466899d121e3fc4334815b03073fe4184918482d710248028f6d001e0cfc2fc81831072403c32e816b023601d46f591251ff20c240e2805d040224444a489c323a505ae0c1833f1eda37ac7fc805d0bf2003c7b68409200a3fac41c900f0cba401c80191a5119e25244e186952366402434b87430c6240344d78f910c0e23344ce890f067e060c6f58ff904020c2430288c7141222b403a802f02da05ac013811102421784009809f1f9213340d791a8935f219c8a9483983060cfc19a88391fd601d48924839867e060c19a85f91eda003c33a807522d23ec48068ff90c62197c02e8695107246920c1c5f9081240147b6800f1fe2016c8988ff90306403c295831d23ed060e0078ff10cea0cfc8988ff90bf2197c7b68409200a016c8039003135e46947f5808b005646348a089b9140e241c8c08319005a0d3c7708189184231941d6818322f742d41f65141801e46dc012860c935f003c32f88cf119a25244ce89c3121e1a548ca8631201e26bc8065131881240148d8833e8bf30cfc20490051eda003c4068813201e40342fc8ff112770cd449d45f9801e20348078813201a17e47fc805d100a26bc8d2808b1fd600cc4f99002935f003c2fc8ff9119a26744879181061224ee33a91688bf319dc1999168867f10248028f6d001e3ffc40c833f0bf23fe432f805d127626bc8078675226126be7b6805d001e197c20490051032023c8bd8911120e1d0c4a48a07138623148d9808b135e4022898c00f200a401c8019141138226744669130a28329a430650078066462c7ee493b9eda17e47fc805d001e197c20490051ffe20647f591a5119a2674487808f201e19d480345f9867e01d420490051eda3ffc00788190cf6073433c843508de4504807865d0bf201647e4829109a21334109833d066e24ec7f5811b00a200a48d480a513823e444ce800b119a023249dc33f0cf201d40e68f6d0bf201647e4829104260cdc19e8309099a13440079141201e197433d8409086a11bc8028fff10323b9c77191a9137e27044ea899d127623341b2808d05aa002c8068f910ca23f9402684b1083d46a60078ee71dc61a548d986970c6240243a1900d2372219c7f283a5095e09ac38345f9867e3db4898800f2282403c32e8409067e01d433c90051ffe20644678949138627f434a91b30d2e180c80487430bf2073414986bb04261d0418488710fa917e6007900f0cba270c34a8631201a1a5c3a191b3201218b430189fd1dce3b8c43391a91146174c2fc8fe508ea11ec3814fe59fc63f928d4c1cd10e2177c3ea8fbb2459454e1369152a283003c204833f0cf240147b68fff10324814918829120163f2432d8059200e44c219fc409200a)) (q (ReplayFast.packedGroup 6 0x203c7f883110cba027433c80690fae10dc21a85350bb214947f58113007a056447288eb1412252445689fd0fb2184c3b8900d02923f248c1875882933b8c77384cd0b4220d44164139813a001403480a30fae10dc007843f242d03b62c584d48147001405186852009028e7f880a300be3f2404e8005039a01a433c820f1dce3b8c86d8329065a0a6c1d28309001a181c807852b013203b47f58043029103b6007880d0cba001421b845721b2400a051c09d000a073403490db0612181c8078ff10a56003c4068171086e115c4119002813b00147f88ff90ffa02747f58043014301ac048409d80c6001441c845720060fe421b86c1200a0d3c007865f038a3b9477081130a2e1f4c01e896112b2256c4af899d140e28244ea890f1152238c4c588e10026482c09c809d1f92028c0508319040603b40aa431987660c4c18c8389128e24fc4ab8a1b133624b416c88130abe158c29485270b56161204ec063000a20e422b900307f2044c01e81c5001e1b0480284370fa6256450388a9002602744718961133a243c035865f10d2080c0aa827703360402434c0051072115c80186c1200a003c21b87d312be2754470920b058e0c241b5460d8e8a1a3a1a5c585071218344cc41af887e06ba0b8c34b000a01ac00791d9012e3fac023900307f218cc21f81709073026400247fd800a3fc47fc8063001e1f5c21b87fd200a10fc801804710710d2e1a58004907345f400247fd9fe23fe403187d7086e001433f83491ff23ffc186800f000a19fc807880f199a0874035883523b240348e78fea8faf1b048028ff1000a003c7ff88190fae3fe40e2865f043a0c348b589111292270c7ee8695200618b4894434b8a4a14ac1a5900e84d7003c3a18745201209ac15647d7800a01ac3eb840b20051f5e0e68679000a01ac10782911f92436c36090051ffe1ff4048800f0c660fe418486c1200a3fc440c800500861f5c7f5861302e22734295900d1042403a3fecfc91fe2003c40c8005154a02443ebc3f9000a003c015804300823fac7c88113035e460c88989588fa700f40d7476f83122202360c0050d0b118404c467f88c214e41a5466f833606f21b3c64d06cd19a61f090a88c1b26a44a2460780d200222fcc949122117de10e86688ae70f9c0de457180ce02422a2c04320c1150e23c84ba89a30ca41d240a982020a948a382ab0152133e3b282748817011c048440988ea12ea19fd12f0d250bbe033816d00320242176c5db1f750a2e01e8fdd218e06ba109c0690121062e897869481c307341a090ee800b003c7b68005044e3ffc4cb800f1eda001410f8ff9044e3ffc7738ee300ee19e40b580e11fd60bb40c58142842317642a440e1800a3db400782271ffe087c7fc80770012403c0709005101a37ac7f8852b0896073433c865d21b60c247718ee702d647944c488eb200625244c889fd23fa1f64806876f0ca20bbc43487b881c3003c7b68005043e3fe403b8679044e3ffc7718ee702d60384176884306e903860078f6d000a087c7fc81cd00ee19e410782911f920a4c13b82271ffe436c19483091bd63fc47718feb0226038421b8443010610d480185250a6e14d40ac84d5024e239c23e89d50052235c02680f1013e3e42070cf6d001e00141138fff043e3fe46f58ff1022600bc0e680770cf2083c1488fc91dc63b9c0b5829321b60c241098a09115a08448018453086a2a1c54285372306004c26a8f91013a11d40268269031e0382109c113005e231c472808702aa040c0cd81b5031e3e42108c00f0c660fe47b6802f000a089c7ff8ee31dce087c7fc80770cf205ac6f58ff112b6237c205916f0a360dd441e900c830709dc078416b839a0844107832921ed0526176818b029100260e689e6800b3db40078005086e112c802800900ae017402d8ff91fe219e48ba40099eda003c00284432006112c80284371dce3b8c00480511f821074316861b0c3a185c3268651201240340b585250a7214ec8078ff10cba3bec40387710fb227e44ea890d137e46043488ff90e8a01dc8e8900a82d73ee42b6400980123db400780050896401421b816b0a76210c2b9416b9eda3fac0178009001e00142219003089640147718ff1022605ac29285370a7214d48078efb02b2239c4ea890d119646040428ff9039a01dc33c90db041e0ca41488293024e3f2426a810308fa3e44026802882d73db4002800902d60d3c0078f6d089625520b5c00f0886400c2259005086e2014342867f02d6403c403900d0ca247342b5841d086a174c00c86210a2217da0b5c00f0cea10d403880771f923fe40b58907140e2314042866f020619341b38f9082d70714402820103fe0c2413f91db0ff900267b6800f000a110c801844b200a10dc0b58051083a185c0048ff1028f14ec88440099eda003c00284432006112c802816b086e014420e8651201a3f047ff80091dce3b8c0c185250a6e14e429a900f0cba0c443b887d913e227f45038949126e23ac23a836502b2168416381110b82051a0c1cf6d001e0014225900502d610dc87a416b800a10dc7b6800f0886400c22590051ffe00247738ee31fd600bc0b5853b00ea10d48bb86170cea19e48078ff9011e3f6c90d8907058e403450388c5083a105c3dc8085009a11d42df8f911fca040c2688fc882d73ffc7b68feb000a) (q (ReplayFast.packedGroup 6 0x11744f0409b8cbe1a1483691ad02723fa403082131fde27e480980450136412c40c800f20ae19540f782651f56027c01a85711fea044c4b3409b82723fa41098fef235a1a144fc90130cbe41b4030809b20f2204c31886951372425c0a481fe93f3197c030803b0c6a27e44898249140626e484b81ff04ee0a92501c69313fb1d0c15649f98cbe23fc4809097137607fc8de869293ef077c80949f38492099480982191225279e2ec81b8929311a482b4213808604e4109902700d6024c22b846308ba2784839414984ee09fc155875d20ed04e603280910292409c04c8139008a404c10c846320e504e63428139122f47ac8394139a0da019409c840b20ad04e64f98fef13ce3eac01a8139087e145c31987d3122e25244b180450e8622e480990bb04920ab24f9c065100104e632c865f0272409a4f8c4ab0a05279e032846a93c3419c82b89e11fd202440208fab097204144f2c48b17e1278e2358faa93c3086480989d5808a02424e6c43708a6116482b90670e922512499c65f043e07fa165c8c7118a240484b81df217607fc8f383b1059608c41ea87fd12660c8a25fc05d043e469225cc4b90b1612fa203c03d080d24ee14f893a938b00a40ae810092ab25544a049c387c60d1a4dbc50f0efe049a0a1c2c7028509860d98c56814f098435e80a6813b027c245809c936b17ac41789a0936719dc10748b38fb222cc4df49b1848a18aa2c8c5910b2e13524d7c127005126a64dd868e934f17840d840a7814e091a4cecd210aa634424cdc4891fe525a64b484f0880f145c203499988ea12d24cbc3e5074926563ae82aa932718bc3a5868e932341f443e498f80c617da361c3f9013e250401c895911a61b0c077811123d9262e2a98be093131df4288409d81e20274203497d8c62205434a4941807225024bdc63d235525e62f083e3036125d61c5834c92e720fc90a49718576049a4b6c475096d25ae034893c92d322c44ae46998d32180434b4967838a0c342fb821d0402242430288ae92c31934204495b8bc606c223cc4790155255e245910492ab431c4a24949928a18cc01e89bb21ba46aa4a3c55319d125163198692928719c421a494189163fca49fc64d083524f6149893b8ce6083a009d0df002524de4e98720926316ac7e1492d80ba45c2495c84b1f891dbe024876e92530ee48af491b900e459248cc1cd21e1245e0328090922b201c89942978eba0a5a489c1c31f6524464258fd690ef172c43b418582e606120d0c175034106960ba81a490cb212c43241db8386076a0f0c1c303c107660e181d883bf070c0ef418782e6061a202c3f90809101e1fc8406921b0d4484f41a382ea068a101c1c5040507ee0e281fa83ff07140ff41fd838a07f243cc84d10f121fe426887e90f7213443d4907909642aa47ac84b21892186425886090c7212c431487d909a21f23e9c43f0fa523ae4ab88f491bb255c46e4839935220e2474c9a9134d239e4d48974856f252415b475992921d6233fc9490cfd233e4a488ce9047267441146c1933a1b02472c99d131d238e4ce88e891c327844b948df93c2259a46cc9e1122523464f088d89153283c454482f941e20ba3feca0f0ff9233650789708eeb286c3ba46b994361ae2434ca1b10d122de50d89308faf27543eb48b393aa27e23cdc9f70f3522c64fb89788f0728243c148ad94122342416ca0710591b0e50386c28eeb278c3ba48a993ca1dd235cc9c50d7118564db8614910326d430a486f93661852436c9b10c2916164cd858490d3264c2c2483993321612417c9950b0914264bd850888e725ac239482d92d211ca411c96d08e50e264a183888ffb25041c442b792560ada3ebc929056d08ee48c823a8f37245c11d4783922a08ea3acc91b0475004e45880128d8722a400946c19166004a33fc8b70025184e312870483e7072c0f941dd8c760772303c07521fd158e3368fb4824f05ec093452990aa1e0a123c1cf048d083e0e6820e841b0734106419982ee06620f8c1cb03e107b60e581ec83df072c0f7452790ae1b0a162c1d1058907ae0e581ea836305e40d8432990a221ba18cc3bb2139038603980e08537177c3cd41958cea0652145c07323b909ae03b90e282e316fc85c40a38956106a04ec8d312b1003e21f828a800b20e4002809d00ce003c0218461200a0a6c0b88ff9039a046c0148679084211f48ac85e101ea13540e68005013a019c8e8400f800a1184802829b02e23fe433c80a3001e115c80184371fd6145c3e9895b1412262c2af852504d640148018feb0a2e0274002800f0cba196c807900b0c0e48141a0873f105e1ddc401426b801e1f4c4b0899d138219e40e6829b0c66001404e80671dc63b9c34790db041e0cdc14990f704d6402a14dc09d001e206440688131ffe403c8068547127505c60028171008600142b8809c8403197c0e2818b040105c62108437000a118480284572006003c32f81c501463fac3e98961133a243c14d820300c205c47e4429b886e003c0028457200618cc32f8461200a3fac3e98961133a27048df4171800a02740338ee31dce3f2a051c42106120014177809d800a02747f880a300be3f240a4c679027301a40e68291041d028e0518005013a01a43eb8437242e028c002809d00d21f5c21b91d907f2003c0518fff000a04e4802867f201e) (ReplayFast.packedGroup 6 0xdb403f86a500f61dac0348f8b00063eac01691a720f219141b2407b80f6404c2b1843700d23e2c0018fab005a0db403f81090112231c86e88d508aa415a46ac64112ad01ee335864900f6419c3b586a900f6158e22d906680f7158c82b80691f16000c7d5807f09ae01ea2b1c5630c92000c7d5807f00d23e2c33587d320ce042448547d38ed6119c35445638c9210dc09c84c392e641b2256c4770a4d0d9633586a885170ae41a3407b897204244f2400380d23e2c001802b00621f4c80940038516412c001876b06da01fc83b80691f160d948138663095a231404584370cd6131c3548fe90c9209fc809807b03fd12b683b866300060db403f909703fe09fc20343658516412c001876b06da01fc0348f8b0cda12b404588cb223e116c7db91850ac61aa44028309202619141b282d320f112b633684370d5a158c3548805202618b4322918520f20c2416981df08bb24e41b2436d80d23e2c02e8059204e478c7f4428b80061dac20d906d04de01fc22d8c6684df01a47c5828b04d31104137407b80d23e2c0188909121e24048c4808b086e01ec836844120ae013422e407b80d23e2c0188f611eba17ec28184c3098212b425585a120ae14d43208faf2176278400e801504923fbc0c480d88007419c03f80691f1609a403d90270cda478c7f48059020e0db446a906d011a231c46290dd11a601dc7e6827701e2000c46b9079234e415c485c45517dd235e3b4864510661a9a46ac45f12e501ee03f907700d23e2c02e866311ae3fa4083827f03fe242c48788d5231201ea46bd0770cc601a47c5805d209601fc052836d11ae01c422a90570066022c49688c504ee425c0808969034e3fd246bd04b11ae069c05280691f1601c490090570066040413b892c91af07d48258ff506921aae1868d7286db01a47c58437087a415c175c04d245509a67b08f5d221a09a417590270cda283a175c0691f16419c175910d04ca404c018824900fe41dc02e8663011601a47c5805d0062231c4628901212e42ec0ec91e70c7e0b1c184907910760db2236c0691f1600ac01881ef20250bae0348f8b087a0a2c137c64720ad05ae331805d020e052613f8089010f30040ff407fa0ee01a47c58f611eba01fc00a802b029241cc175826f1f560134025804920ae404c7f7821704421904813904b0cda478c0b58fe904d201645039067020e021c46390dd2356145c28d906d20f2117c8c342eb802a006400b80691f1611b482b843d05d61dac833446d80d23e2c323911d0516404c110904a85d710dc35680691f161104836866b108a1aa482586490442404a137c14920e600ac00a80691f1609bc81382170436404c8258053009e192482b82eb1fdd106e422846d0d590bae0348f8b05d604240819067080f131c7f442eb80d23e2c02e82eb010d0c1e206906c85d719ac46388c51192437446988b105d63fa42639067091613c4203874320da211435342eb80d23e2c02e809f04fe03c2137c0691f16478c7e68fe904ee016404f8103010e477c4624149805600540348f8b044a404c029804f0096415c7f78fab0c6601a47c58443044a404c113904b043e409c7b08f5d150a19e47f4816b00b2040c13182eb010e07b4463865321ba46d483c407f80d23e2c7b08f5d04de3eac20d807f20260524839821f044e409c504904a829301fc80980691f163d847ae86490516412c10d902700ee0522145c13920da21143554139886e01a47c5844720ce19ac09c407f80d23e2c03f8083086e3eac7b08f5d044a085c1109073204e412c0e6866d23c60a2c7f48ff5013e01dc8c2816b041e3ebc184838f04ee14942ec80f111ae1aac183884502b21524088859721f11aae0348f8b243e3edc82b843d20cd106e0348f8b005a3d847ae86ab1fd201640818087118e231445688d3083641cc10f8227044a409c8259013141301dc33c816b04c60bac0f5441b80d23e2c081809f00b2106c8098217204e01dc0c18fcc883719ac0348f8b005a19240f78249019211fc20d90570916419c22d81388837115420d46ab80d23e2c0168a8520e6282483391e30212409c10b805d0436404c043904b0c92231c0f890dd05e641e4420866b0d56487c22f9057234e41b2542c07100d23e2c10f902705223aaa50dc259074928260348f8b1ec23d748f19027042e086c809904b0c9207c40f7826304b20b7c1d28295221509be0348f8b1ec23d741379013044a085c1109073204e412c3368a0904d2283e03b816a941301a47c5826f202608948869072940f1dac156426f80d23e2c504904b04de409c10f8a06941301a47c58227140f41cc3e9c2650fa509be7b08f5d048f09bc13281ef22c6185c30c82df02d643dc00e820d048e0cb41d2426f85d609ba501c30d18c527e62458d8293c74414863869293c300f416881de92d3018c18691e692cf194c0f8491785720f841a347d38c9207ba342c03f0c82145c16889631172077a28bc517235509be13781ea88c712ac833445d8c8e028a109c065033d05263368649224e083c0f8866903dd01a68d6806882731dac35440958caa07ba034c095204e01a44f1813908ba026209cc095204e25ac83b82131fde04e47f49067020a026422b846108c6415c83690730fa6122c3a48968813709940f74095922e04e404d821920260114035809508ae))))) (q (q (q (ReplayFast.packedGroup 6 0x10dc13788d688ab000c3ad88c721ba1154836884508be1ab222ac0691f1600bc22a862d0c8e242a22ac0030cce445c354883b08aa41e48d390569193000c324875b1191242e28b9056920b013c1b648d78d5a211483648c99082445a3bdc77b05891a5e229841c8a6f01a40468f8a88db000c03480f11f15101e32a8053083d0be68ce846e85cf000c0f9c2931329060e80981378062022a078c44900ff1314833407b8c4a18643db400381e23fd403d902700063fa41738deb2095000e236907700fe000c83981f30306404c09b86350cb61a4c3a4906700d23e2c02c8406826f07cc09b8fab00fe01a47c589c12312129c0348f8b00fe04dc7d581f3138246241318fe920ee000c17c907280f701a47c5907700fe01740f981371f5601ec7f4846d80d23e2c83b807f000641cc09b8fab03e60be60c190130c6a065c83380f11f8e3fd2173c00320e6060c809863501e23fd40f981371f5641dc32d807f00d23e2c02c8263032e462483389c10d2a206433c860720d9098e0168059241d060e0788ff503e601a47c581371f5600b483b800320e6196c03f8f611eba060c463918921ba270434b874308da415c31991ab0d2a2014464902700e614dc0278fef0a3641e432982e703da1edc13186210ef643dc10742e79ec23d740f182f905ce43dc15345378a6e41e4329853720f2232481380f11fea01cc7b08f5d03e20be417390f721c607bc19e8a1a919341dc00190730d2e1d2483381f3026e3eac03f80691f16017403d84068a6f000c839846d20ae18cc0f980691f1604dc7d5802d0306231c86e91ab00fe41dc32d918913821a540788ff50a3620547f7904b02360bc40a2446da0ee000c83986970e92419c29b906d0caa11b234bc53720da060c8c489c103e641dc00190730cb601fc4a2869320ae18b402988d68a6f060c001907320ee23240c19189138207cc83b800320e6196c03f89450d261a5c82b862d0c622064029853691931d244649066830707cc09b8fab00fe01a47c58183094f002c046418381e23fd40f980691f1604dc7d5802d00fe0224084810320ce3f1c7f440f183e601a47c581371f5600b403f805b011603c480980691f16016c0f981371f5641dc00190730cb601fc463918921ba27040c190670e92065c4a086970c5a415c02984a72096206483688d7939a1072253c0f12026000c83988c721ba04dc7d5818320ce250482b805300d23e2c83b807f03e6016c0cb863120f218b425348d580a6129a464c8c920ae114622885349193231c86e81f300d23e2c09b8fab005a000c83986330a2e469c7f790790ed7013c17d89668a6f412c83c84a785e607c2236c4650981060e46288d3212e01a47c5805b03e604dc7d5807f20ee131c7f4809f020601ec813846d0cf2060c10740f180d23e2c02d81f3026e3eac83b800320e601fc31a819701e2419a0cbc02d0cb604243a48905011103c60348f8b026e3eac0cb800320e618d40348f8b00b607cc09b8fab005a41dc32d807f0112231c46291891202234c4e089130d2609243a184c71fd2027c0788277055107ce001907303e63fd429b90130c6a129a29bc0691f1610dc00190730886415c29ac6550983014c20e41f3826e3eac001907300d23e2c2249067089641b40f990770c0e19e426390271fd2017413f809f22f21f4a253c1371f56000c83980691f16112483381f3005a01fc02d808500d23e2c00190730886415c225906d0892419c21b81371f5600b403f8f611eba231c4628901212e077c2368535094e130412344a7894e105c7e086511fde0b5c83c446d800641cc83b80691f1601dc038846c8a6b01a47c5800320e61124833843720ee484c263846da04e1f4c7f442478a6e14d42d041f380d23e2c0cbc103080d04de001907300d23e2c09b84370892110c8339057009a12ac20c413780d23e2c0cb805b00ba3fd48138deb209601a47c5819700b23fa4052805d204e073402d8ff500ae000c8398137202618d483b865b00fe0a4413589c5098e0134024906720ae3fbc3a48945222227820cbc00320e604dc809863508da41dc32d807f00d23e2c04588c7231224044e089130d2609244fe413788da01fc0348f8b026e3fa402c808b026e091c7f441378096072c03880a5005204440cb8fef08da01fc0348f8b1ec23d7426384cd04ca45148ad817f0b8212d40ce81f302460b1c7fa805b011604dc86f88ca832f01a47c5804b039623547f48071014a00a408d8ff500b611b403f876b01122324458811f000641cc83b8f611eba131c0ce9067032e1d24278847f226d1dae025876b098e419a46ac0691f160164236807f0116091e0348f8b00b2012c001907320ee23148c490971382091c81387d384fe24ca236c0691f1600c4019901320ae1954132846c8ed701a47c581070ed63fa2123d077000641cc32d807f1ec23d7413281ef048e18b4329904b0d2a205483c476b831209948ad46a58bf615b2233c64708ce028a2b1c0512135028e02680a2898701a47c58447087a2524836419d899a06721b6c64904d30bc40f8414985a60db209cc641220901ee331802d02060522001c07f000604e403d921904d10db631f81de84d3419c7d580691f16415c25c843d13f104e603d84c300d23e2c1b6826902710db61b690570c8e19ac3e9436d80d23e2c0018fab005a) (ReplayFast.packedGroup 6 0x52486791a681df1edc3d882b9246d0326283834a818f0474162407f894e022a016c65f00ba24cc03f91e6800700b4269800280ff0ac41ea8287124e0e22034c51b12f500be037893a805b01a47c582e7204e00bc01682170192013c809402d81de01fc0348f8b1fd2016401690570066031c04491891382231484b82e7204e03c48f38309020641cc3198695100a0dbc077807f00d23e2c7f48059005a415c01980c70112231c480802f058e0bc44fb410385ce409c0348f8b1fd2016403f802d20ae00cc0638089118a425c07891e7061203bc463890121ba00bc482810320260dc432082c703bd03c6077807f00d23e2c7f48059005a415c01980c70112231c48090dd005e0b9c81386010cbe41cc482901303be0b1c0788371020701a47c58033108a20ec83691a720f103c630080691f1600b482b803300fe3fa402c80c70112231c48080ef005e0b9c813865f20e6241480990bb0492231484b8003061207ec13b875b054d03be03f80691f163fa402c802d20ae00cc0638089118a425c1739027000603bc18491e703f6197c08140ef80fe01a47c58fe900b200b482b8033018e022446288d3005e04b4078819b01c63eac04f80ee825b412c03f80691f163fa402c802d20ae00cc0638089118a425c173902700063fd418685f703f6040e8398277248103c6017811b00ea059a063cfe900d23e2c08390670bfe01a47c58fe902063eac8c8802e80ff00b482b800300d23e2c21e807e805b00bc173902700d23e2c7f480591eb63d7c028802d1f560324063906d08d241cc0789013006204b40a18089086e11242318fc08287000c0348f8b020e419c2fd875f062504b631a80310cbe016446388c51202425c48981df1266479c15883b104f209f408bc32b123a0952078c02f00a20324063906d0caa1a5a064c02f05ce409c0348f8b042e086c10f901320960db483940c7805a3eac0178fe900d23e2c063907308ce419c08384c30191031e063802d1f5600bc0348f8b1fd2016422580c9020e419c0c484ab01be09940c140c98a6e031e173902700d23e2c7f48059118a462484b89c1019241cc32f844b018e479c289812d2095031e8c489c1118a425c0168fab005e0144173902700d23e2c7f4805900063d7432f844b1266479c34a869304ee04b440288130e86412c83c865113da107c31086250962128c3a088831fc500b60649073005e014408b909b20f218c4173902700d23e2c10f8fe90206027c01680590006107420c865508fe404c06388c701e20222063c0691f1600b44568901018e077c0bf8142822f045c229906c822f0b9c81380691f160324839865f1fd2087c21b8263118a425c02c91e7231227040968117209504b617390270cbe01a47c5821f005e014418688191fea1a5408d86350c62404c8709078822f0b9c81380691f163fa402c80c920e6197c10f8263118a425c8f383092312270401785130d2a2014409836f05ea41e2064c02f0c8e01448ff40c5809607ba017cfef00d23e2c0d7904b05ce409c10d802f1fd2016413786010c0a0c1c8338107010a231c4628901212e07fc8f3827704f209f418580c90552092406281d9202503263ae8002818b01a47c58fef005e0b9c81381af2096086c7f48059020e0214465898d118a234c46388ad038a3d6c7af824904ca3eac04f80c9018a22bc23f848b090612340c08117025a415c89e910f0b0a10dc07785cd0b92114c2ae906c860f09bc3008fef00d23e2c0d7904b05ce409c0178307081a48a449641d985a20762206c30704de18b40018437081a41cc33386a8881b10dc31686330c6a415c260901284df09bc22a43078ebe000a137cfef00d23e2c0d7904b05ce409c10d802f1fd201640018107010a46244e0826f0e861d6c839865f08921a4a137c26f20e601a47c58fef005e0b9c81381af2096086c7f48059020e02144629097055609dc0fd830d1fea10342238306881b06bc82582e7204e01a47c5821b1fde00bc7f48059020e02144629097118e09bc83982ab04ee07ec1868ff50006199c86e840d20da145c82b82cb8c8e4822137c0691f163fbc01782e7204e06bc825821b1fd201640838085118a425c9148932835f3fbc137907305ce409c165906d00d23e2c22584bf005e231c86e81af20ae144c137907305ce409c7f480691f160164165906d089612fc01788c721ba06bc82b91891382197c10f8695100a204c83c865108be2354809445f8cbe231484b91e70612231c480910303bd0b2e0348f8b1fd20b2c083845588aa419a189c46513e10b2e2a5826f20e60b9c813865f00d23e2c10f834f005e07147f4805900061c347af846d0112231c462918921ba240484b89c11266479c13c830908aa419c165831308be415c22984810a2718b431a86312026235483c44818d2a201488180691f1600bc0ef85352025117e1fc86332356441434a851b0a26120440e89ff0d721dd445542cb9fd209bc83980691f1600bc02c82e7204e087c2368089118a425c0e2834f0cbe479c22a906700060c24463890121ba3d6c7af8ff500ea14ec0b689430032114c82b86c30c6646ac7d582cb0a3627cc80990790ca607ba22ac4c50005106e2fd81bc84df0b9c81380691f1623248098217005e3fa402c800308aa0214045810720ce1d6c137841b20d91156001875b08aa)) (q (ReplayFast.packedGroup 6 0x19425750a9a152336a170c3bd02ee066417090a6a1df06640df50a9a1520ebc1a783f521cb25348468d1b05ce341282bc4f320ad438638690df8bc60fac44350db8b5e1b5c43150a9a1520aaa86ccd19118a33e2867c7ef0c55431612084aca18313cc25c50b98fca0a6a857c3cd216542ae2e681a4a15320ac14d509f8e1a1d3284ec4f3081141e639a84aca0ef0ebc3ad8929142e0e04839c8c307e541b61f183a48137012c04d506782a641862e681a293bb1b5427189dd118b1b544625057815a1022825c5b7127140fe3868282a04f103c32b5013920e16dc50c8938a01f18ac3ef8207068940361cc8274a0171e2c91247e984ea08f415547df8fbe1fa43154fef8e4a1ca431549c38572270a395c5d909a91c9e393872b0c55255e2e0895687130f741c44fbf909a3efa73cc7651cf13aa632f8ea893db0ebc4f6407f806e01fa507c679141d255621d8954929319444a4451787ba145a4b0c47512c13ed62e28fb48c1b196c3064efb8c623bea775c63f1dd512fe22584be8fa701743e949478ab6251a284c3fd0a1122a642788a8856f072415b47d783921f5a11dc1c704751d660e387588f37071c3cd4783838e1e0a411c3fb104520b61fd882c88e70fec23949f1876e27c27f5c5cf1fdd09e61ec82789f63174c7f54fab87763ec22fbc5b91f5504e601f813883db194c0f642cb8b5e17da034c66b059500f601e8068a01340fc403880f101a40f27e6c5e11f993d6e3288f5a812b014c04a500780ee484a802c85102ee0f1c19486fb0dd61684285862aa0070f7c84390830b9e3fbc0d187bd029615227ffc5a709be17b2422c845049d27c62da89f09ff317fc2814ff5942e3fc64618eb29fdf0f7c43d445d877616dc477908d030a117418c42798b9609e27f5c47509ea13527f4c3ab07d9252620b85c112913f6e2d889389faf173c843908303460c4443d4f5d8b6a3d727e6c3e701fe06c27e5c5a11f9319d429f84349f8f171c2f5496192c212da7e2c58d03313a862e285ab0bd53a7e7508e9f0b4125e60b289789f87420c43e88790b060c54195414386ae0fd201ac1a502860432009c09f006a004a7dcc5eb1f6f3ef443d4fb58a9a42ba7d9c3af05cd3ec62db81869f5711d427a84ba9f23138c0854f8b91d6285c43147e18fc213527b6c05109853d862f281bc9ebf13dc2044f5d817e061a3f0c071228d1f6e3f087da92b704f482644af87d6256a1bfc4a1095e1682193c07708a614e49094325864e0dfc192493380ba24ca7adc051083d1836317860c9e03019c8924efb8cba201c34a4eeb85ae077a773c27f1ad50cfe19f81fe8317062c0ff4ee5868e09aa320c03f0c8242ea771cbd502662f2a76cc633220939f6872886284e7012c1394e7990ce227a22dc45b09a905f6029817c950b39e45428e8c916b22d48f74e799cf23c0410b8eea9cf3087c1128ed8950b39f410c8e7891971d8c3368a8484e7193c13981ee86cb1d8c321836482fb099c46540df8b3e05dc2c7817d01be036402684b49dc3085c0444eab8b9e0692754c62f043e1a4a6f5c5b70776218a6c5d08907e1300603b8eaa832f112431a8225032d04ee0bb81790369004e009813a954b05dc0bc81b6950b190c354430b8b9e0c2a504c65d101a1a52503c17b02fa452a045c2210115281645c861493ff0c3c6b7407f83ba240c8c4807e93fb131c00249f98b92095a4fbc539068d27ce1e883f083db0bcc0f649f18186061a373c6e70de218aa4f6c5a92166218a4f2c5dd0fd605942a4431f879a0c7c49ac3f1126a253a35fc8570d7e16824f0c15f02c600a24efc7a70f5e18aa4e6c5c704c63ef42f549958c42185c3db49878b5624e2131c3d904c525ee2d5893921aa17aa4b4c5ab127243542f648dd91ba26aa4b3c083021d255e0cc8563097125263288563083a23de06981988b27165c2c9854884af069447b85ea84a7095c1bc8252927713dc0dc4939876e02f40c3492d87d62292493c4750979244642589108eeb0eac3ba491d8fc60a6a488c4c110c5118e1af8462921f41f443d490b8f221e4c71c49058b5223d247dc2311251239e286812691c30654909834491af0f7c2e7887c91ab1b6471842dd876207541b082dc91a711f405548cb8c9e07ba22ec12908b9232631091ba918b16cc43148ad823e2622441c77f018d21161c382d890771c5c43c48398b4a155c2f342638b8e098a3bac23104a91d6e2d989108d8704a428f46b98a9e1e3c40e46978a0e153c2994667840a455232ac6c11101181637986e90c5511a62e584688c030f4c43d45f7876a1e64430455d91d2281229bc35d07dd145e38b887c8a270ae418044c38c9a1072260c839142912c68598860894f1ef40a58348892f173c137448da146218a241c597097512060c18494841b19cc106446da10621f2234c7c310f5119e344875088cb277442e44638f26207222fc42d0c5511763c2830088ab07dc190440d82520c0a1c4c71706950dc650a88e90bcd0db63e283228697277c43e43138aa617ba185c3df10f642140d243079fc61eda173c5af0f1e2182153c78f063109f6860886084f31f4443d426f87b2098e3e2887a83f70ac419541d9892e238447841af930e288a0c1c8e71429060632981ec82cf284c470849a8287234447d412d87c21344150410382920b4c22e40f1807e) (ReplayFast.packedGroup 6 0x3dd68398a1681bf037c7ba88711145037e86c834f058e037c8af83af1eea06fc1fa894d12a2423483c50d9a2be06fc0bb90d9142e230c1fa91cf22d143668af81bf02ee470c86c91cfa38219a48dc8853176d43660df8f75058e037c8af83af07ea254483cc8bf1a3231b468f90d919d6214c1f490790d1613a43628750a39b172c28b515f85563dd61518f751a3943963f5901b82ca0d1a7bac3af037e3dd48af83d307e6252c4a69087211a43941b48c9f05be0ae41de8a9b1a0a16bc430878505fe0c040f1813d18a624641f185e1203543961d7915f07a643928e5c065134d457e8af916923960fd28ddc5d907ca1fd48dd51cb929a42348e1cd1b1f66341280dc1b102c2038c014904d11a53dd61d78dc723820fb44a58951210623648e1901b06e631b464f8cc903ee09e46878421013233ac041822d108609ac3b68f74a393035c2e08408a037470c6e383af23820fb44a59083193e3324636827903ee343c8e3901b013233ac041826b1ee5406e40284370d46159c1359019202e1d943ae85612036407447289c10c19471e43888a0a387470c8af83729eeb3dd42228f76a387470416380df037a026464f8cc918da347c67581f700de020c7b951b98572444c33488552371230609488c0a38333241ab8c6ca37f0ebc43051bd8fea221a8ddc72d110d45a68b48d1a90f7160c43d483b8f8a20ea8aad15510f146e615c866907c2215c80751b7877a403417e473b8e763eea39ac73b0e6a3e2a8dac475097a427429a47758eea0eac48f918ca36710c401451b18652277c122c245219d259e26e8966a35f45dc7ae420d87d218ac079873b054101be1f585e3041a01bc86f51ad84721c4414351a9875a3d728d1c0ad0b62061a8cfd1850541466e84281a2a32317843989186a31f16242cb84bca31b25341f9518781fe24ea8c1c1d1215126b61e989aca2631cfc898518190ae09041d25113877a07943d682fe9f87176449d42df8b9e444a141cfc30505043616f810c935b282c50b8fd7135945e636b823104a1375606b8dd4a2eb0af43d28300a2cb012c06e491981f6246212ec8b7124a07dc1ab825c9f9724ec23a80fb1f9545561c3827b064142e685c88a6a29f0f6c0d24e45a11a218a4dbc0fd229d23de0bd82bb214d03e62db83bb0b3e0612079c0f901e523c61df82bb027a0c044db87b08fff04fc47b469f81d60f6c855459f94320c6222ac92111e1097622a83870501037e0de859f1a3e32d406f91550d3e06fc15283bf111e45e41f5872d21be05e442987ff074a0974310861704b2459212ec853077e0e9412090bd1b8e0ebc1f8894d211a13ec8e2825904ba0bfc3c291a110c212e472247ff911e1cb486f8423057a10843ff51658f620bfa3f9c3bd0de6079413a469f8e5a06f444783e50572214c0bc85e321be1fcc3f7869f037e13ec0bc83bf217a321c8b784751276170437384b501f603d42d0840f082200a43d8811f06011a7e27d87f50fe6223c1f282b910a60ef485e83a50482104c34f81e505fa454c2b791a122ea11ba88fc7b1060136de09e813f0051167e8aa8d1f07d21cbc8b2859f0bbe36dc14d458f82ee177c23a85c10b1d36de0de9179223e03fc49d8db6a2f3346c1ac8cc88b3f455468f80df0b3e32d28bbd0b507e5167e27d872f0b3e06f28bac425100145c684483f28b3f177c14d82b907d203fc7e684d5068205840ae81bf08fa0a841df859f039e00a409f81e905f945be83b8cf8a2d742240d2516986c631b28b2d15522bf223c68f50e5a1ca0fca48cc0f5005101be902891900de12ba8aad155055545663398073041d409e37f9026a2ab455468f439f87320e3c1cf89b0a2ab44cc156515387320e3c17f40f381e600a28a5c5af10c5450615e8528916b22d401e5139917e254289bcb130c552ebe5d7862aa2671cfc0de913187d2437c88fc23d01fe3f34070c0e105410bb63f182eca19f11ec29350a9857600a283cc23d077a05dc2e080d7214e09d417281989f170ef485390bd057a18aa722c5b30b5e391206fc0df19b539461dc85b71f16412a06fcd1f21521d9406f4dd58b820662698c273060923063c2830488271fcc86742df9182254a06fcd1f196a42a420982a50e5a13ec2ef885307d234c449d80df01fe108c3b4828d20f20b7c1df81ba9a63223c3968d3106e5167e1df81770572375216fd0bd05be0e922c7c8531f76168433a877d0a7e1ffa06fc58f0b3e037c25d4dd587d2214c3f987ef136134c615c83e9069e214c6988177077e0e9414681bd0bc606c48e18fba936342f44d883a49b970abc1cc832103ea0a8216fc2e305be0af4813862a9b8f0f3c88f4db79b6e41dc1fa8e511c8a25348468fb29b6f0ebc6ea8db71b960f348598fb29a9342d41fa4d31875e0fd44a688ef1a6235248258dc69a634234477875b1eba34c2209c41319b54496117827488271d94209511f879a377288ec2bd0749104e447872d082606f288cc5b31709444e07581a4a21b186c30b87fe8827177c1d7834f02f20fac443876907ea253484691c3134e03ec4298a1b077a42f41b981bf057248f43f787f3074a090431584130cae1e1417a88610b460662209c241077a4684209895b0609442e806830494370ef416f8a1aa207013420f50ff804605b284cd09903bd43e63be862aa1eb03940a589a6a1e3))) (q (q (ReplayFast.packedGroup 6 0x16cc47a5179a4521caa166c01700460512128c91f0ffa0b3412842c98dae0ee484682c90af6218a164c2310772212c48f87fd059245e292bcfe30f7149561e283a489931324204525382461682486c3511219494632887b6a49f193c381512583a6449238ac7150cfa1d3a926c7e5110d48de91b834883f70f540fd524b8bbe18ac2098739110d419e1dd9066a4931e0428682c4a48f0ac416c45878b0e03b284ac3d3212949162878528863f0ac41a8831ea487215416183a4a4830ea4919523d875a0fca91ac2b1246946be1d691aea4770ed44624a19a2be2864165523781ca48da91cc4c9134d48de0fa8284a46b21343e28ddc85130a244a5523387a648c61af83f0a45b252c8418468a457421c8418eab11ae039491548db91b60fd281fc475052640fc26a522b8e1a0a8290cc6c50f0a0ca28dec3e523794706335862aa36316fc37a8f5e9c8b1ddc4ca87fa82633acc845894d0aee3912095c12b026219fa144d0871d550a161448381050945a61658d04926b23ac50b90b6921b24d4486515f876616c40998184a2ab0f341f85067a3c62864462486587ae419a3d1c78f04d91e7e43283ec841b16dc1dd820d1f55180e3d186030f3d429e1d5825085c348648af80dc81bf037c15682e1037e170c1e09155037e05dc17088510b8606f4853873101fe22548b4888b01be0f041f390bd10ce46c4915897919b60fd44a590831a3e0f4c8e0522b86e648ac1cc8243018a066409f813d236548ae39880ff07ce467a914c4210a0548761d58254a4370c0402782fe818b06240625219803a005406e52178b9e0f7c0d14fd787be3f5a755c3df1d5547f68fe804505f9484e21b8138a423346c682855919d5483e85a8fe8830712640c1875a8b1f1cfc2c7520d8e6224ea905d0df066a12ba170c2e11a39482645192058bc603fc7e684750e7e0a6c26a84f303290b860de80df05c20ab28b7c243019a11e2170d0a723220b848b78cdaa407092c42f5201815a4802206c7850819239e09e88e6a40304a40cc466782c2199a84ad09510f947fe12188d2a3fb0bf47b981eea3ef193c382500f85721eb43d2900ea3e7215c8f951ef8e6e1cf431551ed82c20574014431787b2173c7f583170345447642a911ca3d701240258302a3970fac2f18887238b151c25751c19a3611a468751558eca0ca2033c06701251ffe2e083bf0ffd3f2e86f85e310a63f2a87ac80108d60662357c7770d5e1ec20d7c1af0a5d439628685a0a14f037c1525085a0fa41b61d583f2a07f13cc803501f83ea40fa80dcfe30f613de60e581d105fd117e26a847b08bd0c561f190e4818b3dcc06282fc85030c541404f7385fa194c1804f6987c60d12734c07502d9082623a84f709aa1c941044e65857241b20fbc47503ed385e06086df04a538562df86f50651115622a825485070f7449282829c270f4c1f94ddd87aa420c45b91550655371e3f2834690cb428c18c481d8572406a39ac48902710a1e1ee8717050d167e2f0893a864b19d43fd42e181be321a136c59f20950836475886484173dcc7b482231ef1082627b84d50e5218ac37381f78ca212d2070c46b0082421206fc0e101be21441de8aa5037e06f42e181f7047a0f9c1d282e105c609b419441f781be06fc2e181bd154a038442883bd05561bdc44a832906e60bd417181ad87c647140cc40ef82c2057482640e181be21441de8aa5037e06f42e181ad217a03bc11e82a311ee429c15e81f7114a038419486fd0dda099c39a862b0606437c33b813f0419038642885c3214e23dc11e83bd217a1ebc17487350332437c06880f301c212ba0fbc0df035a06fc0778851154a06f41de90bd047a23dc85382bd0f56170c19486fd0dda09b41338303027e18ac07988d30e7a00a410482a081df037c42883bd154a06b485e81bf0b8606f415586f7112a0ca43d387af03ee0ae407791eb2302473c11f813d13be00a4105816121e107de06f82ab111622540d681bd19b647046e38cc918da0fd44a58d1b193e347c0fb88b70f8a097487a8324835b037c0df85c3037a0ef41ca83e307ce0fac15586f7112a0ca43ae87a70f5e336c8e083f51296420c40e81ad18d920765a88ddd1c2e38548eb91cb1c2506b606f81bf0b860ef40de83e705561bdc1f183eb03560e4c8e788950eba01f466d91c107ea253c45e894b21060ca43d787a70f0a1da40d683951cca327c68f81f70f8a206c40e868d0a9624ec734841f039600845bb846f08d6133a734d0cf04d619d480f4e65976639a413c8e65239710b486742fb85f606628b4d16919b520ee1ea883a8ae315c48e5809086470c8c0a58fcca3d70ef41d2825905f919ce3398740a3d319b435351e5819602aa8f1c3bb1eb942961dd90a4a3c3142c3ee87a52281433e30290cf0c55477e39f82a0a3bb437c41588a6a3b703fc15050f185720d0a033c06721e1466e200904e90cb285c432512b9232269a7e2d12b10b9286e1de8a1b04ca0bc47e2414182820bf20a9c5cd07be09e40a9919aa0f30f6c83c51d787ba11a2299c80b0a65475617283a4a3a7246415d83a4a3a3078c18151cf877a078c09f82fca3870ae43f28344a1b3034486c40df81be336a032c06700ca06c28afc01902d943661de8189019642a417e5085803a036a83cc71705be421446b40df81be347239ac3e90e69) (ReplayFast.packedGroup 6 0x18ac00d841e8f4f06fc181813f203115ae12d85e10eba1db426a847b0b3a162c00485e511420f0494b87af0f4e4a5494c89df08be108c2b5529982f242f41f382a4a52b096c2f0875d127600ac3b4876d0bca002494a81bea52f0f0419452958bc2135423e847b0b3a162c0bc83bf11420ca43d787a7252a0a947e683e7032a01d485e8db708be06648038eb505c14a56237842324f2107a6eacdd514453ede7db85ec88db11b44cf50d78bd6435c29852938b8e18028b2c26b12f2401a84cc5c707a60eac7e8402b805640a22aec5c707a63f42015c5e102f2096c1df802b106e1d743b682a5127613547e683e70b16167423e8a0f00ea0a8485e8db707320c148b2819880570efc2f0817904b6002416385e51142450c2e183290f5e1e9c17a82f303321d743b4876d1276135423d847d233a283c06e801b005649e422f84230aba4262943c5a7250b169467a525f8bde474e24e83f4a1333dbc152854704ee001482c902320b63e14499863b2131465e2e18328a23f0f4c7df4e658886413a50dc1791cc9096e2f281bd24be179412d84f70df247240df425b834e06ac07d80f502f2096c92f85e5143606fc3b283bd223e460c8e9919705f9474e0e5826505dd286e3b283bd106e06fc88f8a1b23060c148cbd197027a413426750d9809a107212dc5e5037a497c2f2800911421bdc8a183bd02f203ec0d591d3217a06fc942825b250e4362948c0ad251f0eb40c3528d875e384a945c64f0e114a262aa8bde85df0efc6db918305dd305e2d385a5182d4a1e1e0885102ee170c1d282e3065138be27384e11c56155c7174bf1888203c22a3cbf10a8e2fba942c3c1037e06f42e180f51b6e06627e0d10f082e3f0432883029c4b1f143e88e24a507335c2a68cd8a5030f4c478527f9a16153468a527d8b5249ee2d28d0aa21716ac2d385a51a8d014e029910aa4bf179492f82a4a4f3006c8dbc3c113be0ca27dcc5c71f71447e09f80d103c601548db88372215440e2f288a0a07316fc25a42bb857640e280dd01b0609428641b8304a0730e7415e90a0a0330efc8c1901786020bfc0e58db6a023170425a4a69841629a2800c3d107e5306e2d485a71835040600b80150201262e4c58be69ef715343dd46b9a0723dec80b821f0d713ff632684169ff719348814ff787a245aa7b8d11f0aa6155c681499790a60ae44cb4f6b8b8a17aa105cf711fee3dac10c822504153fde7b88227043a082a7b5cf6b043e3fda7b8cf711ff60854110820a9ff7406410b8f7c9ee340047fe821b1ee12fc627384d917e13dbe8088f6f043208947bb4f6f9ede087c7fd5011a0223e2410b9024a4eb319c2ad8c70a3a705e41de90bd04b2078c8e952718ca21ec2885c3bd009a0144885511f9a261534684510d87320e3c18250a9886a188428850a38a7e0672004c009205317940df4f9b8b5246fa7bac3bf02ee3c0685e90a90749375647485ec92b7428c1fa49478df213dc8e448f1875e3dd48df48e79f660ebc8594321879a0c8235cd01720763e6c81690392052198c4aa454789c2360a19ac5a90b4e169472542ef833200a42c48126801300247b0425799ae155c66f40678b920f4412b40098012019c2ef888f0e5a437c2f28335127612bc2a3910d0ade107c780872d21be12bc2a382ee8abb251c689855119dd0cd60048067066a223c1f5872d21be0efc4298177217a222c0d388e7221a23c448c4335911e0dca033c00900ce0efc429817707d642f439690df1116223c15c87ef24e20e9407d833512b63dca19ac88f2376214c1df817707d642f403382b90e5a437c1d2800924e203ec89887bd11160d3c4ad8dd5066a2f646708cdf19aa336466b84e10aa6157435c4335866a2f9c5ee8be917a62f844c585a7075e0f3c93a433587ea253c4a988bd11d20cd42d384e10bde17b42e28d030aae344a3bbc8e90bdd0026033872d21be1ef41df888b111e177c2f28015027e1ffc0f180d10332133c2c58399060a473c3bb834f0f621da43b683730012194426a91bb00aa03948ce8079223e2f6466f8cd519b231942708553000a416410c9022a23f0fd44a6894f211a22f419a911f17ce2fa493bcfb317bd447e270810c866b33dc67f8cfd0d7233d2033c3bf10a605dc1f590bd0e5a437c44785e5054a481407f8fcd066a151c938910d01da0374033856f083e3c063b4876d08de065219ac72d054a3f3486f888b111e3c0415c87ef066a447a938c72d21be177c93852758b8a3f62473c9190576239a5fac3ab075e2fd2086c10d07e949ce27384e119c949c625791ed08fa135427d8194a23f0efc09f8f739ee6447a87fc5c50a5d3c067e6872d21be006400a854702d915762ae85ee81db007487f40678e5a177c0338f0109f603b40cc526f93e242d4836433b82f20cec0d8526d841e0d22861c643218549ae1d7908a8eff194c3d9433b874a0cec3bf490d879a243287cd0f90b4149a60e88027004205a41a6477f82421dfc16252678c961ee2932c3af06a20b2c8518a0ca4c70f0c6ea50ed80e643b201ac0eb00690b7e1ee82de859f0b3c3fe52619002010c00f8144a4bf03fc0de423387520b6a058c2330162095292ec11f20c937760b28fcc90f7420c426887b1bb948d61d7886284df420c91a858304dd496e3ee87e70c09448e33a9122a4b308c41d887fca453)) (q (ReplayFast.packedGroup 6 0x193c31983f907fe16741c8858d086a131404b8045009e012c0f48e8b1d223a547398e931cea066473884bd028e14e432d86b30a36124c04f8e771d2e351c6fc8b7d00be1dc40958614812f185c21a84c5098e194c327863307fe16742ca83970b1a072c04b8e8b1d223a547398e93028e14e43a2865b0d6639dc0d88e9700be1dc40db84bd09fa04420dbc617098e10d40a383970b2a06c40e581b709fb13f40de41b790a2214c2fd85030c9206dc44e4649873a16640c480cd135d044673983f90742167473880ab0072124c04f80291712044432a441b8c0e106c747843722fd181e0e586492381106e220843d086e3ce47a286070d4a106c76888311eaa4614781831d07420e5c26284c71ea20a8475b827f1925106e4188397073a0d346008fcd08351a9629d86a48c0f10dc1d08397073a3c5450192ab00ea181c29d8f55128619e447084c71ea23c0c1508eb704360c3c7734a039e2a0e5c1ce8ed113ee3c0c1a1821b14054a7642a88530cea4a724fbd18513ee401a95cc05b253d4ade2638eb0a01700cc4cd445390ae2154229453d9392402c37043418a7a215442986770682200a95ac85510a619dc3fc483190aa214c41892b0864b21544298324a55b215442892aca5673a1c2228e8aa56319d429c87f8907b204c7ee477f90aa2144179883d0efd4abe8639244a55b0bcc3bf52ab886e0652071c0e31d45470642b8855238145160258265228947de94c8f2b0ecf1d9c8fb52a990ae16741d185950b1a448c79851938bfa450a442c80f23262212953c49322094a963ae8f06a3ef215c42891f6a547215c42887430e8a3a448fbc26723ed4a8621b8534a53f110c8cc529d8a72200a94dc5351d054a6631787450d214a5e94b8f2708763cd294bc43f088a3c8294ac80d10323c72944c80f101a3c4a93cc6370a2a12242024d6d89be1b546b6463d8a2a18f43d0527585ca031a922c65f0d290cfe32f833ea48712748aa500587a616a480252318aae16947e351ff8e2e3efa8fac3d10b923f428e1c3b90dae35b28c3c8270d59460e4a68953126323bc84688e912620c628bdc35922a911de23b84ba9dc300c4770516584ca02520f0c03f03c1453e1ab8c668be345dc2f850ef8a9a3a82487c3d30b96243c9464e2d91de42926eac5c71baa180260cc0051f0a08848164c159c5a305426c8c189c5b139c2708e2ca19f341c68c855519d93ede2e38fb6a0bb28646734c1189ca13ac6085025a00e1fac8c250238b7a0662144c28907e940161d78fc71f7226844d5908d118646fc40583f0940328048df4ffb875e1b5c246906c9fc31eac94b4fc18e9a22fc4d24f8186be3de23bbc77712a512b637584ac9ef3474c1894f7787be11a2775c3a9246139f62e285530bd506de2b281b69cf30f747dc4e3d86d2470a6efc5e1230d376e41b8e78807700ec7754d9d81ee47fa161c2c32489091639b8244805b087c0164d878b86401204ec105013921161d8884492230ebc48849c580da27126b6c5a91cf9238603a88e095f30efc6db918306092bc6669855519ad15b61d6856c907f05ec921446d8b8e11b42f547af87a60f3c1e68dde8d733e0421d8f888ab7156c8fa46a385fe158c17e456da2f6061a015c5e5005606f22b5c0eb229d13ee2ca859d09a9114e33c862a85eb34a42ad8cf285c71cac21a425b89663fea12cd28917b506b62d385a51b2100ae3ae802b077a178412d85e5127606b412c8835107e210c4148f790eca1db426a859722820b8c029856d05f613ea171c42308a60bec17c4259835a225412d85e1127600ac00487430bca0b8c3b287690eda0a8c8b286a31f820bec17a82590ad613ec578855515f109663a1825b0056178449d85e5035a0b8c3b4876d0546459400488950eca1a8c7e082f505f613542ce83bd0416072c12c84fb14361eba17ac2f50416099435c8d6d1f1208747bb4d6d844e086c81246a3a2ca178426a859d0b16165c1de8179106e0da4415805322820bec35187af0b26117c0d490bc8f5f0cd4941927f0f5e15542a88d028f5f0ebc6ed8e3d0b8e2f6c9398fd08d471a8c7b782f58a8e0bd2351c3bd0bca099417890ee8ad715ac6c2854d1b0d15ae2aa85511b3913ee8f0842d05f10bee3d682fa80a7014c20c42fb83ca195a17cc62b0482433a171c5e112760ef427d84230d461354237842508f611f42038765252a20dc029841f230618742b58304835b17948ce825b0bc224ec17c81ad1f8200ac2f2800911421bdc3b4876d054613548b2858b252e06fc171820b0a8e49d417ad05d20b23f847c29023209e09fc2218d6c85c70ef413282fa835b1db401585e10bca450c00488a104b6135437b858b252e0b8c17a83bd02f20dcc0d681be85f3096c2f0893b005600242f284fb084613542c5847b09f6228437b929724f21ebc20f876905f1396e30b84348f4f1d7426a402b8eca00aa2b5cdb7037d00ae2f0825b0bca00ac3ae87690eda24ec2b587a71cb60a947e6853b0ad9396e12d85e10eba24ec01585e50ed21db42b587a71cb60a940df8fcd00ea0f9c3d687a50bc2135423e847b0b3a162c1df929908be403c6db82e10331396e42381951f9a0a9271ecbeb24e63f4c71e85551cb51e9e2f084d508fa11ec2cb8423084a4a542378829106a45043d381cb0c5607a480c81bea52b101c3d387a50f5a) (q (ReplayFast.packedGroup 6 0x215442b8f570ce218ac3298f590a2a06dc319806b001e135c04b805f10a600e4245894121ba26ec19287430e82134c13b893d1d723c14030809c864b017c347865f064a3c1229cc85710aa072c7958f2d0c9e1246338862a8747003c26b8097074612163af8f2a8747017c32d800f0e9218cc0f781b70d1e26ec86e894100d6135c04b875f0d0106de00784d7012e21540e58805036e0e8c409880d1eb23d9c3bf86030cea18121d1c8570b3a0e8c2ca858d03963d1c7a5864f100e448c7a64461800e003c26b809703ff1d7c7a7400783fe001a202c93d06670a4427d432598021cc472342f3a4f2204c86e89bb132509ce7848eff0a2a1d74723400784e6003c26b809700be215c42a81cb1d1e3a4c741862f0e9619c41fc84890c56194c74a82f3066639c41928993137626e486e9071133600f420280071cea14f430781f31cfe09948b182c705e21e74740821d13510c961928e8e86671d2c317894121ba26ec34783258cbe07cc73f42f3900e204c40a8e971d1620c47404273801e017c359874703fe3a3c741862f0cb612241398e7112aa25044ac895d21ba272c45889bb0dc2264c1798e73064a39fc1488c00864b3a0c1fc81c5043a22ac740878703d23a52179c7470ecd09ce007870d09ae025c8a284fa83ff01ac4ea41ef88c245fa007c43b001d07b610f805d067d06063a188a282df204c40c8f1a822320ac19240c9a34e431c41e4045a5723b4a007c097001e1d7c79d400f808a3c843038f390c66017c0078f3f126e07bc0648f0f0c0e3ce40078f3f126e0114790863300be215c42986710c1204443a1874104ca0a4c74e8efd255e1a92088c0450c0e3ce40648f0f0c12003c79f89371e4218cc02f81ed0d3103263038f39001e3cfc49b804504923c84736805f109205bc77e918500ee0c241998f41019224f479e40c98cba1dc431983f90d661d14306891b137626e443a887313924374912922702221b8c0e3800703921f64242849110b603248d5416f8c0e3ce40078f3f126e0114790816f03ce06020f7cf3d03da18320c0c6071e7218cc02f818103db26ec86e86a511650606922821f01423a1a0b7c6071e72197c0e2863307f2017c42b859d10aa0e8c2ca858d0396448c0ff862b1e823b043388771007a420479e400f8c0e3ce4790805f10ae167442a83a30b2a163442881cb0ca61dac22991230c563b0432c86711e7a1d141798f411dfa18cc1cb839d1e1e0d1410e830f101e22146b9800f1d0e118479a40459e42181c79c8633012e017c1c88851073a072c0b78e9d0c063cec24986a521ba26ec0f78f3f0ca61dac02281ed0302114c6cc8d6723fa3bf436b8ea91d0d07be79086330d4a43744dd849307f21e1449b81ef1e1e183479e867104e6182429c89428c13089c10e8e8712d63bf2139c8511b3238c4139822708c23a1a301c85710a24a2a0f7c9371e42214424981ef1caa210c139cf2110a23cd428a8e4a83df3c8431986a521ba26ec3068f3d092607bc41588431e823cd432e85150d1e1b5c6e241ef9b921b5c3ae8e5282df181c79c8f21012e017c139804b22c63cec0f782c70ca63cfc49b816f05e23b0428d803d116a18244af877113d63d04301882b0daa1b5c6e4416f8c0e3ce402581ef0ca63cfc30b82731e763c8431983f9012e017c428816f128631cc29cc85510a626bc7a0853910521fe24d7cefb0ee219744dc89a99352359c57386cb115526a636686df15ea22aa4a1cf3f1e42214479a85151b2235a436f8d9e8c1318cc01e88b521ba18244d44937900e20544098f411e1e20c479a416f9e1e089c0b78e869167099474e40458ca607bc0f680451e1e089c743489d9086227a3d8c43b012e1d7a3bfc85710a2493a3b3c48f020a13c23afc85710a2193c133870882df09940b746a580724a9a340c46b1d4906de32981b685e70bcc3dc467384d23c6232ac76d114519263af82688bf7210c8a145f99b1a36143cc8d7089fb1f2c912443b8eda2144429841b8bfe228a10dcf030f7a0e5c1ce8f15068a086c1878d7484d3215c42982930ce507fe027826883d320dc95641b790aa21443d840978b3a163425b82730969017e21b805f22fe025a04fc59d0b1a05f48b284ba80bf027c303805f25423ca204fc05f086e112422581b7013e1a2c3408227043e14d47908f271e1a3be43b388310efe30048c290071e563cc4797827705260c2429287711e5a1f64359893713e906de29a812b900a21544298f2702564ac4798412b900a203c4038f0d255a3cba04fc535013d044635987450dc9027e7908f27013e3cbc0888ef9230a401c18484c50a4a14e47968f310cb647dc3b888b28223197c2628f2d23ee26e484b87d3256d027e42b859d074616541cb858d073a072c329877f08a6448c95483451e1a3be418788351aed025e02f84372535017e0e5885510ae017c31586710cb216542c6859d0746448c229841b087610fc221863307f210dc8bf8e8b1d0e39fc74b8e93098e39cc13f8061038a4a8c3b38e910d661c844e889d9244a17e43b881ff1d2a08743bf8e8080bf106c21d843f088610dc02f917f1d0d017e329864f0c660fe41cb839d098e017c02b807500ee01ac73b8e7f1d163a4474a8e730cbe131474986b304fe025c74b883106864a7204bc1c50ee20c7430a85f90405017e30b84c70ca6) (ReplayFast.packedGroup 6 0x196c8f39097137221444298635013e080401bc743100a227a000c09902d600f431e8039010e0d3c00388491d0e39fc7498e7b1cd6071432f87490c6a086404f89bb137243744809097139e01847398071006e02b4052833f001a000403181df122639dc1d88249032a3a5c08b81fd04f607e413b9147055205943b284351d22188c39a89c5009a3a0a0fcc84910a6383c70588750e320fbc912894b0ee60caa08bc3b1001a07140fc831b0562045c27e871e822f1adc3598116867f001c73d82190cbe027c4dd8901006e01c44dc90970c6a0cfc8f38277061204448a38e97232a069c73b4037800e39ec42b859d0b1a2144738803703ba244c74882490eca1f64382406184fe018419f416b8c7a05ac04c8e8e82d7151c31e8853007a3ce401c80871ea2001c7768f03042e00c40b58851069e042445145478c7a3ce401c80871ea2001c7768f03042e00f4018816b069e151c8a1810990a2214c6be8d8d1b1e2fbc9468289021225346a888ef03663eac69745478c7a00e40438f510eca3d3c35980071dda18ec3a18f391e06085c01e803102d6198c0e1834f10a620dc415889b1ea63d543b88ceb1afa2bcc6c78bef0a8e0a2445584e11aa2271c8fc8ddf04920a9201ec63d007a22d2332c85510a249c214cd2591299021e42888530eba227c3e98805106e20ac04c808705320aaa0c5c0070c6a18c47794087800e215c42986710e8209dc45a80870cca3a5c73d8e731cfe197431a80610432062a332c6650c6a00c4112890b137222e484b89331df9242e92286950cba3c2a45cc9b91382425c8c4893301123aba332c0071db63bcc77a821f126644bc77d4087800e3bb479c8f031eaa3adc33280611d1e085c0838086916b22d479c8f450872111c794840b1d1d22d694b840b0c7f4acc224844b1e69102e035840a86670ccc600463d90824852043c0871dc107863b8863f101218f470189ef0d3a22e470086d703c122ce035819e913b19442294873872e0e743de83452195216e48590bf1bed20f61e883ad0b5620c68bb8186902b1cb47e548139d66422416f480f89d63f42406c399071e0bf23ecc7070c9a12da3e9c85110a622723d8c1d504a51e766328c7106be31823c3c25b24a20ca2249d28319b5123e00c91728917122c2478fa109123e7a247c48f0926413a245d05b1f4a122c82a477f86c60fd229bc3a90a6d1d9e41a81708ebf0eb48bd46e18f861802352c4eb24bd1a3e2d28fd88d030f4c2e384b18b5212c232cc4eb0bdd06de1d681b68ca7171c28b464f89d618e61ee91fe83e7171c0f9463383de098a307c0071dd23b7c28a8ef28c1322ec4314607828a0662301c3d91f7d17ee1e8906c8be717f40df453d879e0fca29ccfc10bdd13c636a874c89df0f4491e44d1875e2312258c3af1fb112a62d583ad23e9127660a84df18210f6e24e83f0806b0f6c01a44858f2642c21d1c3d3074511861e3819888a30ae41f28dc6880b1e3c1a043a3875248b49194341875e12c2196d0b503090c9686a85ee85e70f7423642f187a63ee2171c9a1211a0b2a139c4e11fa107fe1f28e3c83e713842f641ef9f7a179a0f6c15b0a3d07ae92185ee83d317cc2d041c9934217ba0e3c1c703921ff20ecc0bf03b106de1e983f083031e1409480f882570cb4268408980b2041c22480888117016c045409f8c6a1a4a045c031011502761dc86d70b52218a04dc4a90c96105a007c6752341001e0078451000d025e40a816f1e95017e94492951e9901161dd90b31bd5003e0078006807b17f42fd400f813e101a003c00f09ae001c01ccc0100ee1012003c0390c0e001c007805f007a3ca40198639091244144ae88b1008a214442984ef09e217940c040458c0e001c00784d7012e041c0848eb7228a3a8a01ec039000e003c26b809700be215c429874b0c5e00f477c865f043e017475481ed137209dc84b91e7008a123c74d809b228a185c75887d31e5a012e3ae8740808b0c24303800700f2003c26b809700be214c6c18d9b08de152c94e812b1e62365c3e885671b2500f600780390e96001c26b809700be122480590dd13763aa401e82271dee07a4784804513260bcc4038eff10623c2a022c65d0cb63c2c783883104e500f602f80070072003c3a5900b21ba26ec754848909ae025c6ca89450cb64a9201cc607000e003c26b809700be215c42a81cb00721ec47958f4f0066122c752804b008a3d5c338862b0ca63d6404e8f050cbe087c02e914504ca3ae40f581070112231c8c490dd138200f44be8ec705e23c5a04ec7b1008a07cc7ab40458f62003c0228f0518021c3426b8332808b1ec400780391e56122c75286071e9e001c01984d7012e017c10f816b228a3ae201cc00f09ae025c2428607001e135c04b81ff000e00cc03c8607001e135c01c846f012e214c3198ff312b2258c86e9097119e26ec04e8d9b0f6218cc04e800700be0114782865f00ba49148f383090f8a4a7400140458c660274003805f0396114c3298f591df6000c1a08044813b001c00784d7012e017c113821f0ebe3c5c78281e9106201dc49e8f5900063d5c32e88070e921a3a01cc607000e003c26b809700be16746c1875f1e9e087c7828c010cf201dc49e829105c5001e303800f09ae025c003846100721d7c748403980d61ec434083a30a7207bc3d88f470396)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27e2ce858d10a2027c26384b501c63d5c3a48f3a81c71b5c46a409f8b3a16544288853005a135204bcced0eda1d7419940858c5a3c34740803f044a021404b87650eda1d7478b8f0f1e32122432d89e2812f00fc042862d10a238fc1348f190cb603244a289e31e3626ec32589011e2e1b7c32040858e8609a478c865b0e8a032478b864b1e3500de02e8039006e0214225843f01463a0a042cf270886016e0518e8a806f000401c805d012e02143c28089039a00dc229864d1e8e028c0038ee9044618fc74584c500623d240a4865b22224a6201bc44b00b6027c01b863e813f01dc262832f1d25016e0e684530c9a01dc225805b065e3a4202dc65b0896025c04287850112001c1ce839105fe18c442880a30c7e39ec11182d3253226ec48081dd03b639c412484ab0eda016a04bcf13013e10fc035832f1e19021604b808501472144429802d006d026e0e6889c812f073422584431e9622747934085839a3a2c74a843f113a3a0a02ec0390002001c1d08391073a01a404c80850c7e025c04f805d020639ec7458e95087e3a0c32885630136028c17e8e751d2239c413a80e28207001c1d0859d072216542c6839d0b32112c2218ee91e963c9c32885630136028c17e8ec31e8e09d474f80e385a209346b2409f9e26112c74040979cfe112c77f405d800e0e741c8878505fe01a41cb805d1cf60b4c0308195068639dc1868d6e80bb001c1ce83910f0a0bfc034844b1dd200c4031814900ba23fc0ca9097131e3b3a044c09702de3c4a043d18b0d290216000803900ff319c034c00700fe01a476e407f800e088c10e8eda80d3088c10c8ef680c73c4c1698f4a8073026401c405d873a0e5c1a28f131dfe01747a6405b80b6018c6d786d51b65018e36f86d71bf5016e6ff8db50db2381a01cc0390ed20004003839110a20e7402d8e811cf625cc74586ad230e20cc74b82ff1d2a0b4c030866d11961aa474886471d0614540f08e0480c33a5c0038e7b1d020e5c1ce8e7f068a017610a89fe80b700e4000876912e61ab4419805b09ae01740308447087a01a47934061800e0e741c882ff0b3a16340348365096a018411082171dee09a4199406190a236246c685f91b061b547ac405d800e3ba422384d7000e16742c6806906ca3b7c30784b51dde1224715405b800e2144429805b005a001202dc76900d2016c4288853044200b4787405b8ed21ab44198973000e0e741c882ff10a2214c02d802d1e6a3cfc5f88f2080b7214478d85f91e263c342208e80807b001c01e8edd1de60b5475d403d9d920b4c16b8ebe8073001c77680011e2a215c1d08855072e214c1ce80991d1e088401880391e06017401e805b1eaa0d14187808f15da35ec484890102923d4c030862b0ce23d440318f390eda086c38b8d6b098e0a82031c447087a3d1479488350cc901864288d79000e3bb4018862d0ca2192c85d8f291e9e10f436b8f390eda35d202dcf03000e3bb40188f15044221541cb8853073a065433a8ed106860c343fd88051042040c7a9403d8002026401c8f03000e3c547768e8f04420e5c1ce88731eaa065476883430d5500e60038eed1d1e00c478a822110a2214c0e6803d1da200e404588c721ba240401681491e723d4c22980071dda19443258f290e6a3d3a01cce8f007a2144429805b1e5210f401c405b839a114c78a8ed100b6001c776803104420e5c1ce86511ea605244819189010a10ec79c8447020e3d1475b832705223b9201ec1cd000e3bb474780311e2a08840e18391073a065480384530a763d543168f45102200f422084471e523ce4328864d0c920bfc7a988471e9e3d4416981490ee22d1c33086b3140900f67aa8f151e8a20440038eed07220e7401e8f290ca20bfc7a9884705a637d201ec0071dda088434280f11d8a3d4c3258f4f00fe038a01cc02d1e7100de4b58332805b1db420d40018876001c429816b000218d4317818b1bb63bba000c001007218f4043803d02d6018c030809f00ba0c24003802d006e27048c48111026e3bd201bc65f10a2214c01b402d82d600e431e8087007a00040318061013e197c4288853005a26ec01bc693006e4912016c109011205ac01c863d010e00f4000806300c2027c32f81c5120200b49124109807a2a1a044c039007a05ac000806300c2214c3e58d8e805b00e431e8087007a05ac000806300c2027c4298d8f0cbe001c42487c50d2a26e44e09097231224cc38c82391e7a3bc4737803103be244c04483b10059027e1848063000e21444298edb1dfa3c1c0e1863500621d2408b865b013e00344dd89bd120222c408889131e16092408492250d663c143b28707114611fc2f284ec8213214c3b887c10f963c2441b8e4280c7001c10f82251db50186000816b007a18f401c8087000e214442980611de23c1c31a865f00ba08048f38805212e227c4dc8743013d0186000816b007a001c42888530cb6042402e806323ce018484b80051dea26e43a4882b1d52227c3b28eee821305ac32d8001007a00e40038edb1dfa00c43a4809f13824624044811700b63b2c01c8eaf1dfa000401e834f034e04240de4117800e3b6c018865b0e92027c4dd89011226092431a81df058e27048c481971d321dbc8d28ebc80c7196c003885300ba479c84b89b91df601840028ef30e92376c7548eee80c3) (ReplayFast.packedGroup 6 0x30c5874365954e0d645ab8b4f0f86243a1a9cb5906b22f1219fcba504f22d52199caa70f8a29f2197c9d10e410c9e1a8831b875e42bc430430f8b5e1e3c2a78a00861b434c73e425f82f2097a16bc03112950b562ab805a84f716a42f54271877e408a134c5a911e1097e42983eb217907e60fc8a8e849b299455982df14e908ee2e18460844f2b843c88ac8843f087c59a422390fa1d1c2f6421f8f222e3210ec21d166e1e3c5a2421d8f221e645cc421b96862eec3c88bbe842f2ecc59f87911769085652a8a590f2228f20fcca79026629820efc1cd0042009c0e881691ed205b20eecb57160e41dc5a64039945a077c1a78a81042a0ebc01c81dd13e6252c4a6908d03ba0ebc44d81f9154100e610a8a8103be0d3c1fa894d11de42348f180391515085644b8aac84270d441fa41df83be006c013814483f32314545803111222aca0efc897155a29e444b889b150207e40cd81b303ba28b455081df151622441068ab283f32a040fc8a3103ba2b740bf81df151608344488ae4841b4a34100c94d03fb23bc846803883f32a041da83d103f222441f9894b210e3aac55941f981ca22441e883b507e6252c55981cd210e485c0a590831fd61ef41a488d70e1a174c2fe85ff0b22400c53e8153152907860bf81b483bf189c30e801b004a11fc36a80bf01b61c0c7ce8f8f05aa08320eeca65036629820edc19b0369070e1e883d315c9050600d802703a2072c0a0419f82ee21441e390bc832f188c0e6862903a20d0c1a483e50ff1062e58b8b050f222c6a0b7caa714f21e44556416b8a0212e20a4cff707e9051e3fa829a82730f8415041378e5e221a08bcd8b034504462da80bf0ad904261e891710ad5040e1e883ad20fd03c62d384e123e9038e2e2805a819314340af85488147008c00f9018813f1fc43f6862a813711a483e81b6812f17242b54093817a11544c3408f875e12341f9408d88ea0f1c2e1870102e2035c84e89492199022e2e385a511760b2a044c54d0a0e17a40ad8520810b08f406580f711a501fe1d6832d036d01b60948e2c80d31ce4399862a80c7097c13883a480c3352449c405f8d76124202ec8230475016e2d285ea8027069485280131f5500c62e78030807b23b450580388077104406984b680733eac6f58033815a1b142fb403187be421c8418eab10fa03943868fb0803b141c2e28530801f013412d841f0ca20ca2001c7630d61000600780011052464a000c05b007a000401c801d001e2144429802d072216340018efd00e211240198e7e8007464c41a818b100a01a4003885110a6197c01887430eca1a444dd89b91202425c01d80031dea3d040ee84491d4e084c74b403b873a0e5c1a28069000e465402e8edd1e363b3401d806d034e43ac75f405d90a6214401887430cbe062c003839d07220bfc034858d110a023c02b803300c23a541698e7a80b7003c2ce859510a2214c01687a7006100f60008039003a01fa01bc5a90b8e1822019d1d90be6067c0cc401d8002007400740318bfa228a00ec39d072e19e40a389f6801f00e4000885700ba0734019801d00be003c044401d8066017401c867b0002007404d9025108d00760198001000e21541c88851073a0074328856305fa1eca00ec033000200dc003839d07220bfc6fa803d00a201740e6801d006201cc8484031806e001c1ce839100020bfc6fa88531c8600c42ca83970b32016c2a483471c7638343e883531e39016e01b85950002001c1ce839105fe37d44288e4110a6390c02e8599256a30047e68d5d2006282c1658e36803b00cc0008037000e0e741c882ff1bea00f4028812910a239044298e4300ba07342ca83970b320074011805b225635740318d9d010a4ad480188ed214a06246a14085872e00dc2ca88531c8600041ce85990a920d1c71d81531c19018e4d9834721c5016e60080631b3900c6019800100ba07342298651006e00e40448007073a0e4417f867b0062211c6fa803d00a21664803859522921522018c039000200cc02e81cd08a619440448007073a0e4417f805b006e35c40ca90070a4a073422986510c9a01dc01e8051011602344df89c1131a46240188ed705a63b32018c55f0062021416980931d29021642880851e3500c60188c1c811b0734229862d0d2a1a6432d8743011a0b4c339408d8e8609a47b1408b800e14944288eef1de602142af88e51382183434c8ef10e8609a2042c79919e1018e08d91f080b700e40038ee900023c4c1118033006e01740e68391073a114c32882ff00c635c2019c03700ba073401c8001000e00cc7748f131e4e114c04288c7137602340ca8ecf0116016a046c0071dd23c4c111863500be3d3432e8694810b001c774803f1e26088c31a885121ba240409c864103be018c3258f4713361b6436f8f350eda38fa019c03700ba00e40008007010a3b7c0038edd1032401c29281cd08a618b40518e7b044e00cc04b8699137626fc4e090dd131a46248828561253e023402c84e113fa3ab204bc0070e8609a4778865b0e8a0324777864b1de5021602e81cd08a600dc01c800110a2214c0518085012e1d0c134809f1e5a1d240168f20813f088c40c862d007e03c404f8641120624048c489bb1fba282432d8e931eca4ae40ca8ed4813f1d0c31688510492027c32587071ec611fc32d90c91db1)) (q (ReplayFast.packedGroup 6 0xd02262c1cf03960f0c13a44bf8b52023a253c4a71fd512ae2df8328889f1a2c041844e867b0cf419b83a48953272c4f441838dbe060a248c3c7232d123600c801502d9122634680830ab23e22230c3b912b6218a22fd1ed1f99114e1d68fd887670da41d943d582f2205212ec3d504b900762a6801c80c7001c031403b8b8200ea228c5c70dc110ee3a990c281931774064413787d204da051c0190145106e1b4845086670e54199440d8dde4312128c3b104a10a0e426828287b70e4c6e540c5877e0312170c0ed05c10ece1f0900e8743176422f439b879e1dd2029cffd00a50be67f782f885770e6c15d439f8752243218fc3a9063d0e5e148903e87230f9492543898c4646ca1b2c0c112cd0d161b491b886670e841cf427f878e05c438080d724c61dac3f4423387b617aa0cfc1cd24d10606428925481230244516415187d20e92082c351056208ca06cc3ad07a2172425483f3020a45aa048c0d910a2067c1e28091154a42f20a0c5c7071103e61d685f0812303640df827f07ce0f8c0d583cb01220ccc07c818102a2050207cc0d9114902460e6801b0042072c44a8769012203e20c0c0d916ca037c59f83a916562d441a883ed12960ac41998bb710f61f145d9889501b22d441998bb701be2cfc1588b6507522cac1a883ed129621ec3e28bb3210609e45cf819f078a189c31187410302162c2df9178867f0ea44074333833e0f1412f827e85fb00ac06f4297875616942ae427f81b206f211cc5ab20f5067e06c819f037d08761e98110833f0a9406c8573033d07e61d98f5c81b3226454080d9033e225c15583e707c20fa413f83f51296420c5598a6506663faa06dc3d3079e2cc206cc1b502f217f42fa85ff111a226444b885101b2087406d90bd078a21ac0fc8abd1f462ada0fcca81235e0f4c55940db836a189c311862907960f9c1f181ab03521d043fd84d50b26298405f91af16e207e45a58e251f5903660bc88510c4e188c00d81cf03a2009406c80db078a0e9414b81ab1f6108760da8a8b02f2223444c88510c4e188c0e781d10bee21ac1d283e703561d047d841f996d22c8c38b8b70827307340e781388303189c31182770e8218740e681c1039e18a40e5889716ca28ac5d78b51176e037c38b884d167e0ea4158835107e6252c4a68951210621ec141892f11a222fc8e687cb0f9e08e41188b9f162606043a6874f0d8a18bc1948275244a1e1441a8837015a231c16d903b203a12fc087418189d210845bb4151833e0f2c0c081f902a22a820fccb6916e2077e27591fe830316945af8b9502a3170c1e784eb02a215dc2d28b9b0ca60e2451286c511863f841f983a9166d054627583cf23fe2aca0a0c3e714e903e61b98a68804f2984556802714f101b626990de804f286454740138026298410e8141155a009c07c81cd03a2072c0a881df030201b41c583450fea2aca036c1cb03be01b45838b5903f2224c5a9406d875a0f348aa806d0f3d05460a8827f954e0d6453e4151839a07440e58181071643c41a287f504fe054207ccaad028203e45304027955a050453080f9155a08740138a60829f02b48794141807208740a083bd14c22ab4537889b029d087653082fd043a2ab217eca6105fa03e455642fd869e0bf45568a65154e0f444738a8e85fb29841a78aad0b6e28b40308a6f077a0cfc12f8ab2843b224401c83691136087213fc3cd07a6070c0b28b58843b0d3c2db8a7d15660f3410e833e832f16c403f41518b6e0eb41f9806d11e101162d888f2804f0ef40c0401385fa298455680450026097c553802706be29e41de8a6f1126053e55090131459009e55682fd14c20114009825f0b6e009c0b783bd14de0184516402792b60c62009c027004205a41d681c1154e289c54a8a6507a217340cb827f13e6239c08b82c7129625340a78151210e23bc0094197954e0d3c1ac819714f909fe2db83ad04fe285c0b7886084ff0eb446189f314c908761de827e83f3256c48340f9843a07e407c435383a2072c8b642fd9122011213fca6f1ff62a8204dc3cd011d01165568ab3008a00e404d834f14c2072c2db9281251a01b63c2894d00da0c0a0c0c1d103960bfc0c082fc8137011401c8a610c46073431481d101361ef4401836902820e2c1de834304fe2f2458e85b700c2297213fc027004205a401c8141077a29840e581df1752172c58d81cb14c200e40ef83d302820ef41c581cd0036073c012835301b23e547f481a712963e34841887f0e1a09fc1508b2e86a702f452c41df87a60eb42db81de8137011401c8a6101360ef4556803915660cfe1e9833e8137011401c809b14c22a541a98aad07a60eb42db83f11296420c13c8b0711e628fa1a9cbc916b22c7452e83cd241e412a19fc3ad03a2072c2db879f118201fa0efc79f081a01fa04dc1cd06d2077a022ca61008a2a9c31486230ff2073404d834f03bf077c1a4409b95660f4c19f809b17510cfe55983d3075a07440e585b7067e1e7c03f87850f2204a459d8305077a2c3c0308a4c867f0f4c04d404594c20eb40e881cb008a2f245ac8bc506a60f343af879f129a1e143c888ef169242940948305077a2c748258a5c808b0eb40e881cb07a60d940db894b129a420c477908d067e11a45d480450f3e42947d590b70d8a1e1409480ad16760c142fb83bd1706) (ReplayFast.packedGroup 6 0xbe66568c2d0266339a177c5290b12165c25d84068027004c22f405f8026017a034c01300d1027e009809e852b004c8e0425f80262be2126c01305f1092e00991b68453004c1774227802643e210fc0131b6d086e00991228433004c8f6421780260e4210ac01324b5082600983b283bf004c8f741dd802608220e8c0130741073e009912a839b004c4db41cb80262462079c01301e5070e00983448383004c20941a380261f6a0cfc0130c09064e0098d868317004c393413980261f7a083c01313c1037600986e68173004c4ef4091802618aa014c013005100e61d4855c804f1f8c86f402584620a1a010c8a124160dca00dc5b3011d004e0e681cf004e004c15181df00421cc40d18039159a29045848b71003611d427b802501ca0a54755830b245623f43de88ed1446412c55c818b16c209e40cf8b4a804b068c56681390e562d2c0a98b608037009c00982a300722c245778a4103be0244313861d039a006c0e580250e1203745ad86df01823e4c7cc876904323ea201cc021004e004c39881a3038600e40ef83af054602441f9894b129a421c47780b9020e2b9458e904b1582062c5d585cd10ca06945ac80e50271062e00984f708ea009c3988193052a1caa05cc3af0e62068c0e183f3129a42344a581cd0036073c01280dd0316070491583e1017207720e0cb1d20ee2e3a05cc1752106421c39881a303860ebc425874304ee18740e6801b03823aac90b8feb11ae0c5c07480e7063a053433087cb06561adc39089d10f0641dc51488af244a2dfc20f80b908063e5a0d1c1cd039e0f9c8ed418b95a21d6c562410783be4a344a688ef1296420c01c8013004e1cc4151919109ee041c562904b14c2062c14a819315ae243c13c87bd033e2b2a0c9c5c102ee188c30e801b0c52074421080011362063c20e896c831711d47d881390e562b6c5658ad70fa24a4a083c01309ee11d40ef928d1296420c84383d30072009c39882a3039a073c2e7922b03463fac01883e1052a1cac0c58153020e2c3a0c5cb51169e14ac3404107a51a252c8418feb07a6173c84381a31d5605d44a988e912a223641d7884b1fae054c18b831d173e2bec19585a90bda12fc1258107045100e600980270e6200840ef82a3039a073c52e8a37251a252c4a6908d0eb6291c8c8847509ee28c491583e1052a28fc39581531499008600980270eca224c55281d10c46214c30e862907d226c40ef82a30c4e00e40dd8193031e3d7c0108b65226e294483b8b848043004c0138893154a074431188530c3a18a41f489b1007206ec0c98765031e3d7c3b682a3039600845208b090a022d6c27080048043004c0138893154a074431188530c3a18a41f489b1007206ec0c98765031e3d7c0e780250042006c7ba888f03be0a8c0488217129a42347cd82150315085e0138013112606ec55281d10c46214c30e862907d226c41d3888f05460fcc1fa83d10a420d8c57042159f361d6c10f41df81222ab201cc0ff039a073c1f491de8027024400980390bca228a01cc039004e062689882ac82df172428a4039804e0fa442980130bca00e40dd40f1875e16a427580978dae423a009c0270122188c30e862903a2004c4518aa514a2037c42983e91362025c0dd91310791025e00980911146214c01383e90073025c156401381222ab40488013150215840e182ad007216bc5cd8091007216bc2d98577075e0fcc4a590830ac2009c43e870d01e20a547d88a8a81e307340e7922b15a5004e01386270c46187442983e901e2004c09d8f8a8027024404b801316da2ae453c8a1916bd03c60488aad012203c442981d10c46009c1f4861d0c5205dc4d883a71122073c012802100363dd40d98a6f154202445408a650dae17ec4a6908d02de217a078c01315722c245b48a4120262db206dc3dd0b52077a01cc3af07e625348468013011e23c43628785098a062406b83530072086c462821e804f0aac0138a80812f05dc1e190bc804f036c42982a50122009c0bb83c30b1a097c85e83cb07ca093404b8a470b6623c404787850d8a223c262821503120d4a04bc091054a036c01383c304be214c0bb90bd07ca0934449885302ee0f0c85e83cb075e0fcc4a5908704be16342ca88f1011e1e1436284c503120d4c10b8097164a03c45634097812e223c1134217911e085a126ca59165e2bfc5718b5701d60d5c0a485c911262ed2013c0db054a024400981bb04be0ef401340db854a02441268b7116622f2406d8eb3129a23bc846859d0b1a2e3c2d988f1011e1e1436284c503120d4c5a482cb173509365408091155a0244516928d1296421c2b58561049915ae946894d211a23bc04882a50ad6167653090a5063204a43c28353004d15ae152858d0ad516562d491188b1b035c37c84c48ad728b4545928d12a623a42d981f3153515860d980128abf13842ae45478f2223c2253d083210e173c25381a28a431484574809115fe28d400d81cf0042009457782a5055a41dc57b85471602214c7ba8aeb06be223c57e454795fe07340e7928d129648ac8c88ac28a43024457f8ae907720f2c57782a507e60fa41f383e112962c045618fd715d9145627591c286e316a41b882ca880b0d8c20245018036073c010802507d22bbc7ba81d5166513f62a68fd889db0ef44cb421594aa296451e821506be))) (q (q (ReplayFast.packedGroup 6 0x46d42d084bd247209d4286805102c64132136c3f907fa28444bf851f149503c62d48ffb079e0a6c51d401184da004407884b50a03007456c8659134226ac84688c3013a3acc5889131165103c62d487e30a02437c447829b01e225344a9908d11d248d42f786590d8a135c5c591c9055103c638685a9075e3acc5938b2d0b8213ac078908f07e62c0c36283cd01ae2c8426489788a0300f40de4011807a037c5a08011172512d64478ba284db140401e826d111e2ec2136c501003a13842f789a1135642344618eb3111e2b7c596913104d9117e0ba85c913690726286815f027a25c20adc03d07f20ff40ad8889112a07245dc8b9117862e742d284b50f0a14740ab89a108bd12d601e8bb90b4a0fe41fe849102e21b1458f84b5134226ac48f81571186147c094823b015a41b41c0921c896b00f45dc845f8cb2297a0e4c88916e5056e44a803d11122ee45e184df173a169c1fc83fd07f6072424a86c509221e1428e815b0bdd072646681c8803b172400e4311807a06bc5c985ad170d06be2d285a7170105562d4884b07fa0fec4da83831fb100760ba83fb07fa212c2d4882f134209ea008c5af0b39003601e8a9d14c600342d28a90801b00f454e83fd001a1ef4008400d807a2a741fe800d002343fc86889a31ed5003601e8a9d0b8a14940068aaf00222ad401e8a9d08be2a42008c03d153a17141fe83fb109a06bc554889515062a8c1e98a2f101e0dec4da400d801a29fc01e8a9d0b8a0ff425a853106221834541400d803a212c01e8a9d0b8a0ff41fd83090be21864425803d153a1844008800d07fa182c1fd819b02aa238c2f589b5150627ec4d0837b0c1a1f54846880b10c112d601e84b5153917c601e85f115390076425803d153a17141fc83fd035e1f445548a7f1522167453d83bf06d2183c0a5801d1306055c28f851d02521e14289460f857200f454e834707c6299c1fe83fb0c1d1866533860f82ea26d2306c5a9075e1832186c5a9061a23d2306c3fd07f608cc1c18385136918268368b0c8be30ff42e290d6896b43444d185ea895b0f1c2e1800f047601447ad841f0c9a1242023c0470985117e2d283c70b8600f41fc83fd07f6222402d856f133e26840ab851f0a3a04a43c281990922096c7928f2310d106be22f8383035d117e42683fd07f6172c3e1898484db2f043ad8b14807b2a0c1368a870bfa28bc2ff803d100a12b425a889908bd12d6256880507f22a8c34384e90be1117e22f8a90895b1564548403d807a226c55441d98a563faa01ec03d03b22a345548a671122225c55a8413155d00f60ec8a8d07fa0fec25681b314c62aa454b81731122225c55a8aaf109a172c01e85b710d112b6517847502f216e42e9826d0002168428684b50396142c2fc84f5085a134c0d986090bee258436280910d7a12b42068a6314e23944557460981aa0aa225ac17908ea16e42e985a10bf213d47d8842d0a8212bc3a086190d7617dc86c84b48bf311d42dc81790ba63f3407f8fb10e7a44242a085f3800216822cec3f907fa0b2c3cc912c83b3167454881d904da17cc44d8aa28be72a1c2ac8aa88b3b07645518a9111362aa42b08899155d165652b8a4b0ac2296a22fc45f155d161620c8417002a396a226cbbd172e15845e041d98b2a076442683fb07fa17e42e7817510d2252c2268aaf112e1674554444d87fa0fec2c241d98be6120455786090be6076444b83f907fa0fec4468bc7173a1a1c2d68559089a25944668157092a14743628785092118262f9848104da2dec4468b7889030fe41fd84808be709b42f941d983b2298a2fcc1d90bf117ce26d84e3148907660ec8a2e8be34164903904e8b1b0f440474481875e16cc2404521a16e0d7c4ad4501875e16cc290426d8a0228bc136888d113216ec541858d075a2ad454883d30b620fcc479894d14e223bc3809057030d163655181d9151909b61368aae83b3138c0ec41af87fa172c3e181af08d1117e2b08aa884db28bc280826d1506083454183d3235e2a32136c45f04d90c5615c83148a430fe41fd84e309031b5424088c484db09b4280c5f30b1909b65418a2f0a0214845338aa9156a05e44298a911f661e3c50c8a1704da29ec53888c31d661d7c2f8460584020fd2280c5210a0217e653385f38366298a280c5f3150614042108a968a0305cc42583fd07f6172c28045f38a4216dc2d78abb03662b522c6ca670a431484446858c83b30fe41fd91a90b6a07622c6c58d156917c653b866914fd16362c68521112e2a0c018894b0bf613bc2ce8abf011a2c622cec3f50b2f0d8c535458d951a148444b842102ea21342e7858d143a0ecc2cac5ad152116361ef8aa908d22a5a290caaf15062a44425817507fa0fec2d7858d10d2282c7d98aa91122148455a458d87a2173c2e68ab5152e22445548fb311ce285c1ac88c314fe051c7598a768b0b16cc36a89108ad70394845456187f20ff43c785af225a3eca290c84b07fa0fec280c585098b230c946445f91222ad2209c2d72519100e39f8fb0879703cc0d843c98f6a1e720f9c5b303e50ece1fd83fd105d0e9e375809086ab0d641aa8caa874332e41a88cde872301c47d7427d87a60ebc80285a907e2204440b827d25250d4e902919111490d162d381f28447254c474894b21060f4c2e385a9044612fa00dc6d50035) (ReplayFast.packedGroup 6 0x5dc11e862910a2021407f8fcd00260cf406882a1095a08ec0ef804f035e1ea437e865682db0a84039816c8cbf06f432dd1310555192e37e86ed0121192661991af19ed191e34186d10ea1190638886c90e99147e046851e8207040c7f541f3a3c643540f9463f87a646ba309c61b0c2518f6844928c8c770b5c1f9459787a6165a31ac85308ea0a6c2ef89890b41044e90b88d70ee2198407481130be2183a30cc5a90bda434c3ad459d8d120d8440f41a59a2a2f8422b8cd90c6a33dc0d28d170b3a104c628459d8c6a06cc619820d19ed06965f0863519ee0ebc30c863b18a20f441f9894b129a421c846873f03fa30cc0d2859d190918ee31a920519ed18665f0863519ee0ebc64e83cf1d66253431d8c51021215dc0fe8c330c32224c6428ffb1a2118ee31a8cf70366185461946358c6a31441e89077190a18f464e801b0c7518c62e783d1003616cc1d7808f11e20fcc36d86cb1296420c30088d70cc21dc4318463d8c6a31441e885b31026023c68b86d51126344231ad077190a18d464e81b31866419c31dc2a31a2118d612381b31865167644985d5075e13d423a873f11221354072859d1cce0b9c72b459d875e1b5c2ce923505ce15dc8458d5e8c631c844e986108c5f103c4cc462b81fe3ec2314c8551fbd06960d984f523923ec436280e5246a15dc2d781a51abd07c61f48853047a498c06b83c302ee18a413a861b223a013c0f8462982ee0f0c06b9263074a49d413a462787a60f446b146238aee120230ec6e51396184224ac49508391866759894d211a13d41d791c90d8a48d42bb85af0212357a30ac2011d650036006867e8c230034436460f801a2202306c00d2449182e00686148c13003443745f1801a1b02098c3af01d604c22f3c5f7098643ca1bcc6d509c624ac3a6837906ee424a2cecdd11cb20ee486d445788ae343a128d08d109648d4883857b04a1115e0de8be1037e345466c859d1a22115c64e91910546179a22bc59d1a220ebc2d483cf1d6612fc4a689530d8a423447485f11a2e15740f984d709ce33dc67485c11a062664165845705fa32ca2f8c5a9111e002468985471965167601e8d170b3a327489892050bcf321483b8cf68b3b16a41e78eb3097e3fec4a986c50daa32144748cf701ae19642e0909d19d21554681456187c615844d3433b8676437a2cbc3cf1bd11656894802a8ac30864077853188fa47920b6c8f70cd205b228fc4eb09c2393a280c3b51ad912a68fc84a90f41131626289aa81b3036441e445d8572117225ac4eb1a210b662c185810656449416c44a58b7e05c423a87010b421de48c784090ca2446c24ac0190a2112061e9907f0a2d118617390d305a911661e78fd0889b1bdc2f0817902e216fc8d8847509ee40e47f1865101aa0934211841c862f252c4cf8a0b07e209ec40b8f9a85bb0f7c4268175210e420c18b832a84571794337422383aa08ac40382dd2402211201ec22325190036006817f007a06fa1fec3e50fea05521fdc3ad1c250fe63f387dd01210ece1e990850a2d09b61f287ef110d04de3fa8136848f0f3c8d7415b901221820aac5df02b501b62ee81070361003601e800d1539004603684ae801b00340088247145e2abc0aa85c7109a2a442d28a8307a6225455184eb101e17b41bd826c8623164c3954247956a00340088247155d09b61d989a0803b0f1c1888949003a08ea123c88902a907b606680d3005106be3228643092105565488557155103c636b84608023004400681af0b52212c1fe83fb156a2a0c51783af01e2154c2e28aa90bda267c4348383101e0552078ca971522155407841af835e155c54841af956a2aa451784eb02ab223c55140118022003454b854d152100460088a2f09ce03c62108a868023171c2d485ed1356230c9468a82801b0044136800d0b520ff41fd884d0b8e26d41bd8155150500360068a97155e004413685c714c606bc0948a83048e03c4525808d03d90c4602885630986124212dc8350921091e2e3884d007a0fe41fe83fb048e2a342d385e7133e268443488cd092a1b142488f5b1e463c7c41a84590ae9091e54684e1145d06be5418a6304da00440d7926307a608ec2e188510b8e21340bb83f907fa0fec12d85eb136a26844d581571186091c24887850a3a1822123c3f9096612941238f22835f00441e9826d0b8e21341fe83fb035e26d41bd8fd884b71694525831124c607b658683ab07a60fcc4a988e90bde139c2108b7481e30fe41fe85a503da016a00ec25b0921004601e8a9d00222aa40068011003a2abc5418ab50b2e28bc352888b1545007600e8ba716c6293c5d6803d174214040788ba300122cf200ecab504da007442c844d0b2a290a226ca83089a2aa222fc3eb0fea2072226c26d01e211341a7835914fe1fd41f2845f051629ea22fc16514cd11362b088590d4a2ce4004844c82b7221c39688a681e316a41af895b11e90046531800d007a056c55a801116de2d9c5b180f1111e2daa078c5a910960ff41fd80f108be2b3a078c7e321be1c341f585db10a6290c27585390d8a1b5436b8b5d096a2c2a008caaf002203c4136c03d153903c6078826d111e294a136c4df090103c600e8a4f146629243f190df111e0fac2ed85a910a6294c0788a3924c604a413692350d8a12d606b9263078617040bb84752392)) (q (ReplayFast.packedGroup 6 0x151402787af0bca228c3b4836b04d60654423820b0f0a09a46d2449d8bca06f424e853b112a1a5224ec5e5037a12742ee83c3085e10b428180c90a9219fc285864b09221ea404880d10482145e28b823a8a071f74410848a893b17940de8165095a225403e8421093a140c210889519a232f46868d2519e60d442aa86a487970f9c1e546ab8a161522354c5ef11ba043a281c5031c4501f62f2807d011a1a764a388a2897b11d421080010b42142c2869065097a1bfc377842d012112e606b88a30df200b425c440d8d7e103234cc163034e041c349d04d08f1067e0b887010bba1d9c41080c90a9241948c740c7a4c606f438080d70b82057c832892680fb4a1c2f281bd018e01f40b2819e8a63058c0af904d0d310dc6068810680fb031c2f281bd00fa25e40cfc53106e101f6063837100fa031c34e85e5037a06ac7e685dd0a620aac3f580d107861a4c2a585490b12142c2168c010332067c1a6804f20191a762f281bd0bba072c34e837199aa32ac1b88ce08d3b14340bb85310842133415f80010b420634093469982be0f0c0838145019606642c580aa818f01f42f281bd112a1a640b2815f02c606a40d3867f01a208ec15585c310a217940de85dd02ee08f40c080c70c42142c89385a109960a8234cc8950bca06f434acfcd05551a460688043808608ea33fc1450052032c11d448b8c96124203ed1030cfe095c2f281bd0c4e19b424589791c8a01f434a869080fb005403e448b837a19b42e1885102ee03ec03e819d839614340ce407d8c4e26541078375095a034411d8801009e2294433876900fa082c8ce848b1afd1a568ce80c88b2b108493945318a621652349c3d30b8e3f641d485948d23051411d80cb0d0b10bc014467f8b8e0f241fa895311d23f1c2f684211c5d19c6151827e8a07386c2f285031c31197e065865e8cdb0a8c45246499a52155c68645978b4a165a315c2bf03010bee8f0842d033e093434e82fa83d734046868cd1197a34a4270855706a20ea40f5462789221bdc4524623994e343466892651a55165665785951975157e1d7855c8a630cd4298855f19e914c62af8cff0a62330a2afc3a90abd165e2d38e4c8b2b0ebc2af453186a21e6418d45038a0614c2176c72f05d914c62aa919a8a3f1e443cc8d088a2f013c13a437199ae13842e38371094b1084578447b820e0ace8268530850f2fdc6078c0b1812171c32984e51f7a3f3a111c5c71a2d077600f8015028901160d28067113234440ee80450369045e3118938808b33645f081a500ce045c0ee888d1a2e0f4c15980450c561c34338894b210621f42bb8c3311e63212022cbe119b2077411181a500ce045c44682b31a2e0f4c02284750ba616ec42881790b423214836894b129a420c49288ef050e24e47ed85770a2e3792022cd4d1ba2011472c42878ba634cc118883b050e34fc07283e31f6206c44648fd4856711d42e985bb10a205e40b884a5015a3f947e685971866340c1d685b11061088e0d2889700cd080e1e3817101ae1c042ff895683bb336408b81a500ce02340d9888d0c4e077433882d718a107762ca8066822f34445f081a500ce336433681170a3e0f4c3244117912e33dc1e3888d0366189c13b85d30b76138c68b884d0cfe13e46898c51152605d42e781dd19660ea41af92412116045c84a894b129a254407480e70e261c3c841891f125e236445f8feb0c8e1efc3e2860f0c1a1844471890902b2080c63582b304461e6c19541dd9a2605dc42886851296421c8418eab11ae3fac072870d0f8a108c26a8cc708fa11ec21281dc8d0b344c33883f50cd20d64663467f9a2633a42718d030802156425685ff0bfa413a336cd1119ee2f8466c81a500ce19b44468597235e30ca336c06717c216543369079193919b60d98c508b2b069428fc88d1a2d07761e382b9043e02e41258d31047506ee00f843480cf019c687416d88ea3f8c0ee40678b2a06ec2ca806702da19b466c867f0b8e0f4c0d286f50b7e13dc7af85e1133201348ad893b0e1a1ca4392887d0496289428f90728cff1654033866d19b205b40d28be12322222c6f48d4f0472374a2cac1a502da19b40de80d98dea124444a83c702ee16fc27b8f5f08ea17844cc8fe30ca216543c3406782da06943368cd917c20a8c06c888b0b2e023444a86f50b7e3d7c22680ad00ce16ac2d28d4a80cf19fc03383ad1061019e2e38d3300ce34b206cc88b011a353c06c844d1ac51a0e20680908cff353406c8d6080cf03ac185806710220522339c8ef235119c68368c848cdb06940b6866d19b22f84338834519ed19c644a89ab1186344c1fa836318d519b60b681a51116345a332cd9d0051197e06880288a3f0eb41d48d3883af1b4c0eb8252896b1a242339219103505b60b68d0e867708bc072870d06750d4e1e985ab11e505b65f084b502da33641a98d17190a42642d28d0286a706f466c816d0a3e34440d2888917c2321432b835319ed195e1d584eb0b4e030436c865f1ffe15fc24d89771186248c32b465f875626844d5891f1186195e19e838120d9147e0d2888919b22f840b68d11193a32141e7906d12a623a47b88658867b030436c825482db06fc68781a5055609fc5f0865f037a33641f3851f047a05dc4288cf71a2e169c2ae911f07521c3407f8fcd02da32ca009c3c507ce) (q (ReplayFast.packedGroup 6 0x105c3288052862b0f34649414189d60502180c1e50f5a1a8481342e98f1e23c2126c94d0a7904de2ed8136841f1fd4008419182f64392016c02d2051033e0c880cf005107167718bde82bf0ea422c415190a608f40a8410787a23baa02ac1c524c500b62f281bd041e00b48dd8055049a041c44585e5001201bc0af8bfd17cd09763ae90de80ab0154126c02d03cf223c48e82aa838b170406b8475010101562f281bd00aa00b4445865a818f13ac2708cfa813f192c3f4407b8dda01ec248406f818e079a02ac5e5037a0ba404f8257041e00b402a91bb018d0156016820f00aa0fac174870b04ba1d0c43885e5049244c439691bb02aa01bc1b787ed0fe20934316876d0b2a40d48189033202a1acc33181c50e3a27444e4860d0dc61e343c583011c050ba61078009005909764a3820f8bca06f432d802c818f083c174409f8bca06f401685e507d6031c04f825d041e05543fa82e9999a0d7c654425d813e031c01683eb0bca05540af82e9128e09741fa895311d217bc2708cfc86031e443c78cb084bb0cd43fa87bd22620fd48e2894b129a254c072908d11d217bc27083011b32378c12e8e10860323d43c78df885d31794453426b87d6176c8de87f512f20594017c02f03d5031e01683eb0bca027c06381550fea057c0f3c20f197d057e1f581550fea0dbc385919d2079031e0638def1c521e6470f40c79c4237c43c78dec813f00b42f28009114d015637486f3013e1d5486f402d80aa00b45f54055805a01540f3826b018e0ba47b08301182e22545f28bdd09be057c88f43018b863f848f08259084e192a174c02d00aa079c13580c707a6305c23682e91ec2057e386889502ee2f9438b8bd3047a3f3407f83e702be058c150818100260bee1628621224d0ba60f380c70b863f848f0842d0c95031e01681070bca06f4135802d00aa305c7e389ab11860bc43de85e503ce189c06389950cda0ba417d897902ca03ec1ba926c85f7300c9208bf885d30f4c10787c507e20ea45ff40c784d600b402a8c1705e217940f381c905d22f5c4bc83e3039603ec06880c685d31f145f3426b805a2f620f3c02d17d600b45f481e7084200b410ac2590d01079e01681e70b8e015460d8c070842301426c85ed1342423410a41e7805a2fac7b08421005a079c12c868117d1079e210805503ce00b42f28c09180a301c200855509b209ac32a904e850f0da418a426b805a0154210910303ce301429d8fcd05f60a1a10acc09181a0b2c5fd4107820e2f7a107c355074107ae15c834c80ab02342f28055037906a637f86ef01210646349802880ab01542ee926301ae17040bb84bc820f155c5f3405580aa177493180d70b8205dc3ff813d0d320f2c0d8839508f2087c219842922064784083841d01221bbc8c7840c80ab17940de85e500aa3f344a382aa80ab069c0de402d8bca06f42ee802d0392015406b92630ffe1a640c881b1072a11e40cfc42f043d064601680550ffe17940de81c9039505c63d58170810312dc7b684ba80ab17940de802d0392015406580d10d09015604085e5037a00b40e48191033e06a40e581e30842079c02a41a98bba25e40d88393072a234c8ce83c30332162411d8549085e1abc11481e30609067e0c880810bca06f401681c90bba04fc1e581cf072a22840e483c30c4e43ec13a86f70555064604085e5037a00b40e483c30322067c2b381a903ce072c0f18055813201520f3c3c31292014a0d4c5dd03620e4c41a88430601067e1e18191033216242f281bd005a02040e485dd0a9206a47e681cb03c6067c1cc8275042a0aaa0d4c5dd078606642c485490b1606c41c983950156067c2178228833f0f0c0f191cf104a0c120c8c5e5037a00b40e4813f03960642003c00723a906462f281bd0bba020401681c9027e0f2c0d88107083e0bec1554107872a1fcc15540818a760202063c177033e08ea040c02d0bca06f40e480c702c606a404088a10bca00b40de81c902c606a40d380c701020f0c0c881990b16041c0f188a3099e0e64850880c820f058c083904d0155064609f8190810305dc11d8081033f04fc313904d05d20602063c0cb06e102062e18fe10dda1bf41fc91e10c961eac4288177047604fc82680810cd6211a016c5e5005a0234450802d24c6035c2f281bd018e067c34e40c7805a498c2f281bd02be031c83284b880fb33441a88cbc805b1794016919d005a1794450802d00fa17940de81eb1f9a0f0c0bb88510b86189c4ca81e712f20f8c07d819d01a20dd410781990686013c1cc84cf1149079e2f286270c923f342ee836f1c8a03242a4850b085e108413587b70cfe14c40d781e70d223dbc4528da30eda40da0f5c16503d6338a0c8c16302be11ea016c07d093a00b42a585670a6217bc4d0908d1a5632f41658d0c805b01f41e185e5037a1274671802d1f9a0644068836b0356228c28181990b121512281c3c301a2013c26783990a061fac600834c86d717940de802d1f9a01f424e860719c506462f281bd005a3f3403e849d19c605dc1b58191084200040ce860792f2140a1b5c5e5037a00b47e6807d093a338c1e1836b0a8b2794281453189ce138471945038c4632f21b5c5890a1a181a016c49d0bca06f40d3853101a201f467183c3114610841b58199005a1d742c3436b8bca06f445182a302ca) (ReplayFast.packedGroup 6 0x44e4a580e9828631ca02ec0b7015e05fc02e8cdb01d243a465f8cd517b2138c120811318fa03041dc875b0306277450988d10842043c2218cd28227335465f824117b241e464a84e30daa0f0c042811312de282c91d8119195505663c78cd68233335c2108cd308021264056819f2045044e8439083242e3aac7f588d70842052c07287bd0a061c342b28ff9062103a666a817f21d20ab45ec9079192a05dc6328113210603a47f5411389c61b544ed8a0b08ce48ec08940e98b9e1b541ef8bd909c641e464a834b0e1a08f41e183e10b6605dc843922b242e0a441028cd701d2277423283b50f1e044e65581c319bd03a666b814b0f7a31941f085bd02ee1a243458cdf19a6189c2b484f9084232ac27d90f5034a1e6409683a50a56417c8738c1880bb02dc057845d19f22f74946894b210603a46618279008a040c946894b21060ebc2e983d3109a05d42e7908b10260b7446b849701ce1adc67e856519ea400c2d785051ff6017443440e981d2040e0d98c4c81d30c245ee928d1296420c84383af151205d42e7908b242e3fac46b80e901ce19843878cf50b5e4a043ca928d1296213494087710c1e238c41188690a5a04640ac40b7815e33ec68c8be5016e06cc62a40b79a46337454f88130c6102be0578d01187a3494695906717d502be13e841b015e121c67f40af815e0f6466a40af909a0f4c1d7845d151230bc5ee81730b6e404c640928d2502023c4a5894d0d9e1b1c841892511de06140c380af016e31340bc81031932377467b85cb08d2243c43e8cfd0cc21dc40e18611195e1e6c167410387c61c5c8e6887919ee1ef40b2897901ca33d41428a1903ea07ac65740b7875e16dc946894d11de061c05780b7030a252c841908707a6023c36386cf2502173c08181132115106e20d8cfa889f08648c6427d88fa33ec67f8cd51a0230bc66185b7075e2f749469281129625344a8908311de237c13c818519ee33d428c851b18d2113c13e447d88fa338c6688d250cc634aa23ec41b08fa121e6708be90c7e30ea23ec3d908bb1b542d983d3011d106e66e8be50c7e30da1eccbd920ce30aa120c15319b234442d983af135a157a11fcd191a3a134466d421787ca221c80f834c83cb0da415c817903ca13b412091130f4a085a114c84d07ba39e489e87c90f9a0f6210cc36908b903be10f8198800f0ef40bc83e306d20ae4289921b05fe46048898007027203ba0ffc7e5083607fc8ac90de83cb05e42768369005e454a0f1c3bd143507060568228802f005c00a80d1093904fe09f91d0805f214c1de8a1b047e0f9415c8179230207940f181c10432437c01784ae85db0ae41f18179030208fc1de918105d90f663eb860881df03bc4e14317815a121c3194303847a467a159c3f102890a2e1b482b907c60a2c8e7816102ba08640e582b285db0da43d59113243604e410c828a82c71f0c73c413782c64a1401682ad02c6335418b830305da04dc4458cfd198633fc1e68547001232ba18bc163250a058c66a802d19022f74680909909ce09f62108ce482b70ebc1e985c7200a09f418b894d210642340ad929285eb13942f7426384c645ea0b1c16309b213840b3c42117b5058e0168f610606058c32d82ac82c70c0c7b08ddd02ce058c17a83d91a4a195c67143d99ec20c0c0b18ddd02ce0bd406080ff0b4e179484c834519ba32fc4d088cd0db2126c30142f58b4e2fac2e385ed1356230c3118bd882c7059c7b083031f9a058c6ee80ff005a0f9c2d385e517a2322463d8c8f07b2180c1a28fb70e1a26ac3e291791186322c23e806d205231f400d821307ea323463c834f0f5647ac24e416786063d846ee85a7084219b434280c102ce1a4484c8d2b19a20f3444a906d05ea1dda348cce319a60d144d288d106ca3192342c5a717d642645ec466d9bba00b45e88c7b191e0d144d588c318fa050c62e46238c462f5a331c3cd0035196e39780ff2395030e1d5926f0702030a32ac3d320d919461f091348c671b0c11d462d8756375a313c369122d188e1e6906c88ab064401440c393e2030c22a46199c72457c6fb449b8e1a126c238917882cf169c0b345579916155c64146078ea2176e36a86d91919159e67985551a19156e2f290ce88f7156c2b38cee87f301441fc40aba09a02aa227c4e9089d02262e2808885ef232423d420f82ca083a003c2f7000d038e2a680e28b370cdc8764595805a0112044c5a50111162e1dd918281270edc049457f99f613ac5ee45678aae339a2b1c8e71a0d098e83e826289bf137c2708be4846716a41d782328abf1b5491a41678c321d6c36f857f02cd03e61e780f88a8b0f3c836453b87562832298c5c70c65140e65f87c519bd133e83b8d2a897b16a42af44b999aa325447d8ce08087010c8be449d843e08ea021c04100850c1e2ec830688f7455c02f4303805a0a92032c0650605105e8049068872b169c1ca42f38e2e0bca1a4c207082d0a7e4bc8165053e0d2221fc5a70b4a3922181c80113aa0c0a219c5db2379107e6378c5f0ca631d220bc7f7069110362ec84d323790fe649f856306510dae0d4836a83e707cc69143cb8b360f2a1f8c17b21f90f2e2cc924907490e862108000815700a432f80aa8733112c21f8f7e86e30eec1b8439589be18e21b8ca1d1262288a1b5c3bd21590d560c881cc80a7))))) (q (q (q (ReplayFast.packedGroup 6 0x214411e8177029a16ec007806509c60f4c00d807b07c219a4086862907920fd44a584a7040e0814325865f0a2e19fa03dcc71199a054c0a180451296421c84191850842485c7f58cef1a1212b418e84010bfe408200dc5bb078a22340bb81b3001e214411e814d00ca138c1e9807f07ea252c8439083242e11a47f5814b008a1ef43e284ad00360f8433483490c5201ec04885ff0bfa06bc81b401b98c6331434484210d5a006c660407f86c60f241ac810280cb0f4c5f38bcf06c61dfc344894b210611a402284210d5a2f6c2568bdf00371004815400f84ee0f141248851156234a462d8beb18ea030c3bf868902ea0f44271894d12a2253c45f88bd08ce1d3c32384b50d92198439189d113b2183442787c10ee633443348cbd07521ff43ac80e70166236a002c00b0036001444b85bb0bea17fc2fe800f029208f40da83e723d2445c8ed400f847a06d40bc83e703020f14032800f0dfa3f3409080ff07ce056421082a1066e39a2007c3c5001e101c13a4065836a0f9c0bc823d078a2144237806b029a03844ea827510ce019410e906309c62f645f58bcb038a0f2403f421d99be34a461c8be7079208720acc3e702f2017c7e68421107e18a47344149878a1bf4322832880ff16d403f41038ca2318a002c0050555014e6718c3d048e2faa002c8970d5a05240ac8103013208f444b83c50b7621442ff85fd036a05e40a6819f1f0e40bc88783f9000a3fb4168822100a63182081c68b0205068666f8c39048e2f9a0cfd05120b211047c3415999a630b4679863f17b505361ba865106e5052626d84e317b5043611e83e10c55040e3438c70818734a41b18c7481373254651805d86c6317a00dc88d0017006c429805d19fe348c6708d1d001622446938be9013631640818c8d0bb6030c086410382063294089c247021b06cc61d410382f206cc3348c3b197646a41af8d488137348c5f48cff09c62244693809b191a176c2fd8951117e119c639409b97d233fc69183d1235e30ec0bb84e31122349c1e1809b194a03ac08181a50b9a05241b18c728207224469384330e1a040c3bf8c728207254445f874f0d0e02ee2108cf081370f94429823d0cd21cfc14d8147197648bc0d283a90542023e2e6856a801733840058d22810b457c685400b999e0f3467f8be9235e30ec0cf8be919fe138c66783cd001632342ed83ab018241b41cd894b129a254465288b7123e234439f829b11220fa419e810b0f7a349c117838701ca0d6415081f50641002e66783cd19fe2fa48d78c3b09c62aac0428ca501d62244693835907ea236c0868149129625344a880bb0166002c2be9087124a22fc0d091ad0c8e1c540a685f10c1e1f0415a88a90f12342a042c3c30b7a333c1e680af022622dc39f829b112202143de8d2706b20fd41ed895101ca03f4468810b015a066410f888280bb006c02e808f1a3233e411f8a1711863acc64f90b90b661b5404d8cc8811f017400d83af011e224467e8103193205647594103811e089467d8bdd045a32048098c2f02060f447fd85af19e908b64488cfd10a608b46268179036619a46178521195d08b61d783d107e605664a6908d02b1089604783af19860f341f9894d211a224467e815985ce33d2057c17707860542047c853011e2f9483b8c89015e332c4488d21044a31540ac8179036619a461b8cb7126a46a2112c5b307a20ba4683411982ee04620accca1048e06cc61b4119a35e30da057c0af11223482057c3cd06b2158a047c3af118a285450b83f711863acc057808f02b204646218bd32352060e0d98c2482b30ebc4628a1507ee05645e68bd113e206cc5e54159875e231450a83f7235241dc611812d8366310208cc891015e04648988bcc823308f41d788c5142e230c50a83f710a646a41fa83c909da0ef450d8177183d023e08c83af118a28541fb86d50b6606cc04783cd17ae46a461441198cc6311a057c6d50b66163202ec01b19b6335466e83d919ba335436a85b317b2046463e80af036622446248cdf00ba325407583790e1a10cc0d2869f11f242340ac885c80bb0f0c27181770daa214c11e8651195648ec50988bf00b9046666a8bd909c61b542d9887101820ee43ad88fb1122060c49489dd211e284c66f86b70cfa1a24343872311a22764085810f119e01648cc40af82fe43a466e8bd9055632fc1eb83c302ee214c1f48151015e22dc39f829b11221ef466f8085047a0f0c65f84e302ee1b542d98c6506e60d6c34483db13ba119407e83b50f0a32ac09f8f00815f138c36a89db1122337c02ec46718c9006e057805d1a3e338c6808d251a56006c1e880b78366316a02ec0af016e017467f8ce11a3a04640cf8be909c60f4c0968c8d0bb60304836894d12a2247c46888bf04a6043c303822518e504b65f49079194a0f841e98177078608f43148c730482252c4a89087210648ac46c88bf242e3fac46b81f5040e0a44149812d0d8a1d14122809104fa349c3e18363008a08b4210808319e109f60fa81c319760d74116808319e21a8427c8f39141e40ba096c23d0ea2119c3458d2719e2070c2b484f9084232ec27d81a506ba04b4295902c84831dfc29b8d27038632ea08ccce10232067e0d98c588233333c0a98045199e044c8439083242e3aac7f588d7029603943de87c50e1a349c2b285ff0621) (ReplayFast.packedGroup 6 0x3644785a910b217940068bd3194e171c0968fc70bda139c64b8c9b0842153422b412d879a0ebc2bc400d879a0034096835718ea052413486810f0a152c09a8c5c829316543e8890e826b0d3c2a2894b21064a4c3de8769108d04b61e683af0b52455418d894b129a254c3c2908311de247c474812d04f204be2ca82a4825b27b43628beb025a30f44c38c8f0b2a43bc686412d97d604b46478595128e3f4c2708d00825b2fac1d788590bca23ec1188d010ffe17047af80ad019a093c0e9825f003e048422b84251fa6139c67941218b823d7c08cc42f03d900366548119001a0ebc8aa894b210604b42ca8120825b09e465e41218b5221642f28cbd17aa31e413c909908ae139c2108cac8233223c65b411385620ec44a68113125e491a089c84b12962534195908d24050446164894c820b09444a640cb81c2032a081c38d12e903860708399033d038621c8445088e3e0a065c6b91f09032603a81688177141c2a7852e816f3f8445240b38d8a429a04dc3a5053a0d32041c3e5249901ee1af8a0c807f1f4466640358a0e1304173400b99461f0c64e4005800a00fc151800a801b00341ab9100801b318c1ae8ca88017002c0028035113233fc64c800d113633f2006ccd51d6600344a640358016001403d889b006a337c44c8ce117b243a48f188eb142e0a9c66b403599be2f6464a80eb1126338c2e7830b0f8601142108cd309ba00d4632407b801601ec0024035810600d2043c1b3187901ee44d889900f60f4c05d80870136310c5e981110305021e44c80bb010e09840d04087810e226405d85b301660f4c12382e9016e30c2059c3d30165021e44c8087017702ec5398631194902ee05d88131fea49dc5f340bb97d2349c63980eb06c60a22043cbe90226316203dc89900f6021c6518c4318be2f4c0d9877f184a19cc4a64087913201ec04340b78366313a03dc07b0b660f4444988f11a521e3c68640b397ce0ba45ef4087912602dc029407b912634aa032cc7306ae333a01fc00b000a0a9444d803e80b316dc479403f807e335467e8c69112634041b183d3113233fc4738cf4807f226c01f8c7d17b203044498ce3113233841dc86df0eb6282c50988d1124209548418cdf17b20e04234804518ca0d9402bc42119a500fe44d88931132015c6478bd1191a0f4c01f827714da18c409640579132224c02b80591a4e41dc5f3405987a64214234804507a641b44a68951211a23443ad8be918e60d9405d4057899e2faa01fd1af184500368468fb319e9002e006800b19b633e400282a3190e015c63683ab111e347c1e9835d03aa0fb44a6891f17c6385c44a8d1c801b003468e8cdb193e00fc02bccb501be2f8a01fcff522d1006e1e7835105620a6429d400d80162254002400b99b633e40028be30016003468e90770546321a006c00b19b6346c0028be301be32d41af81bd1116347c1e983a32482343c4a588b71bba332415887c50645002e66d8d1b19f22f8c06f8cb506be0ea464f83cf07da2534846800b24523472005c00517c6037c65a8cdb0752327c1e78d1b06be0fb44a5888b1a3e002c1378cc88017336c68d8cf9000a2f8c06f8cb50752327c1e7835f07da253447781f9186a252c843800b18a6222c68f908323ae343c2e183c712f203ec006400f8f7a118a006cd0517c6346c3b48c6d21ea4674244842119d5002e00282df1116347a002c00519f234640058cdb17c606fc0de8aa501be138c65a83a9001e20144448d1f07a60fcc4a68951123e233446888bf0036321c0068c9f07ce03fc11e8fcd002606040a5812119921dec18f849103ea1b1484f82a0801b0ea44448d1f07a60fcc4a888bf129a24bc4a5892521060f1c54c87170902473432088790e9a1d3c68787bd0d8a1b4432e849104b634143c28837019200fc664835105620a0c3e5810505b208dc3058135025e197c02b800c807f25e40b292368037138c36c80c10e9a1d443d8849904a6075c085810f0e2600fc2218059010d003e0028cdb17c6002c0df8d1919f206f44528d1b125a214406f83c7196a0ea41af801b190e0fd44a888d1129a055c497894b124a44c464f83cf00ca3324007823b015a03440658f9101ca12bc036814b1a1e1f1c1cf400f81be32d4158835f07ea253449783a90252003c16d4065a262327c06f8cb51a0a16b40328129047602b40688f9101ca1582032c7930bc6121416d8d0f070e0abc0b287f5042d006e1fa8951117e253448f85e309c61b64060833d0e9a0cec46d400f8f263412002c2ad0556002c0028be5112e31bc66e83c5111a34941e98cfb047a2144690877f06c604648d7894b029a30dc84184691a22108468384ad0d5a33b4200868d205500160058897047a002c1e2888d10a2001466a8d0118d22f7467e83d30efe0d8c344894b210622dc2348cf7001e31340ed8421008605dc3568ce5029a01ea007c23d02f20f9c6ee8fcd0302330c0a582af06d9001600583c5111a08f42dd8851000a05dc0d9814d001e337c5ec8ce318ca31242718689003619a4655836100ca06bc03fc6ad08461a9a032c5ff205d006e66f8503197e3fac1ad8a1f144222f445f84b4801f21441e2823d02ee05340d9888d0b76003c1e980650036315c61f807f0efe1a244a5908308d2011421086ad1896026403dc0831ef9006e1e2888d0366)) (q (ReplayFast.packedGroup 6 0x5660bc817f0bc200b4020847f050e10840ac8c8d18f60eec1ee85c7109a1d0c2d5817315e211b473c85eb006e1c6438d87cb1342058e84681c710c218dc30e415988420a1c2e3815915e225ec5eb41598bc2171c2108231076e0f7442685ab02e62bc42368e790bd61c344cf893b124a0cac0728280829325ec5f4405d8aa6058a029c55505e9002e0b98115065621344258d2a800f014c648805317a6014c003814902b216546518553005a002c0048ca100ba1a92005c5e502da329c0058c990b4e0bc20b6c5bf0e02113405b4159830631dc6518ca707a641b44a988e92462326a0a4c053029205640b685950b8a06841d784611935068643881ae82db060c0acc1590b2a329c2a983d30f8640147dc85a51bcd05660b681a103a60564653416d9b5216a40b6415987a60eac0ac85a91949074e69a81e51a6d06862d5816d06a6329a0b6cda902b636aa0a4c0071946014e0a4805317a90526003805303f232e442883cf02f217942f081490b8605b40168595011a17142a98caf0b4e138473e8fd91ef2267c4d089a506fa0dec03790831302055c46883e308a215bc6588cbd0a0e222c4348cb708e20c5c7c880e50ac206c4068814b1fca14cc7d3416d800e014c0fc8149079e05b402285c5034231e40e98cae8343001c02981f9034205220b6c1a1026d052665c83cf02da16542e285530292309a0fcc05317aa014c1e7800703f21654102821d042e26ac4618eb31975087670484bf1fa61b1426b84e1239237f2102c5c5079e08142a98149096234f2102c5c51c1234ec759858b1c0507e60038053205232e46d6853d12a623a40fc8217008a081415442178b8a154c13d8cba840b04dc21085c107a907e665d8cbd03cb16a40ad416d984e08e463c405382da014c1e78007205207940fc802d011a01145ee85c517ce2f7c26f88391356230c3bf8bce83f30f3c15481e59116036409b804513162f9c5f58bdd0f86169c7dc41c58f863ee20b6c1c50b2a00b4029800720520aac04683cf111600ac7b8807902da079418980e303eb138467a41e5879e267c4d59083118611a40ebc77f18e905b62e28d2919fa342421f884d068a13842838fd913421aa41bd8157062e26d2020c5bf078246c470a802b02da01048ad41c5800e014c1e781c5026e01142e281d7250e04dc02285530b8a39f47ec899f0756420c2348c8f11160aa20ebcc8b19fa074e1d585a704e5071681481a181b20aa2029c00700a60f3c0d08595005a17144c58be717d208cc1b18bce8343014c5fa9029000e0f3c5f38be90b5205662f283f30242254c22b88e91cf9014e003902900a605641e785950b8a00b40d081af9a560024155405382b20f3c09085e508ae171402981a18b520ebc4078fd9133a154c0048d2880a7179422b85c51ee2014c0c1c0090551014e029868f1cc505662f291c6824304dc0e487ff026e072c1548fc30eae0482049c231012502761e985a90d0212f42a684e1075e17141f988f1097e252c8418637121e21f43e484a880a70ebc3164007800e02740298c9102b216540b882ed0b8a32646498fff133e420c13c8889194d05665e984eb18ee22241d58ca70aba01ce2d28c9a80a70274003874300a601cc5ea817117ba137c2d3863911122faa039c09d11120274029800700e632f4327812d8b4a32c2039c5950b8a1d0c0b882ed00e634046688fff133e26ac84188c30286107a039c7430bca193c0a085a30d8a02da029c09d000e22240298beb17a2171c1d9405380a601cc65e40538f5604b402985c50089014e1e081590d8a12ac248910b0c9e014c6804159879e050464783ab101e1694686412d8f560f0409b888909561b140a08c8f0a8a254c47484210ace196204ec007013a2f4c5f483cf0b523acc7fd895317a223a40968594813b001c275809d194a324401e8ca702b231dc2ca81e5062a3f4a0acc03d194e16a47fd851501e20f342e2834f1926117c022409d89d60f3c04e8cbb0b523fec7e9859518f1027604e8595079e13ac7e985c524f6193c2f68d2b13560794461806507e902761e784eb0bca027422b85c51fa632341d5927b101d027604e8c8d1d66254c64188e90cb215542108c7e813b15144a68953211a23a404e8659084233c42aa8d0a829b0eac64640738b8e193c24085a5075636c2003c00700e632dc6508d23079e053467d813709be169c02285c511123f4469283ab1baa32243e882ed199505360b88889191234942a285c712a623a468380e300b60114074c4210ab501ce44a85e5197632941e7888f1a5621342e380e907c60da415c828708ae342c93f85a50a0e05247dc8fd918761ef41bd83ab1d6a0d1c4da8c8d02ba01cc23891cf039602aa074cccf029a09e451288c301d105365f480450b2a10846468cf109ce0a5c68541498b56114a006c1cb024224ec378805e800f003442c85e5000e32dc65082871d66115c4a988e90269001e42c85e5111e001c6488ca7050e115c26280e31935001e0038bd502923fc44d541498bca21641438457025b038c5ef4007879e223c1d785a910b21794759895311d2001c65e855d09ce32b4210845701c632c2003c2690f0a001c152400d801a3284759895311d204b409ac0e31a0d04b62ca82a8801b223c00683af0b5221642f28bd719a2157434084e71982108422b854d1989) (ReplayFast.packedGroup 6 0x23a493e8e7c820f31646938ce1020e17244a988e905aa342a0e2cc95038a32fa0b7c021197631e45ea8cb702de31120a3c1470b1d072e0e58c44839f05645ef41cb82b2313a0e4c02117a9071e2e28222838b08c40fd41c182b20c3468441af835e348a01eccb7007a32ea0d7c1591a0d03b60768fd8835b0ea424041ab99ae056467041a1804203141e491d2833b335464a839519b904563dd8115251900de2d28036827f04fc0024189826e33da070c54b01c101ee1d4807a830b11ec9084125a50e0012086c17b0219005e0928016830705e40ce41738b5e0ba2009c08d0025022616982d1011105c60b88e1c822b04544a5417182b2389a0b1c6b50e42208c4eb415985c6038a0a4c7992501050e0f6866481671e1416980b30921049e17b8590822b421c84181d9242d043e13c907d042502de36280ad016d03ce1998526812f0ee404b402180423d82076c1151a2d03162e28137021d01962ec847506a900860108805058e00241f381790bca049c09b80ff1f9a01943a1888f05461cc402281bf077e225419a814901da0ae41b4866723e603141048d9d202d03b61df813701da0b8407984d70b0e01d407740f3826e01140a1815880cb0b1c00480ff024e04dc01083e702f21794156823d077a070c8988303223a01140df813f0e7a077c2e287ad09160cd42f6899f1356420c461807907ea01941d784bd01e60fca0acc1ad18ba31d484c8c64828717142f689ab1186267c841807902864264668414997a2323463e809d191d049e16380092322049a0a0c5890905049e01082c7001217941568171241103ce1e68cd080f301e4671403f8a9a1544673402ba27600fc69440218bca049c163800922861d741f38179037e0efc07982b90ca247cc121828d0056228401085e304da199c10f8f7280571d942e1824b0056108c04c40f3858e002409380f30a4a0f9c7e6802b091a15c209fc4df0afd049e1638009031204862f288a481e70b1c00485e5008a04dc0df83e703921ffc079916f00d9043e2f58e7d133a3ffc67e40f590a6177c8fd40e98b4e003206dc0dd1ebd031e0528028817f312c2aa8c4e816f0ffc86640b58b4a0bca053c41112d900de2aa803681470ebc2d48f7a80133d84003c009000e325200bc7810589002600480071955002e4d080e28013002c00380a3030600b402285c5001217940df80a717b2337c0638313133e26944c088d1114e005c66b80b50296069c34b85610f8e32fa05ac4af01ca03d407d81c10215029e2f183eb10a605e423a827f0b82498c0aa85a1027a2622051c00b000e17940df888900120fac2f28183005a07fc2ca85c5014e0cd45ec8ce119ba031c66a85ed0daa267c4d089a51302423445f885d09e21e1438690df23ba1ef4051813f039e052c7da8cd6814f1ffc931813d1cd2073a049c0e500d900362a981c48017002c003800c80bb1694298400d801a17946158bd919c6170c02e8cdf0126036466e80b70d8a0502049c5c717b204dc66a80450b4e13842a981ef23ad01762e18fe1112a1b140a08cdc801b30ac5ec8ce119c616a406d8cdd001a337c049805d0349024e0168120801b0f7467085a917b200340d2809319aa12e42708c7d1f6e1ef43e8828b197d024e006928307ba024a006c13723c207243ff800c812711b438685c10ffe0efc0bc85e108ea13dc049859f057604f40cc81ab034e049c2cc83a5014e2664205802a8127072c2cf400d8bba003203cc279197d00de27385e88017001c0058ce317b2171c09b80370b2a33dc64284e112d101062a681f4806f00dc2f280790a9a33d427080bf068a2694468804080f300dc2e385ab0bca17ac4d288d119aa138405f8041821e01e417e403787ba171c09b85ab008233ec5f28d11006e13844b48fb719121f443e18ccb05da3482020c64f0c72137c5ee403799f607cc5f2400b800e002c01b8ce30b560f740498041250611b473c8717016a1f0c64481711a4102d62ca8dce80830f742d581a5008211b438b8cdc81270f742e385ab250603a2020c54d17be193c6834037805a00dc0208c8f0b7e024c6928beb09d60c944c3409397d6192404986c51fc101060168c7d07ba171c2d580e900822f6201bc02d006e323c01b8d2b1a4a404c5f54037805a16ac2e38037016a05241b88653191105266e6864f17e502d61ee85c70b5602d4074c97b08da1c5c5f240b58082108412c40418b56193c074403797d216ac3278d22801705fc0208007001602d401b8ce2808317840bc844d008100de1ee884d0e8611fc2d58173034a33841dd92831d4211b473c803713421c6438d87c902c502d62f0817f02f2092402081a50b8a02d40d081158a9a343205ac17902fe17841248041034a02d494183dd109a08c41db85ab02e63a842368e79006e267c4d089ab0e321f4436e832b11de071c1148115030902d60d285c524fe0522005c5e102fe001c0bc802d008205640058c8f0b8e36ec1dd84611b71002e003815902f217840bf802d008211fc0058d2b17d61e8c686400b84620edc40285250b5605cc42685c707ba05b42368e79139a17ac4bd87190f7e267c4d0832b11de061c0c280b500161f5c15b8473136a14242308be882b305640168c8f0842159c5f58cf3130e139c19241a192f62faa0acc02d02b2322c2e3816d12f62f9a0b6c42108f5))) (q (q (ReplayFast.packedGroup 6 0x2240228009000e08ac6ee8c5a8113002c0048d25000e03e43388c8f022a008465e80891a1903e60048ce3001234042d3800b026e071c27085ed1356230c01080ed997a036e1fa80b586ba31d2039cfbd068901a601081ab1955014e1d48c78801700245f58bd907a6002c5f485a900e616545e88ffb00d22f92005c00900162fac5ec83d300e616545f08bd1112a2f94836895311d22f7c029816680e72f645ef800917d607241e983a900e5002e00581c8810b335c1d18d088017003c0058069800e1cc40bb8be1026e00de2ec8fc301fa0212005c00b00d1003e00481208017055c5ec4007825e002c01b8c9b0b4a00dc7b08009194e003c0038c95016a011409b80d90292329205acf61000e00dc64a83a90012329c1e980738b4a171c27e400b806e3d840038c250016326a007c00f006e328401b8f6117a613ac0038c9500e600e2007c037001d022e2f08179085e02162e084750742064421685a103da142c06d4041810a30ea01bd02901f203b42e38f61000e00dc2d48041008a022c0af928109ce1e64073408b99ae129404540419ec2001c01b815901f203b42d4864f0082341c4a382a4806f01047b080f901da171c00380b5008a058c1d484810a7a254c474842102ca0364685803719e10596683803719d9058e6708cd701b216943278cdc816b14940208f6101da171c00380b50752120429e895311d2038c68380d91a1502d62f28ce10926036405a40419ec203e407683dd0b8e001c09b804502c6056409b80450082335a074ccd501d2337a020c125075201040af416381f23d840b180ed000e049409b804507ba171c006816f112a33840b28cfe82df33f466f816589c2057a0b1c0ed0b8e3d84003819d027e0ea4240815f0b4e33ea07cc0f901da2f640b18045084208520b1cf61000e073c07c415787462f9a07ccf6102ae03e4022813701b22fa20abc0ed07ba171c7b0800701f22fa406c8bd907522f7c09284fc81f303b42e38f61000e2f640d68be481db00240768c3d1ec2001c686813301f2338a005c00b22bd03b67b0800701da0ed40048d0d0596285c461853d19c503b60768f61000e002408a8beb1a5634341e783a901b2169429e8d2512a613ac19f88e90bde071c0aac4210acd03b60048137008a17142cb8f61000e04541d483cf001203b208ac00919c502d666e80b519ad02fe6228c4f084202fc04540e78842339a062c3df109a17240ba85a50a9a141c7dc89f908da26d43e680e702c5024e1da85a9022901a60048bea801f329c004c021001e3d840039205012601a40078f61000e00246578bd520ee0a8c63c40938012003c4458cba801300840078cb7012601a4004800f018a025c902816e818b00242f2913281270024049800f04564814622409798f22f5432b8cae8127222409b804500d2003c65785a7034101a60078caa8037169c65740098012003e814800f111e006a016d2051941006e7b0802d0036024c03485a9001e031402280270e1a055404b8d070f320c9c4788ccb079e05947e68ca0812f16a4275809682ab16a46418799064e23c463d83cf02ca3f3463b40c58b8a056464185151a0d024e034802d001e222400d85a90bca2f445f280f11ff60d441e78bd721722f4a034c069001e22246918f61001e222400d802d191a195c67f83a91a16024c02280c5240a3292062c53d12a623a4210805319e1024e00788891a16006c2a6809281670b0415f8510805b003c4478f610b2a1714016815902aa003c00d80c50b520ea41638d0709d617b422c89a50166326a0aaccf50a02341a062c1cf0b2900b6007888f001e2224016801b018a01a2059c8bf0165031693f8d2301271a941ae8c7280d3003c4448be8808301047ec401b803604dc2e0800f1ec2009c44783eb0bc605dc1638853084211d407a8af10322142c0348bd919ba170438684eb0bde14e44d286c511a2024c8c784c920ca10540cc806d071e11e205bc51518f902ce1f588530786498c06b823d07e2051402782750d8a1bfc377874d0346438200dcf61008a003c444801b0b8a0b1c4478171016602dc06281590a2a36e2062c00f1112338205bc5c102ee03d41f588530786498c06b811f0a2241943c08fe7231d02ce66a850119c1006e60681591811003e0079028801723bc005400f9ec20314007888b19be2f9c6848d21075216940aa81c11916022402280b30b02160c9028ca30036083c66640b389d6337c40785ed08b20f344d58ca3199a230c3fa843307ea0d3c14f40898b4a13ac1d485c50a9a038c283880f0d4a26841c08383070a022448f8157016620bc853824f0a3a11c405b41c19a422f9c2758cdf0b2a19c42e2815f1945055668485a519be04dc0d08044818b17940df8f61001e222c0629205020f02341544093815a034c066809302150316007888b026e04fc0228f81001e222c09b8045024a03144d188bd1ee2335c66e87930b3a3192037d25d01e9003e037800f03821652037c00f1ec201bc66f8be7191641dc67e8107240a328a083ccdf0b520f3c28f88f080df003c4828a17118601bc1af83f480df003c482830d008a04dc5058f61076a212c16385e518fa481421083fd038a095c2ba836f00de3c42007c10719c2349c1af83f5129e22f41f585e503a6011421081551a1611ec00741d399c2349c1af83f512a6) (ReplayFast.packedGroup 6 0x58c0b2c1b300a5058e0188c4a82bf0b5c836415b836630b20acc5b1252104ce02e80850266028a0abc9990a6a1a8a0aac2011b790526625813f87a20ebc02285cd000a2f6c845800d07e6039464b894b0ba613d401881b90e7e33ca09bc17f05f242946fb4135839a033a017c785025200ba097d191054900ae2dc8475005504b60248044824b35047158e3520ce38e2045d191000901260028027011606fa013c125037e01244518853004e1f8c2ee81790022132c2a085a1023317040024049809206fc11d85c310a21774002847500db064408c404980920f9c0df82ab054a251c00240498842014c0df8437000201b4028812d009206344b68004825b05e426389a7031a4452093c4f7000901b606582cd037e01b40c684210002060a092c005001710840df80cb025a0dbc2e080c102f215d40c28f130016142c09283d5240a041c453412588ea229445084f7024a049a096c475037e25e420688a509ee228437a8127803a40e2092c42d01b9048637d83a6822b11d4093903882270eb4196853c820b0f3c11881050a7503e68a880f920921d2c82140f9a2a203e43a4904081f31d1c8a840f1877a0af43d282fe81d31bfc207916081cf16bc20240e38986106484d84aa81c30f4c2348a1f21a2153c2e585070f8614ba017c853005e44340f140df8336078206dc3d122e242aa06cc3b92295032e007803e818b11d427a85d305ee1352060c08900ae00fc1af800f0109001e0038c52817f001c64340b7800e327a051c0071a0902760038e5c812f001c72f4093800e3982044c00719b502160038cb480f3001c6644073800e347a034c0071a3101760038c3480b7001c68e4057800e346a029c00719d500fe0038be2807b1fc439d403990aa215c0484005800e001201bc037082e4024822881120e900de3c28915201241ac40b9046806b032c0708035033e10f4829403588923992009c3cd002500ae2e985a0804317340ba884b0b5e00d2009c3b507de0d042bd8112801f001c06f400d8b9a0422003c0072051002e23a9222801305dc3988036800f001c005802101120024009800d197616a4655800f054631e484c84e7195a46442108cb1188a028c022400f81120024010800d197616a4655815b00261d0c0058137195e011483b809c801b004c00480890016001c01e800f005616a401c84e1001a06940c4822b2322008405f400d8016022401e800f005616a401c84e100261d0c003803f00a64644004800c80a7022401e800f012600aa01fc5a907a6171c0038277151232048369281097e243c4a587970f1a1b343e690830c1a0cbc43e402b81120f4c00987430012002c0038277191a41b44a988e9068a33fc01584e719e246442108c59008a0314685402b801202242e3927d0bd9003e0058009001e069401584e700ad00ae01585a90112171c2f689a1211a0b2c66b403d800e0a8c009402b80123382009c0090112008400983d3007a014c01f894d211a00ac69182cb1a0d00f6010803c80a7002c2ca800900a613ac0d7405380260024044802b097a348a015c08907a600242e3800b24fa0cfa009c0090112171c005801319c202dc66e40138b2a003e0048068801b00840e58c58801302242e380210016001c0048073001a19c40078013112a014c4a590830c0200ac022802100a6254c474805d09ce016a02ec5c70bda01742d283ab198a098c68440138112171c03983d30042001c005800d0ce200fc4a988e9002617b42758165026a006a009c02100e602241e98007001a19c401f894b001e0f1c2e18851109a05dc2f2857b0b4a32c466283a9021e0ac4022832b08ea176411785a10ae60f2a007c00b004202240398007001a19c4009889500a6003c273895311d2252c841805b008a114403c8cb880b7171c0b6805b01cd01e6071808480a70f4c8368c8b248231e2007c007001a19c403980890042003c0068013112a00840038671011201cc1e9803f0072254c2d288e9010a17bc0b68044807f41b402983f2802701cc005808907a6171c010801309d6139c65b8d0719da0ea42d28fd90a9a006e2108044802701cc003800d0ce202240108013001f003c63c401380e6001c005800d01120f4c2e383a900720fcc2d2894b12a6341c84188e910fa19643868f611bba178407f8045037213cc01f400f825a4262006c08900e6002c09b8045001a003c44a800719fa169c27090990546322a006c3d300420e8c00d800c801f002c09b804500e60224010813f001e004c2d38caf021e330a009c3d30b8e00847db87d119960cfc654400f827e02240398021001e01e40928038801f3d84009800e80f3025c65b407380e601e406c8f6080f301cc44a800b011233541a289a1123e04dc0228021195601cc00380e907020ddc1518c7d018231940ea824e80bb322c63d855700ba320a039c00700e619c41564073804232ac66e800b026e011404480db001201e40398cd481b7003c00580891ec2004c66a8c7d068a030436c89a1123e1ec463240138026001a044c007001208ac62d80f9011246446924089822a00240448d2b0b5208ac62d8021000e036c2ca81a5191e03c46ee807c81b7045400584eb0012022469585a9004232f42e285ed1356230c06d408981f200241158c5b01b200240058115004234940448045024201f40aa86a48243)) (q (ReplayFast.packedGroup 6 0x4141e7811080270224444805b0196178c041801280c301840398087112e34aa043c08f18b601cc043809b016a253204dcce301da338c03980b3011e316c0d98c3d075a01840718d2b02f2026c64781c3077a329c10c824c813701840718d2b00e6023c62d81b3187a16dc0538beb19c641ec05c40619a520184695809b19c502e607f8ca6816b045c03940a7816602e469280611a5601cc00280b509fe2fac0478c5b0bae16e41f181b1036605840ae8c3d2026323c06780d5014d0186039806119c6225c06140b580c2338c06280b5197903160478c5b00e6175c06280b312f206c4030834f05722382059cce301660182062cce3017201841a7808f18b601cc002839307160f8c1f3807d0b7213d40628156816733441ab8c7480c3338c039808f18b600140308c8f036630f41fa894d11de036c6958701016617da06dcce300e6023c62d80050366181461e40b980e6338c44c889b1a5634a404dc09b129a075a04dcce3211a3ecc686406199c62fac0478c5b00e606cc61e80610b623432047c19b036a026c695808f191e0234002409b99c6023c6478073000a0ebc800894d211a13d40fe8c3d23921b1491a85af1a19023e0478d2519c631d404d8d2b07a201cc68680e7113634a2047c08f194e338c04d8d2b0dae04c45f5408f84920ab4039800519c60eac06f8c3d0ba60024906808f1a2d02ce0ac8d0c813701cc04d88991a49026e5f58ce3000a11d403984f50ba60424653885107560f440cd81651a5241b44a58951210e260446888bf0172011406d85cd20c22194072814b19a213540f08c3d02ee0f1c0158d0d0a0a153c29787bd0166026a05cc07302ca34a400284f50ba616e4019873d0e6e06d423a8177032602e47f18307024207da019c47509ea174c26a842101ca051c0a780330215042667183ab07a2066c039800504ee2fac07585d309ea11d48368109001a252c2bb8045124a41ec8ae8c3d0e1a1f84210801d21e5059644b8895000a0ab413f81be82c701540da415ba1e600120aac06b08d5040608081d08143028401a414f828e03bc3a8414981de416204fc3c5013d00962ac8024828f13a4012413f888e0092092c44b004904562248024820f111401240ef8d0e0092071c8970195026e1f0809a80f300e4113405980723e2a009c059010a02fc05180790f32004a066c7dd0d5501fe2d78fc50a4501b628784d30d05019603f8035806a11bc012405980f20d440424027800a016405b91910112001402c80b70ce202fc06580850b8605e4428806500e60f4c32a894b004e178407f8fcd08ea420c02285a10b96043c091887d00f2144438681610c421354279843480cb001402c9205016d01660058277020e0012005c08901960214002888b112a01cc02b83a300160112029c3bf01dd00f62a785b707761e3c1738507142228544bf83f70a3a061c1ff814e804b0094669403188ea13d42e9873f0536135407e8fc8804b0094679805300620f3c01e805900da001202cc00500a606cc01e803100b22f6c6788c4b02621b1436b84f5239231fa02cc05301c6224c676403d911a014a018cc9700620f4401e80cd17b6019402c8c2c80cb0334032800500a6038c4488146819b038c029888d19e10196029813f006300946798031189500f663f803d185a014c08a8004807b0334625805301c622345ed80cd07a200f402284ef1296253484388ef215646a40728149080638c201ec4ef00a622340aa889119de05fc4498001129a23bc84691a9007a3ecc0fe8124807b175401e888d047a38c42dc873f05363ec43f6836b00c90556029889119de13bc4a688ef211a216c18c8618822b13d402a40cd819a44c4071c02519e503360128dc300633f340ca829a804b00c4625811517b6033407183d300a616dc47980251b4e3acc1238154804b00c407180cd17b60f4c2db88f31aaa00940458dc08063038c63f805307a641b44a58031000904560b28c2c81c7038c066c0cd19e1038e0298115185a001406b80e30ffe179a071c053022a30b40d983af01c62f6c0128df31ab20a8c2e781091bb1045608a8cc102b6453c0db415b800a25340fe8052826f1d7c4a6811783fa001208ac053022e04dc1de82b9022a33bc0ad894d11de42347d590a51bd60c6405681290d8a1e1418280050a6a05aa0adc77f18cd045608a8137875e038c06683d307e625344778136822f009408b8cef1b1200941e980e71c69045e0718025196e04561de83af07a6113a071c0e307522f6c0128ced18960a8c2e78109192d038e0668cf100a641740ad40cd804a014c44c8cec817b1c041e2840913320354071406d985a35141f98115129900960028025185a01b41fd894d11de033405e8bed1aaa3f6c6ad40bd80a617e408b85b1251e31fc05e8bda822f0eb46098dbf022e3782066cc2d07f6253402980cd022b07f467840cd80a61c0406680d50bed033602985ff0e020f142dc80e3133101b61d683d30c76014a012c00500a6058c101802502ce31fa012c16500a6080c6aa83d320da253448f894b124a420c1d5874300a605dc2dc800110e2174c27a802b00da355c01280e5003a0452036c475078e05dc000801d202212dc36280ad01a6033412a822f02da330413c806d008905b61f083a50c520afc1c4812082cf0f4c0af805282c733c4946894b00a6) (q (ReplayFast.packedGroup 6 0x1de001806d0862032c212842f2442102c03b8065009e10248b28a85016501e630d841c80db020c001922108ea013c0548423081e104403682ab055a01fc3128a0700f23f8c161813480ff02440d4824480db000c91080a90846032c032804f0822103c23a87650eba102404980a5027600a4015850f00da01fc15240a980020194001840b00ee01ec013802b0a6a082c05480b32152006426140a99f92000403284750106013c0c88541015201bc15582ad1f9a058a054c373015e0dd41f1810307c206d405482a50ffe02aa001c065009e25b40aa800300ca01ec01a400380ca013c4b680030169032e01c840f000101de600807700ca020c1cb893d0522279a062c5850069007e7e4801f1311030e456802a8183013c23a821a817f037403f40b9809e102205bc0b30b0902d60278065133102ce047802b009a107430d861703761442057c37503d60dca03fc091031603ca020c78f00fd001e02080068093012400340318062001a015c02b000d029e0748006814707f4003409f8bf2001a04ec271000d026e4498006812f408c00340939f62001a047c5f7000d022644c8006810f44fc00340858ba2001a041c5d3000d01ce446800680df226c003406789fe001a032c4f5000d015e448800680a317fc003404f8b72001a00bc00709ea16e437d862e8017001c00b800b0ba60e5c002401780a2077400b8145000e05dc0d983c30016005c32f82a3051e1744033893d1f7601942b2823d009e09d403790f70302166442a91850a92499c1988057108d01be003823d04ea15942e88067127a0a44151839d05f60b042cd812b040e027c9338593108e116c465406580ca0bec1608207028a013c04f889e80cb08f40324067847a19dc89383e106721fac3fa80658302019200bc00b003e143408e811b015e19e489383e1021a005c3f580658546227a00bc0070ba20d1c2a4856506e9002e03780830546227c00380050546020c03d807300160f0c0bb88530baa05440f880170dfe0dfc03380648107001c041800501ae498c2ff8005000e16f4879896108424482041c00700de002c0d98045000a003c0418153197e104c6674083988a311c0878c4880f717f40034073a4c20142037c6710009002e0058051a4c60012005c00b01a2014202bc64305290146028801380ba0012005c3e1078605dc00583c302ee004c02b83e1073a4524415834c80cf001c2de8177093e07a202bc00700ae0344028815a80bb43cc003405786ea0f841e181770017004c8a4839d0685001e337800b000d01062fb80f509ea11d487985e70c261f64018914d02021252013c02700823cdc0928e84808304fc0838e8c804f0104744400b801600cc01381be8017002c02b81be80b7172c1e9907f0c01002e06580850112032c0de800b00de019c02d8073112a009c060805d0266065a033c06f037a002c04b889500ce04b2037c0a3001601cc3cc85af2501019e04983a30139002e0de800b0065018e0d980cb000a019c03181b3000a498c06b85c102ee251c046896d00de228a033c12f0559018e00284f70366018c013803280c706cc02bc027114501262dc854280833ccc08a8f42807b0eb41d58c22806700cc438800f007a00b4449825d0182022402b80490f7a019c18780a2807b21c40078743114e00cc438800f000a06cc902803d00f6337a01ec005240a018c0d98045007a0104615403d800a481403181b3008a00f40208cd680f700146518615187101060028041079e309401e8c9a80c7214c0bc80490b7200ac0318541095d018e4298179034e428c0084041875e00140b983f3040230c2019c871001e001402d8d27006632ec0d99205194a338403d894d11de0102019cbe900c61084031826b199e0014438800f00b633846938359036630ec1d6915512a222fc4688893005a051c077874f0e1a00ca031cce110e2003c6938be900b6178c1f58179000a11d444981b3240a00b461d8ca501060eb429e894d11de021c6708c3b075a14f44a688ef000a016c2dc8d0b008216c47ed8cbb022632341de82bb02521bfc031901a810f001423a805b09fe16e425d91a31a15020e02d81b318760eb40bc8853000a03bc0a3802b240a329429e8951117e1d3c38690df1f6203ec7e44069800e01a44468c591892310c1e78871001e315c0b98c4e80d331240038871001e315c022888d18b20a6c3de8c3f06c60c3c627403f82f6494a016c02d010e348c66e800500d2020c01680871a4633740348005036600fa043ccdd005a0f4c034800509ea16e442888971a42021c61b808f19121c044cc85f7015a013404d8d070b6215b407083591a22332c0c189788137021c0da408f97ca021c61b8cdd005a0f4c47985b11a0d021e0348cdd005a0f4c002808d036632240af8c548107104c62a403f841a30da017c0ff036900b60348061111a348c66e802f005a3152017cd2319ba0f44438800f1a4205cc683402d90e2003c6908069036630dc2908cb717ca0ebc002803f199600bc4a6853d005900be2db88ef211a412c85291bf005e322201fc871001e348403481b3026e30da009c23d07c219a4159400f80c222440de806100262224898889100b602dc01f80891d66003c4a68085211a0b2c05140138026224405f40139122223c444805b0196021403486d70112004c39f80b71d66) (ReplayFast.packedGroup 6 0x2807b00120004032800308420114031800700c21f0c2e5800d00161c3443b8a1f21a202ea005c00100120194001806308420114003800b00c200342a787c3003e024c837802f0e2e038464a400b801e04ec0328003004e005c005802b08421df43fc861f0105001e00880018002004c002800700d1004e0008c4900020024002806100ca000c2108c5101c2313a006c0090f8630c466b83ad00b5000e011800900020034001801f00320094627400d801e0044002804f004e027c05e802c8007008c00f854b00250006000801b0012076c00e800500061734006807300c23ddc3e18a1f21a2005400480bb19ad00560048f77144a230c32a8c5c801b003c00485cd03b600740028027001a0f4400a80e50066024c39f8028802b49ac0a6908a801b003c00481db003e000400e8c7d19c20ee403b8177000a002c015850508fe335c00a854f0b5e00843c78a11142625fc490851d00ce0ffc02e80ad001a095200ec00f001205dc002800b00561414001808d004e498c04280d7000e04a408f86c500ba021c1ff801d19ae0104670401d80120f44014809918e500060ed8177000200140328055005600b4018800f003a009a011c00f2429004e00480a901de01ec0094019801202a40a4400f900a0022006c235105a01e41294009800a002401f80b307ce03fc0bc809f0126059421084230e1a1cdc0228019015e008c007800d07520ebc65d40238602016200cc009007e027c210804501fe024c38680b302ca018c0078019007a003200cc01f1856338463e8077009900361e98e130b962642004c1b5001200140068019003b01ec032801d0086485401a4019800a00340bb808d08ea013c00b80190922011c0384019800a0034046801900de00b423a803b084a050a00cc423024100360048027001a002400280031aa500360048005000e011469385cd000a002405283af24d6003407280930e7e328a003c42100f6001a005c85310a2009a004c005036a007c052800b0012014402a806c801301240048019084a12840bb81190072008c2108423019600ac2888989008e00da01cc4a10966103c208816502ee046401c8053008a026c01b87bd0cea032c061805e803301ec028803500d611ac02e4009801201ec0288019106e1ffc0508057013a04f42128143007d012603d805100ea012c0248837003200243ff80a1011e015e1df8119247e035c251809501160c12025c057009603e441b882b058601f40a090c1228214a42088145071a025a03ec42503d9012e3128621009602e4212806f01a6050a03ac07b00ea059402b817702320d3c024861b0c4a028c0228085011e063c91f917522ce01f401b8475008d01f63de813900b601f2024c16500a2020406b80a700fe012433a842b00a61ee401b4081811201c62118091048a00b202fc16524c602748b3805b001d002e0da80511082209c41980810d421a6c03680d724c601fc01f800b01e20b9402f80708103029400f81b500ea01ec0288165104e00040558593042219ec007850d0152046402a842f03da0504040809d0d8a459c3a891391c2502ae0bb83910126015421d80b7016901d603a800102ee02ac0648541005502ae0008123005501d603a811b24c601b203ac075084205a202fc17d05dd0026004805e8107020c06040a9828e02a2051c0830199003600680a88137020c92b4099826202a2045c0830575019e05880a8809b3944054404781063f8a019c0eb015100b600482a8804f002444f401f801200b200acce100ee31f406c8cd6802301cc0194007809a001c02388b300b9001e004806500e6013c02b86ad006a009c1b384c300ce00542a0801f0a1610b400881a9000d0136004806510a602d404782eb009a022c0138067016e00c4286842f0156033c154408b9166023a044c40f0169021e0278634802b104400a401f8a7e007a033c04f01e900ee033803a810b01948e4406f82f6021a036c009055900fe00482aa806f01ec4234029994a05cc64d401380a24162004c07b00de028c00480830112021404d8005241a000c0728d531b4236046d1863d1d550026042808b006e020c0428127007e004c01a8005241a11d407b80fd036a04ec00484350822103c0148087017d014e08c8052807f1d84402921f016a001201bc66b0cea028c30b8621100a020c0938089010a1cc433c8423085a10c404c8001006a0314266803f24e200dc0368372818b020c09381b90189028e0458085800a02140448063018e028c057c00318c9028e00280af000a0eb429e894d0006028c63940c7800a000c62f40a5814a3192059c0a518e102be0018c20810b0a9400289470369004e2058099084a11ac009405f855a002c15540198842014402f807b000a013c4208099004e00d404184750be600542cc84c30165005600c8015215101de67086d718f9017e028806f10820014042807b009e026401380350002079c217802b085a1434285854100ee017c20481ed009a06d420e8fcd22ad01de23a804f006a1354055896100ee0ab2055c04d018d02a60028003179d021e42a850f005500fe2478169010e00fa052c003000901fe06b807680f325649094039810a109c214803908a901de0278091035211da038c26704ca4302036c3e1015d000e001806d002a01c4212809300f201dc02fc64d00bd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35044 : (runProg 6 (evenMask 217) (s35044,get4 s35044 0) p35044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h64 h72 h76 h80 h84 h88 h99 h103 h106 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u128 (R u88 (R u80 Z1652 80) 88) 128)
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s35044 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3050,Z7516,(R u1 Z3 1)⟩,⟨Z960,Z3860,Z960,Z960⟩,⟨Z1723,(R Z4836 u72 72),Z1723,Z1723⟩,⟨(R u49 Z2490 49),(R Z5634 u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z153,(R u128 Z3242 128),Z153,Z153⟩,⟨(R Z1169 u24 24),(R (R (R Z4078 u12 12) u76 76) u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1925,(R (R Z4957 u12 12) u76 76),Z1925,Z1925⟩,⟨Z2638,Z5988,Z2638,Z2638⟩⟩,⟨⟨(R Z347 u72 72),Z3489,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1356,(R Z4310 u84 84),Z1356,Z1356⟩,⟨Z2070,(R (R Z5028 u12 12) u76 76),Z2070,Z2070⟩,⟨Z2780,Z6426,Z2780,Z2780⟩⟩,⟨⟨Z688,Z3716,Z688,Z688⟩,⟨(R u29 Z1474 29),(R Z4595 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2304 45),(R (R Z5370 u84 84) u96 96),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u113 Z2939 113),Z6841,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u128 Z3079 128),Z7589,(R u65 Z26 65)⟩,⟨Z1003,Z3884,Z1003,Z1003⟩,⟨(R u103 (R u99 Z1796 99) 103),(R (R (R Z4905 u12 12) u76 76) u84 84),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2512 113),(R (R Z5736 u96 96) u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z206 1),(R u128 (R Z3313 u96 96) 128),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1200,(R (R Z4106 u12 12) u76 76),Z1200,Z1200⟩,⟨Z1956,(R (R Z4975 u12 12) u76 76),Z1956,Z1956⟩,⟨Z2668,Z6076,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z446 65),Z3531,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,Z4375,Z1382,Z1382⟩,⟨Z2159,(R (R Z5051 u12 12) u76 76),Z2159,Z2159⟩,⟨(R Z2810 u39 39),Z6540,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z745 u16 16),Z3759,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1497 93),Z4675,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),(R Z5415 u84 84),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2970,Z7009,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 Z3096 128),Z7718,(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),(R (R Z4006 u72 72) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,(R (R Z4922 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u49 Z2532 49),Z5786,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z263,Z3337,Z263,Z263⟩,⟨(R u93 Z1293 93),Z4186,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 (R u99 Z2004 99) 103),(R (R Z4992 u12 12) u76 76),(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R u113 Z2720 113),Z6204,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3591,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1406,Z4451,Z1406,Z1406⟩,⟨(R u99 Z2230 99),(R Z5150 u106 106),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z2835,Z6624,Z2835,Z2835⟩⟩,⟨⟨Z830,Z3799,Z830,Z830⟩,⟨(R u93 Z1533 93),Z4715,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2364 109),Z5469,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3003,Z7064,Z3003,Z3003⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3181 u64 64),Z7801,(R u1 Z100 1)⟩,⟨Z1131,(R (R Z4050 u12 12) u76 76),Z1131,Z1131⟩,⟨(R u99 Z1853 99),(R (R (R Z4939 u12 12) u76 76) u84 84),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u49 Z2586 49),(R Z5846 u106 106),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z298,Z3417,Z298,Z298⟩,⟨Z1336,Z4242,Z1336,Z1336⟩,⟨Z2045,(R (R (R Z5010 u12 12) u76 76) u96 96),Z2045,Z2045⟩,⟨Z2755,Z6369,Z2755,Z2755⟩⟩,⟨⟨Z555,Z3639,Z555,Z555⟩,⟨Z1428,(R Z4530 u96 96),Z1428,Z1428⟩,⟨(R Z2267 u12 12),Z5300,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u128 Z2877 128),Z6684,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z908,Z3830,Z908,Z908⟩,⟨(R u93 Z1590 93),(R (R (R Z4745 u12 12) u72 72) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5544 u106 106),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3030,Z7145,Z3030,Z3030⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3055,Z7541,(R u1 Z7 1)⟩,⟨Z981,Z3868,Z981,Z981⟩,⟨Z1735,(R (R (R Z4852 u72 72) u96 96) u106 106),Z1735,Z1735⟩,⟨(R u49 Z2496 49),Z5650,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z164,(R u128 Z3291 128),Z164,Z164⟩,⟨(R Z1173 u24 24),(R (R Z4085 u12 12) u76 76),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1936,(R (R Z4962 u12 12) u76 76),Z1936,Z1936⟩,⟨Z2646,Z6002,Z2646,Z2646⟩⟩,⟨⟨Z366,Z3500,Z366,Z366⟩,⟨Z1360,(R Z4326 u96 96),Z1360,Z1360⟩,⟨Z2107,(R (R (R Z5039 u12 12) u76 76) u106 106),Z2107,Z2107⟩,⟨Z2785,Z6440,Z2785,Z2785⟩⟩,⟨⟨(R u80 Z708 80),Z3725,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1483 29),Z4605,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),(R Z5378 u84 84),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2949,Z6863,Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u128 Z3084 128),Z7690,(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1010 u24 24),Z3939,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u99 Z1800 99),(R (R Z4909 u12 12) u76 76),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2519 113),(R Z5750 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3317,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R Z4111 u12 12) u76 76),(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R u88 (R Z1251 u72 72) 88) u96 96)⟩,⟨Z1962,(R (R Z4979 u12 12) u76 76),Z1962,Z1962⟩,⟨(R Z2677 u84 84),Z6106,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z459,Z3559,Z459,Z459⟩,⟨Z1388,Z4399,Z1388,Z1388⟩,⟨Z2196,(R (R Z5055 u12 12) u76 76),Z2196,Z2196⟩,⟨(R u103 Z2819 103),Z6548,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u80 Z756 80),Z3763,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1501 29),Z4686,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),Z5429,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2983,Z7022,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3105,Z7723,(R u65 Z66 65)⟩,⟨Z1095,(R Z4015 u72 72),Z1095,Z1095⟩,⟨Z1837,(R (R (R Z4926 u12 12) u76 76) u96 96),Z1837,Z1837⟩,⟨(R u113 Z2552 113),(R Z5799 u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z270,Z3353,Z270,Z270⟩,⟨Z1309,Z4202,Z1309,Z1309⟩,⟨(R u103 Z2013 103),(R (R Z4997 u12 12) u76 76),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2737,Z6224,Z2737,Z2737⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3613,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1410,Z4466,Z1410,Z1410⟩,⟨Z2238,Z5160,Z2238,Z2238⟩,⟨Z2846,Z6640,Z2846,Z2846⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3811,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1552 u96 96),Z4730,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u45 Z2386 45),Z5478,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3011,Z7087,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u128 Z3197 128),Z7820,(R u65 Z117 65)⟩,⟨(R u88 Z1135 88),(R (R (R Z4058 u12 12) u76 76) u84 84),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1858,(R (R (R Z4943 u12 12) u76 76) u84 84),Z1858,Z1858⟩,⟨(R u113 Z2603 113),Z5867,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z305,Z3428,Z305,Z305⟩,⟨Z1343,(R Z4254 u84 84),Z1343,Z1343⟩,⟨Z2049,(R (R Z5015 u12 12) u76 76),Z2049,Z2049⟩,⟨Z2764,Z6376,Z2764,Z2764⟩⟩,⟨⟨(R Z560 u76 76),Z3661,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1443,(R Z4538 u96 96),Z1443,Z1443⟩,⟨Z2285,(R (R Z5320 u84 84) u106 106),Z2285,Z2285⟩,⟨(R u128 (R u88 Z2884 88) 128),Z6793,(R u128 (R u88 Z2884 88) 128),(R u128 (R u88 Z2884 88) 128)⟩⟩,⟨⟨Z929,Z3845,Z929,Z929⟩,⟨(R u93 Z1594 93),(R (R (R Z4749 u12 12) u72 72) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2457 u16 16),Z5576,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3034,Z7165,Z3034,Z3034⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3062,Z7546,(R u1 Z16 1)⟩,⟨(R Z986 u84 84),Z3876,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1751,(R Z4859 u72 72),Z1751,Z1751⟩,⟨(R u49 Z2502 49),Z5678,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R u128 Z3296 128),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u88 Z1180 88),(R (R (R Z4095 u12 12) u76 76) u106 106),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1941,(R (R Z4966 u12 12) u76 76),Z1941,Z1941⟩,⟨Z2650,Z6012,Z2650,Z2650⟩⟩,⟨⟨Z406,Z3506,Z406,Z406⟩,⟨Z1370,Z4347,Z1370,Z1370⟩,⟨(R (R Z2133 u97 97) u106 106),(R (R Z5043 u12 12) u76 76),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z2791,Z6505,Z2791,Z2791⟩⟩,⟨⟨(R u80 Z712 80),Z3732,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1488 93),Z4619,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),(R (R Z5383 u84 84) u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2959,Z6951,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3088,Z7707,(R u1 Z38 1)⟩,⟨(R u29 Z1044 29),(R Z3982 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 (R u99 Z1810 99) 103),(R (R (R Z4914 u12 12) u76 76) u106 106),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u49 Z2524 49),Z5759,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z250,Z3323,Z250,Z250⟩,⟨(R u29 Z1255 29),(R (R Z4117 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1968,(R (R (R Z4984 u12 12) u76 76) u106 106),Z1968,Z1968⟩,⟨Z2681,Z6132,Z2681,Z2681⟩⟩,⟨⟨Z476,Z3572,Z476,Z476⟩,⟨Z1394,Z4418,Z1394,Z1394⟩,⟨(R Z2211 u35 35),Z5097,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u103 Z2823 103),Z6564,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z776,Z3769,Z776,Z776⟩,⟨(R u29 Z1505 29),Z4695,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2336 45),(R Z5436 u106 106),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z2993 u106 106),Z7054,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u109 (R u93 Z3141 93) 109),Z7742,(R u65 Z70 65)⟩,⟨(R Z1117 u24 24),(R Z4030 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u99 Z1845 99),(R (R Z4931 u12 12) u76 76),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2556 113),Z5808,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z290,Z3373,Z290,Z290⟩,⟨Z1321,Z4218,Z1321,Z1321⟩,⟨(R u103 (R u99 Z2021 99) 103),(R (R Z5001 u12 12) u76 76),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2746,Z6272,Z2746,Z2746⟩⟩,⟨⟨Z530,Z3617,Z530,Z530⟩,⟨Z1414,Z4494,Z1414,Z1414⟩,⟨Z2247,(R Z5198 u84 84),Z2247,Z2247⟩,⟨(R (R Z2866 u24 24) u64 64),Z6660,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3820,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1556 29),(R (R (R Z4736 u12 12) u72 72) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),Z5496,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3018,Z7100,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3211,Z7830,(R u99 (R u65 Z127 65) 99)⟩,⟨Z1139,(R (R Z4063 u12 12) u76 76),Z1139,Z1139⟩,⟨Z1871,(R (R (R Z4949 u12 12) u76 76) u84 84),Z1871,Z1871⟩,⟨(R u113 (R u99 Z2613 99) 113),Z5956,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3455,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1347,(R Z4274 u84 84),Z1347,Z1347⟩,⟨(R Z2053 u39 39),(R (R Z5019 u12 12) u76 76),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2772,Z6388,Z2772,Z2772⟩⟩,⟨⟨Z564,Z3672,Z564,Z564⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z4550 u96 96),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5342 u84 84),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u49 Z2895 49),Z6800,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z933 u84 84),Z3850,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4790 u72 72) u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5606 u96 96),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3042,Z7312,Z3042,Z3042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3072,Z7582,(R u65 Z21 65)⟩,⟨Z993,Z3880,Z993,Z993⟩,⟨(R (R Z1760 u97 97) u106 106),(R Z4872 u72 72),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u113 Z2507 113),(R Z5716 u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R u128 Z3304 128),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u88 Z1184 88),(R (R Z4101 u12 12) u76 76),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1947,(R (R Z4970 u12 12) u76 76),Z1947,Z1947⟩,⟨Z2654,Z6052,Z2654,Z2654⟩⟩,⟨⟨(R u1 Z421 1),Z3524,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1377,Z4359,Z1377,Z1377⟩,⟨Z2152,(R (R Z5047 u12 12) u76 76),Z2152,Z2152⟩,⟨Z2802,Z6520,Z2802,Z2802⟩⟩,⟨⟨Z722,Z3739,Z722,Z722⟩,⟨(R u93 Z1493 93),(R Z4662 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),(R Z5388 u84 84),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2965,Z6966,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3092,Z7712,(R u1 Z42 1)⟩,⟨(R u29 Z1057 29),(R Z3991 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1829,(R (R Z4918 u12 12) u76 76),Z1829,Z1829⟩,⟨(R u49 Z2528 49),(R Z5772 u106 106),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z259,Z3328,Z259,Z259⟩,⟨(R u93 Z1281 93),(R Z4146 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1973,(R (R Z4988 u12 12) u76 76),Z1973,Z1973⟩,⟨Z2705,Z6152,Z2705,Z2705⟩⟩,⟨⟨(R Z481 u12 12),Z3582,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1401,(R Z4443 u106 106),Z1401,Z1401⟩,⟨(R u99 Z2223 99),Z5121,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u103 Z2830 103),Z6608,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),Z3793,(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u29 Z1509 29),Z4707,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2357 109),(R (R Z5457 u96 96) u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z2997 u106 106),Z7060,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3158,Z7797,(R u1 Z89 1)⟩,⟨(R u88 Z1122 88),(R Z4042 u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u99 Z1849 99),(R (R Z4935 u12 12) u76 76),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2575,(R Z5840 u106 106),Z2575,Z2575⟩⟩,⟨⟨(R Z294 u72 72),Z3395,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1329,Z4231,Z1329,Z1329⟩,⟨Z2041,(R (R (R Z5006 u12 12) u76 76) u96 96),Z2041,Z2041⟩,⟨Z2750,Z6350,Z2750,Z2750⟩⟩,⟨⟨(R Z536 u12 12),Z3632,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1420,Z4510,Z1420,Z1420⟩,⟨Z2256,Z5237,Z2256,Z2256⟩,⟨(R u128 Z2871 128),Z6680,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z904,Z3825,Z904,Z904⟩,⟨(R u29 Z1566 29),(R (R (R (R Z4740 u12 12) u72 72) u76 76) u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5511,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3023,Z7104,Z3023,Z3023⟩⟩⟩,⟨⟨⟨Z141,(R Z3233 u64 64),Z7846,Z141⟩,⟨Z1160,(R (R Z4070 u12 12) u76 76),Z1160,Z1160⟩,⟨(R u109 Z1906 109),(R (R Z4953 u12 12) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z5974,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z343,Z3462,Z343,Z343⟩,⟨Z1351,(R (R Z4286 u84 84) u106 106),Z1351,Z1351⟩,⟨(R u103 Z2061 103),(R (R Z5024 u12 12) u76 76),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2776,Z6412,Z2776,Z2776⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3691,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1470 29),Z4583,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),(R Z5361 u84 84),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u113 Z2927 113),Z6812,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z953,Z3855,Z953,Z953⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4826 u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z5618 u106 106),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3046,Z7493,Z3046,Z3046⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3051,Z7523,(R u1 Z4 1)⟩,⟨Z962,Z3861,Z962,Z962⟩,⟨Z1732,(R Z4846 u72 72),Z1732,Z1732⟩,⟨(R u49 Z2492 49),(R Z5635 u106 106),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z160,(R u128 Z3245 128),Z160,Z160⟩,⟨(R Z1170 u24 24),(R (R (R Z4079 u12 12) u76 76) u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1928,(R (R (R Z4959 u12 12) u76 76) u106 106),Z1928,Z1928⟩,⟨Z2639,Z5992,Z2639,Z2639⟩⟩,⟨⟨Z354,Z3495,Z354,Z354⟩,⟨Z1357,Z4315,Z1357,Z1357⟩,⟨(R Z2082 u72 72),(R (R (R Z5036 u12 12) u76 76) u106 106),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2781,Z6428,Z2781,Z2781⟩⟩,⟨⟨(R Z692 u16 16),Z3718,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1475 29),Z4598,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2305 45),(R Z5373 u84 84),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2942,Z6842,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3080,Z7605,(R u65 Z28 65)⟩,⟨Z1004,Z3885,Z1004,Z1004⟩,⟨(R u103 (R u99 Z1797 99) 103),(R (R Z4906 u12 12) u76 76),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2514 113),(R (R Z5737 u96 96) u106 106),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z207 1),(R u128 (R Z3314 u96 96) 128),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1231 88),(R (R Z4107 u12 12) u76 76),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1957,(R (R Z4976 u12 12) u76 76),Z1957,Z1957⟩,⟨Z2671,Z6080,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z447 65),Z3534,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1383,(R Z4378 u96 96),Z1383,Z1383⟩,⟨Z2161,(R (R Z5052 u12 12) u76 76),Z2161,Z2161⟩,⟨(R Z2813 u39 39),Z6541,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z747 u16 16),Z3760,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1498 93),Z4679,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,(R Z5416 u84 84),Z2329,Z2329⟩,⟨Z2972,Z7011,Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 Z3097 128),Z7719,(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),(R (R Z4007 u72 72) u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,(R (R Z4923 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u113 Z2549 113),Z5787,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z267,Z3339,Z267,Z267⟩,⟨(R u93 Z1299 93),(R Z4190 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 (R u99 Z2008 99) 103),(R (R Z4993 u12 12) u76 76),(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨Z2731,Z6208,Z2731,Z2731⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3594,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1407,Z4454,Z1407,Z1407⟩,⟨(R u99 Z2232 99),Z5154,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z2840,Z6630,Z2840,Z2840⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3800,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),Z4719,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2365 109),Z5472,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3005,Z7065,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3182 u64 64),Z7805,(R u1 Z102 1)⟩,⟨(R u88 Z1132 88),(R (R Z4051 u12 12) u76 76),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u99 Z1854 99),(R (R (R Z4940 u12 12) u76 76) u84 84),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u49 Z2588 49),(R Z5852 u106 106),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3422,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1337,Z4246,Z1337,Z1337⟩,⟨Z2046,(R (R (R Z5011 u12 12) u76 76) u96 96),Z2046,Z2046⟩,⟨Z2756,Z6370,Z2756,Z2756⟩⟩,⟨⟨Z556,Z3641,Z556,Z556⟩,⟨Z1431,(R Z4531 u96 96),Z1431,Z1431⟩,⟨(R Z2268 u12 12),Z5302,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u88 Z2879 88),Z6692,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z926,Z3833,Z926,Z926⟩,⟨(R u93 Z1591 93),(R (R (R Z4746 u12 12) u72 72) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2424 109),Z5557,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3031,Z7146,Z3031,Z3031⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3056,Z7542,(R u1 Z10 1)⟩,⟨Z982,Z3873,Z982,Z982⟩,⟨Z1736,(R (R Z4855 u72 72) u96 96),Z1736,Z1736⟩,⟨(R u49 Z2497 49),(R Z5653 u96 96),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z165 u12 12),(R u128 Z3292 128),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u88 Z1175 88),(R (R Z4086 u12 12) u76 76),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1937,(R (R Z4963 u12 12) u76 76),Z1937,Z1937⟩,⟨Z2647,Z6004,Z2647,Z2647⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3501,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1362,(R Z4327 u96 96),Z1362,Z1362⟩,⟨(R u109 Z2121 109),(R (R (R Z5040 u12 12) u76 76) u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2786,Z6444,Z2786,Z2786⟩⟩,⟨⟨(R u80 Z709 80),Z3726,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1484 93),Z4607,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),(R Z5379 u84 84),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2952,Z6876,Z2952,Z2952⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3085 128),Z7691,Z35⟩,⟨(R Z1011 u24 24),Z3955,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u99 Z1801 99),(R (R (R Z4910 u12 12) u76 76) u96 96),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z5754 u106 106),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z244,Z3318,Z244,Z244⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96),(R (R Z4113 u12 12) u76 76),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96)⟩,⟨Z1963,(R (R (R Z4980 u12 12) u76 76) u96 96),Z1963,Z1963⟩,⟨(R Z2678 u84 84),Z6108,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z465,Z3561,Z465,Z465⟩,⟨Z1390,Z4402,Z1390,Z1390⟩,⟨Z2199,(R (R Z5056 u12 12) u76 76),Z2199,Z2199⟩,⟨Z2820,Z6552,Z2820,Z2820⟩⟩,⟨⟨(R u80 Z758 80),Z3764,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1502 29),Z4690,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),Z5430,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z2985,Z7029,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u45 (R u29 Z3115 29) 45),Z7725,(R u65 Z67 65)⟩,⟨Z1102,(R (R Z4023 u72 72) u106 106),Z1102,Z1102⟩,⟨Z1838,(R (R Z4927 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u113 Z2553 113),(R Z5800 u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z281,Z3355,Z281,Z281⟩,⟨Z1315,Z4206,Z1315,Z1315⟩,⟨(R u103 (R u99 Z2015 99) 103),(R (R Z4998 u12 12) u76 76),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2742,Z6244,Z2742,Z2742⟩⟩,⟨⟨Z512,Z3614,Z512,Z512⟩,⟨Z1411,(R Z4470 u96 96),Z1411,Z1411⟩,⟨Z2242,(R Z5172 u106 106),Z2242,Z2242⟩,⟨Z2852,Z6644,Z2852,Z2852⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3813,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,(R (R (R Z4733 u12 12) u72 72) u76 76),Z1553,Z1553⟩,⟨(R u45 Z2394 45),(R Z5489 u106 106),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3012,Z7096,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R u128 Z3199 128),Z7821,(R u99 (R u65 Z118 65) 99)⟩,⟨(R u88 Z1136 88),(R (R (R Z4059 u12 12) u76 76) u84 84),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1860,(R (R (R Z4946 u12 12) u76 76) u84 84),Z1860,Z1860⟩,⟨(R u113 (R u99 Z2604 99) 113),Z5874,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z308,Z3430,Z308,Z308⟩,⟨Z1344,(R Z4262 u84 84),Z1344,Z1344⟩,⟨Z2050,(R (R Z5016 u12 12) u76 76),Z2050,Z2050⟩,⟨Z2768,Z6378,Z2768,Z2768⟩⟩,⟨⟨(R Z561 u76 76),Z3666,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),(R Z4539 u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R Z2289 u106 106),(R Z5328 u84 84),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u88 Z2885 88),Z6795,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z930 u84 84),Z3847,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1595 93),(R (R (R Z4750 u12 12) u72 72) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5591 u106 106),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3035,Z7207,Z3035,Z3035⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3066,Z7559,(R u1 Z18 1)⟩,⟨Z988,Z3877,Z988,Z988⟩,⟨Z1754,(R (R Z4861 u72 72) u106 106),Z1754,Z1754⟩,⟨(R u49 Z2503 49),Z5693,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R u128 Z3298 128),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u88 Z1181 88),(R (R Z4097 u12 12) u76 76),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1943,(R (R Z4967 u12 12) u76 76),Z1943,Z1943⟩,⟨Z2651,Z6016,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z408 1),Z3512,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1374,Z4350,Z1374,Z1374⟩,⟨Z2145,(R (R Z5044 u12 12) u76 76),Z2145,Z2145⟩,⟨Z2792,Z6508,Z2792,Z2792⟩⟩,⟨⟨(R u80 Z713 80),Z3733,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 Z1489 93),(R Z4655 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),(R Z5384 u84 84),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2962,Z6954,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 Z3089 128),Z7708,(R u1 Z39 1)⟩,⟨(R u29 Z1050 29),(R Z3983 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u99 Z1811 99),(R (R Z4915 u12 12) u76 76),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u49 Z2525 49),Z5760,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z251,Z3325,Z251,Z251⟩,⟨(R u29 Z1260 29),(R (R Z4118 u12 12) u76 76),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1969,(R (R Z4985 u12 12) u76 76),Z1969,Z1969⟩,⟨(R u49 Z2682 49),Z6138,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z478,Z3574,Z478,Z478⟩,⟨Z1395,(R Z4426 u96 96),Z1395,Z1395⟩,⟨Z2212,Z5109,Z2212,Z2212⟩,⟨(R u103 Z2827 103),Z6602,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u80 Z807 80),Z3771,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1506 29),Z4698,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2337 45),Z5439,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2994,Z7055,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u109 (R u93 Z3147 93) 109),Z7748,(R u65 Z71 65)⟩,⟨(R Z1118 u24 24),(R Z4035 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u99 Z1846 99),(R (R Z4932 u12 12) u76 76),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 Z2557 113),Z5811,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z291,Z3382,Z291,Z291⟩,⟨Z1322,(R Z4226 u106 106),Z1322,Z1322⟩,⟨(R u103 (R u99 Z2022 99) 103),(R (R (R Z5002 u12 12) u76 76) u96 96),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2747,Z6276,Z2747,Z2747⟩⟩,⟨⟨Z531,Z3618,Z531,Z531⟩,⟨Z1415,Z4498,Z1415,Z1415⟩,⟨Z2248,(R Z5205 u84 84),Z2248,Z2248⟩,⟨Z2867,Z6664,Z2867,Z2867⟩⟩,⟨⟨Z883,Z3821,Z883,Z883⟩,⟨(R u29 Z1557 29),(R (R (R Z4737 u12 12) u72 72) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5498,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3020,Z7101,Z3020,Z3020⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3228,Z7835,(R u65 Z128 65)⟩,⟨Z1140,(R (R Z4065 u12 12) u76 76),Z1140,Z1140⟩,⟨(R Z1894 u39 39),(R (R (R Z4950 u12 12) u76 76) u84 84),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2614 113),Z5960,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z340,Z3456,Z340,Z340⟩,⟨Z1348,(R Z4275 u84 84),Z1348,Z1348⟩,⟨(R u103 Z2057 103),(R (R Z5020 u12 12) u76 76),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2773,Z6392,Z2773,Z2773⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3675,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u96 96),(R Z4551 u96 96),(R (R (R Z1464 u76 76) u84 84) u96 96),(R (R (R Z1464 u76 76) u84 84) u96 96)⟩,⟨(R Z2293 u76 76),(R Z5353 u84 84),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u49 Z2908 49),Z6807,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z934,Z3852,Z934,Z934⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z4806 u72 72) u106 106),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2470 80),Z5613,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3043,Z7324,Z3043,Z3043⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3074 u64 64),Z7583,(R u65 Z22 65)⟩,⟨Z997,Z3881,Z997,Z997⟩,⟨(R Z1761 u97 97),(R Z4874 u72 72),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2508 113),(R Z5724 u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R u128 Z3307 128),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1186,(R (R Z4102 u12 12) u76 76),Z1186,Z1186⟩,⟨Z1948,(R (R (R Z4972 u12 12) u76 76) u106 106),Z1948,Z1948⟩,⟨Z2662,Z6064,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z434 65),Z3525,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1378,Z4362,Z1378,Z1378⟩,⟨Z2156,(R (R Z5048 u12 12) u76 76),Z2156,Z2156⟩,⟨Z2805,Z6524,Z2805,Z2805⟩⟩,⟨⟨Z724,Z3741,Z724,Z724⟩,⟨(R u93 Z1494 93),(R Z4670 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),(R Z5389 u84 84),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2967,Z6985,Z2967,Z2967⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3093,Z7714,(R u1 Z43 1)⟩,⟨Z1065,(R Z3995 u72 72),Z1065,Z1065⟩,⟨Z1830,(R (R Z4919 u12 12) u76 76),Z1830,Z1830⟩,⟨(R u49 Z2529 49),Z5776,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z260,Z3331,Z260,Z260⟩,⟨(R u93 Z1286 93),(R Z4163 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1974,(R (R Z4989 u12 12) u76 76),Z1974,Z1974⟩,⟨(R u113 Z2708 113),Z6180,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3585,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1402,Z4446,Z1402,Z1402⟩,⟨(R u99 Z2224 99),Z5124,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z2831,Z6612,Z2831,Z2831⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),Z3794,(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R u29 Z1510 29),Z4710,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2358 109),(R Z5462 u96 96),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z2998 u106 106),Z7061,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3176,Z7798,(R u1 Z90 1)⟩,⟨(R u88 Z1124 88),(R Z4043 u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u99 Z1850 99),(R (R Z4936 u12 12) u76 76),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u49 Z2576 49),(R Z5842 u106 106),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3397,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1330,Z4234,Z1330,Z1330⟩,⟨Z2042,(R (R (R Z5007 u12 12) u76 76) u96 96),Z2042,Z2042⟩,⟨Z2751,Z6352,Z2751,Z2751⟩⟩,⟨⟨(R Z537 u12 12),Z3633,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1422,(R Z4518 u96 96),Z1422,Z1422⟩,⟨Z2259,(R Z5270 u106 106),Z2259,Z2259⟩,⟨(R u88 Z2873 88),Z6681,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z905,Z3826,Z905,Z905⟩,⟨(R u29 Z1567 29),(R (R (R Z4741 u12 12) u72 72) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2420 109),Z5522,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3026,Z7105,Z3026,Z3026⟩⟩⟩,⟨⟨⟨Z147,(R Z3234 u64 64),Z147,Z147⟩,⟨Z1161,(R (R Z4071 u12 12) u76 76),Z1161,Z1161⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z4954 u12 12) u76 76),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2628,Z5976,Z2628,Z2628⟩⟩,⟨⟨(R u103 Z344 103),Z3464,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1353,(R Z4290 u84 84),Z1353,Z1353⟩,⟨(R u103 Z2062 103),(R (R Z5025 u12 12) u76 76),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2777,Z6418,Z2777,Z2777⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3706,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1471 29),Z4587,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2301 45),(R Z5362 u84 84),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u113 Z2928 113),Z6832,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z957,Z3856,Z957,Z957⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4827 u72 72) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2479 80),Z5621,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3047,Z7494,Z3047,Z3047⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3052,Z7539,(R u1 Z5 1)⟩,⟨Z979,Z3863,Z979,Z979⟩,⟨Z1733,(R (R Z4849 u72 72) u96 96),Z1733,Z1733⟩,⟨(R u49 Z2493 49),(R Z5636 u106 106),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z162 u12 12),(R u128 Z3246 128),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1171 u24 24),(R (R Z4081 u12 12) u76 76),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1930,(R (R Z4960 u12 12) u76 76),Z1930,Z1930⟩,⟨Z2642,Z5998,Z2642,Z2642⟩⟩,⟨⟨Z357,Z3496,Z357,Z357⟩,⟨Z1358,Z4318,Z1358,Z1358⟩,⟨Z2083,(R (R (R Z5037 u12 12) u76 76) u106 106),Z2083,Z2083⟩,⟨Z2782,Z6432,Z2782,Z2782⟩⟩,⟨⟨(R Z694 u16 16),Z3719,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1476 29),Z4602,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2312 45),(R (R Z5375 u84 84) u106 106),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2946,Z6856,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3082,Z7612,(R u65 Z29 65)⟩,⟨Z1005,Z3886,Z1005,Z1005⟩,⟨(R u103 (R u99 Z1798 99) 103),(R (R Z4907 u12 12) u76 76),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 Z2515 113),(R Z5740 u96 96),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z221 65),(R u128 (R Z3315 u96 96) 128),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96),(R (R Z4109 u12 12) u76 76),(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96)⟩,⟨Z1960,(R (R Z4977 u12 12) u76 76),Z1960,Z1960⟩,⟨Z2675,Z6084,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z452 65),Z3536,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1384,Z4386,Z1384,Z1384⟩,⟨Z2189,(R (R Z5053 u12 12) u76 76),Z2189,Z2189⟩,⟨(R u103 Z2816 103),Z6543,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z748 u16 16),Z3761,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1499 93),Z4682,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),(R Z5417 u84 84),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2976,Z7017,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3098,Z7720,(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),(R Z4011 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1835,(R (R Z4924 u12 12) u76 76),Z1835,Z1835⟩,⟨(R u113 Z2550 113),(R Z5797 u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z268,Z3351,Z268,Z268⟩,⟨Z1304,Z4194,Z1304,Z1304⟩,⟨(R u103 (R u99 Z2009 99) 103),(R (R (R Z4995 u12 12) u76 76) u106 106),(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z2734,Z6212,Z2734,Z2734⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3595,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1408,Z4458,Z1408,Z1408⟩,⟨(R u99 Z2233 99),Z5155,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z2841,Z6632,Z2841,Z2841⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3801,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1535 93),Z4726,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2383 45),(R Z5474 u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3006,Z7066,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3183,Z7806,(R u65 Z115 65)⟩,⟨(R u88 Z1133 88),(R (R Z4054 u12 12) u76 76),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1855,(R (R (R (R Z4941 u12 12) u76 76) u84 84) u96 96),Z1855,Z1855⟩,⟨(R u49 Z2590 49),Z5854,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z300,Z3424,Z300,Z300⟩,⟨Z1341,Z4250,Z1341,Z1341⟩,⟨Z2047,(R (R Z5012 u12 12) u76 76),Z2047,Z2047⟩,⟨Z2757,Z6371,Z2757,Z2757⟩⟩,⟨⟨Z557,Z3653,Z557,Z557⟩,⟨(R Z1437 u12 12),(R Z4534 u96 96),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2274,(R Z5314 u84 84),Z2274,Z2274⟩,⟨(R u128 (R u88 Z2881 88) 128),Z6696,(R u128 (R u88 Z2881 88) 128),(R u128 (R u88 Z2881 88) 128)⟩⟩,⟨⟨Z927,Z3835,Z927,Z927⟩,⟨(R u93 Z1592 93),(R (R (R Z4747 u12 12) u72 72) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2435,(R Z5566 u106 106),Z2435,Z2435⟩,⟨Z3032,Z7148,Z3032,Z3032⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3060,Z7543,(R u1 Z11 1)⟩,⟨(R Z984 u84 84),Z3874,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1737,(R (R Z4857 u72 72) u96 96),Z1737,Z1737⟩,⟨(R u49 Z2498 49),Z5669,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z166 u12 12),(R u128 Z3293 128),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u88 Z1177 88),(R (R Z4087 u12 12) u76 76),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1939,(R (R Z4964 u12 12) u76 76),Z1939,Z1939⟩,⟨Z2648,Z6006,Z2648,Z2648⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3503,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1368,(R Z4343 u106 106),Z1368,Z1368⟩,⟨(R u109 Z2122 109),(R (R (R Z5041 u12 12) u76 76) u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2787,Z6496,Z2787,Z2787⟩⟩,⟨⟨(R u80 Z710 80),Z3729,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1485 93),Z4610,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),(R Z5380 u84 84),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2953,Z6890,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3086,Z7705,(R u1 Z36 1)⟩,⟨(R Z1014 u24 24),(R (R (R Z3974 u12 12) u72 72) u76 76),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u103 (R u99 Z1808 99) 103),(R (R Z4911 u12 12) u76 76),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2522,Z5757,Z2522,Z2522⟩⟩,⟨⟨Z247,Z3319,Z247,Z247⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96),(R (R Z4114 u12 12) u76 76),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96)⟩,⟨Z1965,(R (R Z4981 u12 12) u76 76),Z1965,Z1965⟩,⟨(R Z2679 u84 84),Z6116,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z466,Z3563,Z466,Z466⟩,⟨Z1391,Z4407,Z1391,Z1391⟩,⟨Z2205,Z5067,Z2205,Z2205⟩,⟨(R u103 Z2821 103),Z6556,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u80 Z760 80),Z3765,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1503 29),Z4691,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2334 45),(R Z5432 u96 96),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2987,Z7032,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u45 (R u29 Z3121 29) 45),Z7730,(R u65 Z68 65)⟩,⟨Z1114,(R Z4026 u72 72),Z1114,Z1114⟩,⟨(R Z1839 u35 35),(R (R Z4928 u12 12) u76 76),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u113 Z2554 113),(R Z5801 u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z282,Z3357,Z282,Z282⟩,⟨Z1316,(R Z4210 u96 96),Z1316,Z1316⟩,⟨(R u103 (R u99 Z2016 99) 103),(R (R Z4999 u12 12) u76 76),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2743,Z6252,Z2743,Z2743⟩⟩,⟨⟨Z524,Z3615,Z524,Z524⟩,⟨Z1412,Z4478,Z1412,Z1412⟩,⟨Z2243,Z5180,Z2243,Z2243⟩,⟨(R (R Z2864 u24 24) u64 64),Z6648,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3816,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),(R (R (R Z4734 u12 12) u72 72) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),(R Z5490 u106 106),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3016,Z7097,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u128 Z3200 128),Z7825,(R u65 Z125 65)⟩,⟨(R u88 Z1137 88),(R (R Z4061 u12 12) u76 76),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1861,(R (R (R Z4947 u12 12) u76 76) u84 84),Z1861,Z1861⟩,⟨(R u113 Z2605 113),Z5922,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z314,Z3451,Z314,Z314⟩,⟨Z1345,(R Z4266 u84 84),Z1345,Z1345⟩,⟨(R Z2051 u39 39),(R (R Z5017 u12 12) u76 76),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2769,Z6380,Z2769,Z2769⟩⟩,⟨⟨(R Z562 u76 76),Z3668,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1461 u84 84) u96 96),(R Z4546 u96 96),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5330 u84 84),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u128 (R u88 Z2886 88) 128),Z6798,(R u128 (R u88 Z2886 88) 128),(R u128 (R u88 Z2886 88) 128)⟩⟩,⟨⟨(R Z931 u84 84),Z3848,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z4774 u72 72),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5601 u96 96) u106 106),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3037,Z7266,Z3037,Z3037⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3067,Z7580,(R u65 Z19 65)⟩,⟨Z991,Z3878,Z991,Z991⟩,⟨Z1757,(R Z4864 u72 72),Z1757,Z1757⟩,⟨(R u49 Z2505 49),Z5699,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R u128 Z3301 128),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u88 Z1182 88),(R (R Z4098 u12 12) u76 76),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1945,(R (R (R Z4968 u12 12) u76 76) u96 96),Z1945,Z1945⟩,⟨Z2652,Z6020,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z414 1),Z3519,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1375,Z4355,Z1375,Z1375⟩,⟨Z2150,(R (R Z5045 u12 12) u76 76),Z2150,Z2150⟩,⟨Z2794,Z6512,Z2794,Z2794⟩⟩,⟨⟨Z714,Z3735,Z714,Z714⟩,⟨(R u93 Z1490 93),(R Z4658 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),(R Z5386 u84 84),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2963,Z6960,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 Z3090 128),Z7709,(R u1 Z40 1)⟩,⟨(R u29 Z1051 29),(R (R Z3986 u72 72) u84 84),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z4916 u12 12) u76 76),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u49 Z2526 49),(R Z5770 u106 106),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z255,Z3326,Z255,Z255⟩,⟨(R u29 Z1267 29),(R (R Z4119 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1971,(R (R Z4986 u12 12) u76 76),Z1971,Z1971⟩,⟨(R u49 Z2693 49),Z6140,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z479,Z3575,Z479,Z479⟩,⟨Z1396,Z4434,Z1396,Z1396⟩,⟨(R u99 Z2217 99),Z5113,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2828,Z6604,Z2828,Z2828⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),Z3773,(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1507 29),Z4702,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2338 45),Z5441,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z2995 u106 106),Z7057,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩⟩,⟨⟨⟨Z87,(R u109 (R u93 Z3150 93) 109),Z7749,Z87⟩,⟨(R Z1119 u24 24),(R Z4038 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u99 Z1847 99),(R (R Z4933 u12 12) u76 76),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 Z2558 113),Z5814,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z292,Z3385,Z292,Z292⟩,⟨Z1323,(R Z4227 u106 106),Z1323,Z1323⟩,⟨(R u103 Z2027 103),(R (R (R Z5003 u12 12) u76 76) u96 96),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2748,Z6280,Z2748,Z2748⟩⟩,⟨⟨(R Z533 u12 12),Z3619,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1417,Z4502,Z1417,Z1417⟩,⟨Z2253,Z5212,Z2253,Z2253⟩,⟨(R u128 Z2868 128),Z6668,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z894,Z3823,Z894,Z894⟩,⟨(R u29 Z1564 29),(R (R (R Z4738 u12 12) u72 72) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2411 109),Z5500,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3021,Z7102,Z3021,Z3021⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3229,Z7840,(R u99 (R u65 Z129 65) 99)⟩,⟨Z1146,(R (R Z4066 u12 12) u76 76),Z1146,Z1146⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R Z4951 u12 12) u76 76) u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z5964,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3458,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1349,(R Z4277 u84 84),Z1349,Z1349⟩,⟨(R u103 Z2058 103),(R (R (R Z5022 u12 12) u76 76) u106 106),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2774,Z6396,Z2774,Z2774⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3677,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u96 96),(R Z4563 u106 106),(R (R (R Z1465 u76 76) u84 84) u96 96),(R (R (R Z1465 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5359 u84 84),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z2916,Z6810,Z2916,Z2916⟩⟩,⟨⟨Z936,Z3853,Z936,Z936⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z4811 u72 72),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z5614,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3044,Z7390,Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3075 u64 64),Z7584,(R u65 Z24 65)⟩,⟨Z998,Z3882,Z998,Z998⟩,⟨(R (R Z1762 u97 97) u106 106),(R (R Z4887 u72 72) u106 106),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u113 Z2510 113),(R (R Z5734 u96 96) u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z194,(R u128 Z3311 128),Z194,Z194⟩,⟨Z1187,(R (R Z4103 u12 12) u76 76),Z1187,Z1187⟩,⟨Z1950,(R (R Z4973 u12 12) u76 76),Z1950,Z1950⟩,⟨Z2665,Z6072,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z440 65),Z3527,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1380,Z4366,Z1380,Z1380⟩,⟨Z2157,(R (R Z5049 u12 12) u76 76),Z2157,Z2157⟩,⟨(R Z2808 u39 39),Z6528,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z741,Z3756,Z741,Z741⟩,⟨(R u93 Z1495 93),(R Z4671 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),(R (R Z5397 u84 84) u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2968,Z6987,Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3094,Z7715,(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),(R Z3998 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,(R (R Z4920 u12 12) u76 76),Z1831,Z1831⟩,⟨(R u49 Z2530 49),Z5778,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z261,Z3333,Z261,Z261⟩,⟨(R u93 Z1287 93),Z4174,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1975,(R (R Z4990 u12 12) u76 76),Z1975,Z1975⟩,⟨(R u113 Z2714 113),Z6184,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z491,Z3586,Z491,Z491⟩,⟨Z1403,Z4447,Z1403,Z1403⟩,⟨Z2225,Z5125,Z2225,Z2225⟩,⟨(R u103 Z2832 103),Z6616,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),Z3795,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1531 93),Z4711,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),Z5464,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z2999,Z7062,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3179 u64 64),Z7799,(R u1 Z91 1)⟩,⟨(R u88 Z1125 88),(R Z4046 u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u99 Z1851 99),(R (R (R Z4937 u12 12) u76 76) u84 84),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u49 Z2577 49),(R Z5844 u106 106),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3399,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1333,Z4238,Z1333,Z1333⟩,⟨Z2043,(R (R (R Z5008 u12 12) u76 76) u96 96),Z2043,Z2043⟩,⟨Z2752,Z6360,Z2752,Z2752⟩⟩,⟨⟨Z550,Z3635,Z550,Z550⟩,⟨Z1424,(R Z4519 u96 96),Z1424,Z1424⟩,⟨(R Z2264 u12 12),Z5274,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u128 (R u88 Z2875 88) 128),Z6682,(R u128 (R u88 Z2875 88) 128),(R u128 (R u88 Z2875 88) 128)⟩⟩,⟨⟨Z906,Z3827,Z906,Z906⟩,⟨(R u29 Z1568 29),(R (R (R Z4742 u12 12) u72 72) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2421 109),Z5527,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3028,Z7120,Z3028,Z3028⟩⟩⟩,⟨⟨⟨Z148,(R Z3235 u64 64),Z148,Z148⟩,⟨Z1165,(R (R Z4074 u12 12) u76 76),Z1165,Z1165⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z4955 u12 12) u76 76) u96 96),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2633,Z5978,Z2633,Z2633⟩⟩,⟨⟨(R u103 Z345 103),Z3465,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1354,(R Z4302 u84 84),Z1354,Z1354⟩,⟨(R u103 Z2064 103),(R (R Z5026 u12 12) u76 76),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2778,Z6420,Z2778,Z2778⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3708,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1472 29),(R Z4593 u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2302 45),(R (R Z5363 u84 84) u96 96),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u113 Z2933 113),Z6833,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z958,Z3857,Z958,Z958⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4831 u72 72) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z5622,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3048,Z7495,Z3048,Z3048⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3054,Z7540,(R u1 Z6 1)⟩,⟨Z980,Z3866,Z980,Z980⟩,⟨Z1734,(R (R Z4850 u72 72) u96 96),Z1734,Z1734⟩,⟨(R u49 Z2494 49),Z5648,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3263,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1172 u24 24),(R (R Z4083 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1931,(R (R Z4961 u12 12) u76 76),Z1931,Z1931⟩,⟨Z2645,Z6000,Z2645,Z2645⟩⟩,⟨⟨Z360,Z3498,Z360,Z360⟩,⟨Z1359,Z4322,Z1359,Z1359⟩,⟨(R u45 Z2084 45),(R (R (R Z5038 u12 12) u76 76) u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2784,Z6436,Z2784,Z2784⟩⟩,⟨⟨(R Z695 u16 16),Z3722,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1477 29),Z4603,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),(R Z5376 u84 84),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2947,Z6857,Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 Z3083 128),Z7625,(R u65 Z31 65)⟩,⟨Z1009,(R (R Z3899 u12 12) u76 76),Z1009,Z1009⟩,⟨(R u99 Z1799 99),(R (R Z4908 u12 12) u76 76),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2517 113),(R Z5748 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z226 65),(R u128 (R Z3316 u96 96) 128),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u96 96),(R (R Z4110 u12 12) u76 76),(R (R u88 (R Z1249 u84 84) 88) u96 96),(R (R u88 (R Z1249 u84 84) 88) u96 96)⟩,⟨Z1961,(R (R Z4978 u12 12) u76 76),Z1961,Z1961⟩,⟨(R Z2676 u84 84),Z6096,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z455,Z3540,Z455,Z455⟩,⟨Z1385,Z4387,Z1385,Z1385⟩,⟨Z2193,(R (R Z5054 u12 12) u76 76),Z2193,Z2193⟩,⟨Z2817,Z6544,Z2817,Z2817⟩⟩,⟨⟨(R u80 Z755 80),Z3762,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1500,Z4683,Z1500,Z1500⟩,⟨(R u45 Z2331 45),Z5421,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2979,Z7019,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3102,Z7721,(R u65 Z65 65)⟩,⟨Z1091,(R Z4014 u72 72),Z1091,Z1091⟩,⟨Z1836,(R (R Z4925 u12 12) u76 76),Z1836,Z1836⟩,⟨(R u113 Z2551 113),(R Z5798 u106 106),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z269,Z3352,Z269,Z269⟩,⟨Z1307,Z4198,Z1307,Z1307⟩,⟨(R u103 (R u99 Z2010 99) 103),(R (R Z4996 u12 12) u76 76),(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2736,Z6216,Z2736,Z2736⟩⟩,⟨⟨(R Z510 u106 106),Z3596,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1409,Z4459,Z1409,Z1409⟩,⟨(R u99 Z2235 99),(R Z5158 u106 106),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z2843,Z6636,Z2843,Z2843⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3810,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1536 93),Z4727,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2385 45),Z5476,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3009,Z7082,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u128 Z3195 128),Z7810,(R u65 Z116 65)⟩,⟨(R u88 Z1134 88),(R (R Z4055 u12 12) u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1856,(R (R (R Z4942 u12 12) u76 76) u84 84),Z1856,Z1856⟩,⟨(R u113 Z2602 113),Z5857,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z302,Z3427,Z302,Z302⟩,⟨Z1342,(R Z4253 u84 84),Z1342,Z1342⟩,⟨Z2048,(R (R (R Z5014 u12 12) u76 76) u106 106),Z2048,Z2048⟩,⟨Z2763,Z6372,Z2763,Z2763⟩⟩,⟨⟨(R Z559 u76 76),Z3656,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1438 u12 12),(R Z4535 u96 96),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨Z2276,(R Z5318 u84 84),Z2276,Z2276⟩,⟨(R u88 Z2882 88),Z6704,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z928,Z3843,Z928,Z928⟩,⟨(R u93 Z1593 93),(R (R (R Z4748 u12 12) u72 72) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2456 u64 64),(R Z5570 u106 106),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3033,Z7150,Z3033,Z3033⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3061,Z7544,(R u1 Z15 1)⟩,⟨(R Z985 u84 84),Z3875,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1750,(R (R Z4858 u72 72) u96 96),Z1750,Z1750⟩,⟨(R u49 Z2499 49),Z5671,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z167 u12 12),(R u128 Z3295 128),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u88 Z1179 88),(R (R (R Z4094 u12 12) u76 76) u106 106),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1940,(R (R Z4965 u12 12) u76 76),Z1940,Z1940⟩,⟨Z2649,Z6008,Z2649,Z2649⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3505,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1369,Z4346,Z1369,Z1369⟩,⟨(R u109 Z2128 109),(R (R Z5042 u12 12) u76 76),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2789,Z6504,Z2789,Z2789⟩⟩,⟨⟨(R u80 Z711 80),Z3730,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1486 93),Z4618,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),(R Z5381 u84 84),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2958,Z6912,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3087,Z7706,(R u1 Z37 1)⟩,⟨Z1042,(R (R (R Z3975 u12 12) u72 72) u76 76),Z1042,Z1042⟩,⟨(R u103 (R u99 Z1809 99) 103),(R (R Z4912 u12 12) u76 76),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u49 Z2523 49),Z5758,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z249,Z3320,Z249,Z249⟩,⟨Z1254,(R (R Z4115 u12 12) u76 76),Z1254,Z1254⟩,⟨Z1967,(R (R Z4982 u12 12) u76 76),Z1967,Z1967⟩,⟨(R Z2680 u84 84),Z6120,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z469,Z3564,Z469,Z469⟩,⟨Z1393,Z4414,Z1393,Z1393⟩,⟨(R Z2210 u35 35),(R Z5078 u84 84),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2822,Z6560,Z2822,Z2822⟩⟩,⟨⟨Z767,Z3767,Z767,Z767⟩,⟨(R u29 Z1504 29),Z4694,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2335 45),Z5434,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2990,Z7045,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u45 (R u29 Z3124 29) 45),Z7741,(R u65 Z69 65)⟩,⟨(R Z1116 u24 24),(R Z4027 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1844,(R (R (R Z4930 u12 12) u76 76) u106 106),Z1844,Z1844⟩,⟨(R u113 Z2555 113),Z5803,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z283,Z3359,Z283,Z283⟩,⟨Z1317,(R Z4211 u96 96),Z1317,Z1317⟩,⟨(R u103 (R u99 Z2020 99) 103),(R (R Z5000 u12 12) u76 76),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2745,Z6268,Z2745,Z2745⟩⟩,⟨⟨Z525,Z3616,Z525,Z525⟩,⟨Z1413,Z4490,Z1413,Z1413⟩,⟨Z2245,Z5182,Z2245,Z2245⟩,⟨(R (R Z2865 u24 24) u64 64),Z6656,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3818,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),(R (R (R (R Z4735 u12 12) u72 72) u76 76) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),Z5495,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3017,Z7099,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3209,Z7828,(R u65 Z126 65)⟩,⟨Z1138,(R (R Z4062 u12 12) u76 76),Z1138,Z1138⟩,⟨Z1870,(R (R (R Z4948 u12 12) u76 76) u84 84),Z1870,Z1870⟩,⟨(R u113 Z2612 113),Z5938,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3452,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1346,(R (R Z4270 u84 84) u96 96),Z1346,Z1346⟩,⟨(R Z2052 u39 39),(R (R Z5018 u12 12) u76 76),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2770,Z6384,Z2770,Z2770⟩⟩,⟨⟨(R Z563 u76 76),Z3671,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R Z1462 u76 76) u96 96),(R Z4547 u96 96),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5340 u84 84),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z2893,Z6799,Z2893,Z2893⟩⟩,⟨⟨(R Z932 u84 84),Z3849,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z4789 u72 72) u84 84),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5605 u96 96),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3038,Z7285,Z3038,Z3038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3068,Z7581,(R u65 Z20 65)⟩,⟨Z992,Z3879,Z992,Z992⟩,⟨(R (R Z1759 u97 97) u106 106),(R (R Z4869 u72 72) u106 106),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u113 Z2506 113),Z5701,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R u128 Z3302 128),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1183 88),(R (R Z4099 u12 12) u76 76),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1946,(R (R Z4969 u12 12) u76 76),Z1946,Z1946⟩,⟨Z2653,Z6024,Z2653,Z2653⟩⟩,⟨⟨(R u1 Z415 1),Z3521,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1376,Z4358,Z1376,Z1376⟩,⟨Z2151,(R (R Z5046 u12 12) u76 76),Z2151,Z2151⟩,⟨Z2796,Z6516,Z2796,Z2796⟩⟩,⟨⟨Z715,Z3737,Z715,Z715⟩,⟨(R u93 Z1492 93),(R Z4659 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),(R Z5387 u84 84),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2964,Z6961,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 Z3091 128),Z7710,(R u1 Z41 1)⟩,⟨(R u29 Z1056 29),(R Z3990 u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1818,(R (R Z4917 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u49 Z2527 49),(R Z5771 u106 106),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z258,Z3327,Z258,Z258⟩,⟨Z1278,Z4130,Z1278,Z1278⟩,⟨Z1972,(R (R Z4987 u12 12) u76 76),Z1972,Z1972⟩,⟨(R u49 Z2694 49),Z6148,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z480 u12 12),Z3581,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1400,(R Z4442 u106 106),Z1400,Z1400⟩,⟨(R u99 Z2220 99),Z5114,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u103 Z2829 103),Z6606,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z3774,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1508 29),Z4706,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2339 45),Z5449,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z2996 u106 106),Z7058,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩⟩,⟨⟨⟨Z88,(R u109 (R u93 Z3151 93) 109),Z7761,Z88⟩,⟨(R Z1121 u24 24),(R Z4039 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u99 Z1848 99),(R (R Z4934 u12 12) u76 76),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2574,(R Z5839 u106 106),Z2574,Z2574⟩⟩,⟨⟨Z293,Z3386,Z293,Z293⟩,⟨Z1327,Z4230,Z1327,Z1327⟩,⟨Z2030,(R (R (R (R Z5005 u12 12) u76 76) u96 96) u106 106),Z2030,Z2030⟩,⟨Z2749,Z6284,Z2749,Z2749⟩⟩,⟨⟨(R Z534 u12 12),Z3620,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1418,Z4506,Z1418,Z1418⟩,⟨Z2254,Z5225,Z2254,Z2254⟩,⟨(R u88 Z2870 88),Z6676,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z901,Z3824,Z901,Z901⟩,⟨(R u29 Z1565 29),(R (R (R Z4739 u12 12) u72 72) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),Z5508,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3022,Z7103,Z3022,Z3022⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z3232 u64 64),Z7844,(R u99 (R u65 Z130 65) 99)⟩,⟨Z1148,(R (R Z4067 u12 12) u76 76),Z1148,Z1148⟩,⟨(R u109 Z1905 109),(R (R Z4952 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2616 113),Z5968,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3460,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1350,(R Z4278 u84 84),Z1350,Z1350⟩,⟨(R u103 Z2059 103),(R (R Z5023 u12 12) u76 76),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2775,Z6408,Z2775,Z2775⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3679,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1468 29),Z4570,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2297 45),(R Z5360 u84 84),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u113 Z2921 113),Z6811,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z941,Z3854,Z941,Z941⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z4815 u72 72) u96 96),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u128 Z2473 128),Z5615,(R u128 Z2473 128),(R u128 Z2473 128)⟩,⟨Z3045,Z7490,Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3078 u64 64),Z7586,(R u65 Z25 65)⟩,⟨Z999,Z3883,Z999,Z999⟩,⟨(R (R Z1763 u97 97) u106 106),(R (R Z4904 u12 12) u76 76),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u113 Z2511 113),(R (R Z5735 u96 96) u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z195 1),(R u128 (R Z3312 u96 96) 128),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1193,(R (R Z4105 u12 12) u76 76),Z1193,Z1193⟩,⟨Z1953,(R (R Z4974 u12 12) u76 76),Z1953,Z1953⟩,⟨Z2666,Z6074,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z441 65),Z3528,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,Z4367,Z1381,Z1381⟩,⟨Z2158,(R (R Z5050 u12 12) u76 76),Z2158,Z2158⟩,⟨Z2809,Z6537,Z2809,Z2809⟩⟩,⟨⟨Z742,Z3758,Z742,Z742⟩,⟨(R u93 Z1496 93),Z4674,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),(R (R Z5401 u84 84) u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2969,Z6994,Z2969,Z2969⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z3095 128),Z7716,(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),(R Z4002 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,(R (R (R Z4921 u12 12) u76 76) u84 84),Z1832,Z1832⟩,⟨(R u49 Z2531 49),Z5784,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z262,Z3335,Z262,Z262⟩,⟨(R u93 Z1292 93),Z4179,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1976,(R (R (R Z4991 u12 12) u76 76) u96 96),Z1976,Z1976⟩,⟨(R u113 Z2719 113),Z6192,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z502,Z3589,Z502,Z502⟩,⟨Z1404,Z4450,Z1404,Z1404⟩,⟨(R u99 Z2229 99),Z5132,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u103 Z2833 103),Z6620,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),Z3797,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1532 93),Z4714,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2363 109),(R Z5466 u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3000,Z7063,Z3000,Z3000⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3180 u64 64),Z7800,(R u1 Z99 1)⟩,⟨Z1128,(R Z4047 u72 72),Z1128,Z1128⟩,⟨(R u99 Z1852 99),(R (R (R Z4938 u12 12) u76 76) u84 84),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u49 Z2579 49),(R Z5845 u106 106),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3413,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1335,Z4239,Z1335,Z1335⟩,⟨Z2044,(R (R (R Z5009 u12 12) u76 76) u96 96),Z2044,Z2044⟩,⟨Z2754,Z6364,Z2754,Z2754⟩⟩,⟨⟨Z551,Z3637,Z551,Z551⟩,⟨Z1426,(R (R Z4526 u96 96) u106 106),Z1426,Z1426⟩,⟨(R Z2266 u12 12),(R Z5292 u106 106),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u88 Z2876 88),Z6683,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z907,Z3829,Z907,Z907⟩,⟨(R u29 Z1569 29),(R (R (R (R Z4744 u12 12) u72 72) u76 76) u106 106),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5531,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3029,Z7129,Z3029,Z3029⟩⟩⟩,⟨⟨⟨Z151,Z3237,Z151,Z151⟩,⟨Z1167,(R (R Z4075 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1924,(R (R Z4956 u12 12) u76 76),Z1924,Z1924⟩,⟨Z2636,Z5980,Z2636,Z2636⟩⟩,⟨⟨(R u103 Z346 103),Z3488,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1355,(R Z4306 u84 84),Z1355,Z1355⟩,⟨Z2067,(R (R Z5027 u12 12) u76 76),Z2067,Z2067⟩,⟨Z2779,Z6424,Z2779,Z2779⟩⟩,⟨⟨Z671,Z3710,Z671,Z671⟩,⟨(R u29 Z1473 29),(R Z4594 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2303 45),(R (R Z5364 u84 84) u96 96),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u113 Z2934 113),Z6840,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z959,Z3858,Z959,Z959⟩,⟨Z1712,(R Z4835 u72 72),Z1712,Z1712⟩,⟨(R u128 (R u80 Z2481 80) 128),Z5623,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3049,Z7514,Z3049,Z3049⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35044 ok35044)
