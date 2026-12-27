import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s36072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277107) (lf 7674737355146901635140) (lf 57349)) (node (lf 128105521160329) (lf 1144024267454660680) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120453701) (lf 9372026952319524274228) (lf 44535120453701) (lf 44535120453701)) (node (lf 1049465172316979368) (lf 8560262102494514708488) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2751537159) (lf 3244397) (lf 2751537159) (lf 2751537159)) (node (lf 131404458762415) (lf 1080962874132037648) (lf 131404458762415) (lf 131404458762415)) (node (lf 15973613710) (lf 138001058430984) (lf 15973613710) (lf 15973613710)) (node (lf 62129722695761) (lf 792723704303091732) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 82814444134824463330082835) (lf 810733699330375708) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424633258023) (lf 8265042150715703230492) (lf 65424633258023) (lf 65424633258023)) (node (lf 972895731106496662) (lf 1130534359494672422) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 69826975162455) (lf 9076545771971115532324) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1368227) (lf 1135002771931029550) (lf 1368227) (lf 1368227)) (node (lf 8389107757) (lf 8855401020266358947884) (lf 8389107757) (lf 8389107757)) (node (lf 1990851) (lf 1130534363923857512) (lf 1990851) (lf 1990851)) (node (lf 1157564759124345056) (lf 7674737338654227218470) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1204363) (lf 3506497) (lf 7969930297422576746566) (lf 1204363)) (node (lf 8633859947400709554314) (lf 1080987068958376032) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 9298167919530025418806) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104396091627) (lf 1153003977374351372) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1006739467) (lf 3424633) (lf 1006739467) (lf 1006739467)) (node (lf 97318457409704) (lf 963880277192015888) (lf 97318457409704) (lf 97318457409704)) (node (lf 15101206729) (lf 101164465217548) (lf 15101206729) (lf 15101206729)) (node (lf 132507057856689) (lf 1098975076034707476) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12147925139) (lf 1134996726765027356) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669463) (lf 8264952085320225423400) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622509769) (lf 138005219508342) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986913369) (lf 972878685588357156) (lf 7986913369) (lf 7986913369))) (node (node (lf 6641602578041397330052) (lf 1080962877555081268) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292335) (lf 7896026214343152943150) (lf 12819292335) (lf 12819292335)) (node (lf 15638241477) (lf 1152999579059339272) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 891820490170613828) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3342667) (lf 9076770976141740277840) (lf 10000343173)) (node (lf 130303739125901) (lf 756690501989793808) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311039013061) (lf 1144046255204073536) (lf 119311039013061) (lf 119311039013061)) (node (lf 1957999) (lf 1107982274752593932) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049483) (lf 3441023) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308953267) (lf 9297915703657241051164) (lf 16308953267) (lf 16308953267)) (node (lf 14564352149) (lf 138000521658388) (lf 14564352149) (lf 14564352149)) (node (lf 16577896691) (lf 8560027923010472411158) (lf 16577896691) (lf 16577896691))) (node (node (lf 963870385950048390) (lf 1144006672785104936) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416614568) (lf 9298122875837170237480) (lf 12416614568) (lf 12416614568)) (node (lf 6510338135) (lf 17181925560) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050138345532) (lf 7969885242734605287460) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 100616656707719) (lf 1144014371850010678) (lf 100616656707719) (lf 100616656707719)) (node (lf 1614019) (lf 8855401021365870575662) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 891809492369981448) (lf 7449927719) (lf 7449927719)) (node (lf 3522833) (lf 140753327489132) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617434119) (lf 3473761) (lf 1153056759033544792) (lf 2617434119)) (node (lf 25841409253391) (lf 963864884028997648) (lf 25841409253391) (lf 25841409253391)) (node (lf 1486246156182241290) (lf 9372081014206750490710) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 132507192058031) (lf 8781388847497343172622) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1215997189164187654) (lf 13086752784) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 103916265447573) (lf 810733699129049116) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254295) (lf 1130512369127571492) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980549861) (lf 1153035863883120662) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537312397) (lf 1144008874291871788) (lf 10537312397) (lf 10537312397)) (node (lf 1564851) (lf 8264952087519248678956) (lf 1564851) (lf 1564851)) (node (lf 827459) (lf 1130534361642156102) (lf 827459) (lf 827459)) (node (lf 141304358953199) (lf 9076770951952484466724) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 97318121824421) (lf 138551552344128) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630279) (lf 1008905279020466228) (lf 1630279) (lf 1630279)) (node (lf 7584161893) (lf 7674728314962298044424) (lf 7584161893) (lf 7584161893)) (node (lf 3260709) (lf 1107999869891428432) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548871) (lf 3359031) (lf 7969930296323065118788) (lf 548871)) (node (lf 8560118005452542083208) (lf 1008923975214694486) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933703852103) (lf 1008906378532094006) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449960491) (lf 1153040260990173192) (lf 7449960491) (lf 7449960491))) (node (node (lf 4899086345) (lf 3285391) (lf 4899086345) (lf 4899086345)) (node (lf 131403384971407) (lf 900819985864507408) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192777) (lf 1130522262853320712) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792527921232) (lf 7674584206371291693076) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 12013723795) (lf 85766403784732) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 8265105201110486532124) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777753) (lf 12349472795) (lf 1777753) (lf 1777753)) (node (lf 135805995245751) (lf 891809494249029668) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 29140078370853) (lf 1144021519413788718) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091061) (lf 9298167914032467279916) (lf 16980091061) (lf 16980091061)) (node (lf 7315726437) (lf 1130537662727225452) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 1153049059096592422) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3195205) (lf 1153035867104346182) (lf 1089541)) (node (lf 59926403964941) (lf 1135030264486920288) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135164195684672269221896) (lf 1008916274136809536) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 139104127639725) (lf 7231862344203410636812) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 131953275011240) (lf 1008923970718318608) (lf 131953275011240) (lf 131953275011240)) (node (lf 16174948553) (lf 1130531059214909452) (lf 16174948553) (lf 16174948553)) (node (lf 141303419314353) (lf 1153029266679037972) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12147925125) (lf 774711505823563816) (lf 12147925125) (lf 12147925125)) (node (lf 135801968320663) (lf 8264961092519480180776) (lf 135801968320663) (lf 135801968320663)) (node (lf 761939) (lf 138001864130628) (lf 761939) (lf 761939)) (node (lf 206716105719896) (lf 1098979475154960420) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 8412526040113556504708) (lf 1144013272338382900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325167) (lf 900815587818078254) (lf 17114325167) (lf 17114325167)) (node (lf 15906676901) (lf 792716006916276232) (lf 15906676901) (lf 15906676901)) (node (lf 3293449) (lf 936857585956028486) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 1153049061915164752) (lf 11074117765)) (node (lf 103915728511117) (lf 85766202163216) (lf 103915728511117) (lf 103915728511117)) (node (lf 119310502109321) (lf 9298122893429356281928) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438324271) (lf 9076861010750892507148) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10537246853) (lf 89620667195420) (lf 10537246853) (lf 10537246853)) (node (lf 64324987412517) (lf 7895981168451274506268) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443449541) (lf 1130531059751780372) (lf 16443449541) (lf 16443449541)) (node (lf 16577880243) (lf 1153011674626949142) (lf 16577880243) (lf 16577880243))) (node (node (lf 5972860937) (lf 94568939257900) (lf 5972860937) (lf 5972860937)) (node (lf 499739) (lf 9371954888128416448552) (lf 499739) (lf 499739)) (node (lf 12986944728738600517712) (lf 1130531062973005892) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304224653501) (lf 9076689887159191650340) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 127005338427527) (lf 109964249595968) (lf 127005338427527) (lf 127005338427527)) (node (lf 1459221259681833026) (lf 9298167915131978907694) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16040927463) (lf 1071953477465128968) (lf 16040927463) (lf 16040927463)) (node (lf 3375385) (lf 140753864360052) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 9076870070726705397868) (lf 10134560903)) (node (lf 61026049777679) (lf 819750793317302288) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906414733) (lf 9372081028500401651824) (lf 15906414733) (lf 15906414733)) (node (lf 17114718443) (lf 101166882078734) (lf 17114718443) (lf 17114718443))) (node (node (lf 1171591) (lf 123156241842192) (lf 1171591) (lf 1171591)) (node (lf 134702591025301) (lf 8855247889082935050268) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 1130534359360454692) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980596) (lf 9076861016248450646038) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237135) (lf 95668450885678) (lf 1237135) (lf 1237135)) (node (lf 2056371) (lf 819749694476828716) (lf 2056371) (lf 2056371)) (node (lf 1892581) (lf 1130522267685158992) (lf 1892581) (lf 1892581)) (node (lf 1153061709118619886) (lf 1153049058962374692) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 128104984289447) (lf 139651063988288) (lf 128104984289447) (lf 128104984289447)) (node (lf 98531217821732469624815622) (lf 8265042163909842763828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161833) (lf 1153029265873731592) (lf 7584161833) (lf 7584161833)) (node (lf 3211559) (lf 1108004267937939544) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 1153035866970128452) (lf 1138821)) (node (lf 3020251147) (lf 1135024762163740707) (lf 3020251147) (lf 3020251147)) (node (lf 48933166964745) (lf 7896107283534492270646) (lf 48933166964745) (lf 48933166964745)) (node (lf 1126030764565946538) (lf 9076861008551869251592) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 110512261111943) (lf 3408241) (lf 110512261111943) (lf 110512261111943)) (node (lf 8781442908838841073806) (lf 1135007169977434128) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1513271053890756680) (lf 1130537656016338952) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 141303419363561) (lf 9076536755975767752724) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1220629) (lf 900827138327379996) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 9371954881531346681884) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401673) (lf 138001998282822) (lf 5973401673) (lf 5973401673)) (node (lf 135805189939383) (lf 1062946280089419812) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88255274378863047984037892) (lf 107214463828020) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1135011022027194524) (lf 7379508373079091216430) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 7852630117) (lf 1130538762373087342) (lf 7852630117) (lf 7852630117)) (node (lf 3260675) (lf 108864000622662) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 1153040265150922822) (lf 4630585349)) (node (lf 11068532857727317475340) (lf 1144037463741677664) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595147973) (lf 1008923970718318656) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057823917) (lf 8560027917512914272268) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 7717953587) (lf 1080987063388209168) (lf 7717953587) (lf 7717953587)) (node (lf 5839151123) (lf 138000521609230) (lf 5839151123) (lf 5839151123)) (node (lf 9445818464107210014896) (lf 9076861015148939018260) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5838659591) (lf 900812295390167080) (lf 5838659591) (lf 5838659591)) (node (lf 9076626847213796245654) (lf 1134999473396121640) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007711) (lf 138004280049768) (lf 1007711) (lf 1007711)) (node (lf 1040507) (lf 7674728330355460833316) (lf 1040507) (lf 1040507))) (node (node (lf 56628540203047) (lf 107214598045750) (lf 56628540203047) (lf 56628540203047)) (node (lf 175926223028284) (lf 1135002771931004974) (lf 175926223028284) (lf 175926223028284)) (node (lf 9003074085041038983332) (lf 7674584199774221926408) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195149) (lf 1044949474571255888) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3539287) (lf 1153056758496673872) (lf 1105927)) (node (lf 130303739076749) (lf 1134992876326060048) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035209) (lf 9298239987019668127816) (lf 128107132035209) (lf 128107132035209)) (node (lf 13503521126143666995246) (lf 6125057700878335901710) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1171471) (lf 92369915805712) (lf 1171471) (lf 1171471)) (node (lf 11363716799950764785700) (lf 9371720694350722990108) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 134154915823812) (lf 138001058545686) (lf 134154915823812) (lf 134154915823812)) (node (lf 8389566579) (lf 1098975076168925206) (lf 8389566579) (lf 8389566579))) (node (node (lf 153937533632520) (lf 963864884029186092) (lf 153937533632520) (lf 153937533632520)) (node (lf 516123) (lf 783720897457799212) (lf 516123) (lf 516123)) (node (lf 1585320401323098192) (lf 1130538759554515012) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1153060609606910140) (lf 8707800041680603316260) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 8486322021408760414342) (lf 123156241842240) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1459221259480481796) (lf 819754092523339828) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577847527) (lf 891813890416492552) (lf 16577847527) (lf 16577847527)) (node (lf 3375389) (lf 1044942878038360132) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 1153055660998295662) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 1008901980485435408) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15839297676) (lf 1130480481410842632) (lf 15839297676) (lf 15839297676)) (node (lf 140203773452463) (lf 1044936278150021134) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 44531361898509) (lf 138549404860432) (lf 44531361898509) (lf 44531361898509)) (node (lf 6936804533563976614036) (lf 7379517370382741323804) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415303) (lf 138000521805862) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986896951) (lf 792724804888477732) (lf 7986896951) (lf 7986896951))) (node (node (lf 1843357) (lf 900827139535339566) (lf 1843357) (lf 1843357)) (node (lf 4362575925) (lf 963864884029161516) (lf 4362575925) (lf 4362575925)) (node (lf 1876131) (lf 1130538760359821392) (lf 1876131) (lf 1876131)) (node (lf 1148555360443678910) (lf 1153055656032239652) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 101716705222821) (lf 1008916278633300040) (lf 101716705222821) (lf 101716705222821)) (node (lf 13490512007) (lf 8265105214304626065460) (lf 13490512007) (lf 13490512007)) (node (lf 132506789404873) (lf 8707754990291166740488) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326247) (lf 140753059119208) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 8707908145663846449220) (lf 1138823)) (node (lf 11611234443) (lf 1144031961552699459) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 9371846809433940754486) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930661) (lf 6051171644292049518604) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 900812293645844612) (lf 3539313) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 97318524526761) (lf 123151745286160) (lf 97318524526761) (lf 97318524526761)) (node (lf 12396716473473078722576) (lf 1130484879725854732) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419363505) (lf 882802293920530452) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3557007381) (lf 1008892084880957468) (lf 3557007381) (lf 3557007381)) (node (lf 105015777091735) (lf 7379481348182792060968) (lf 105015777091735) (lf 105015777091735)) (node (lf 794713) (lf 138004548419692) (lf 794713) (lf 794713)) (node (lf 1112522164304265398) (lf 140749300858916) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 125906229469349) (lf 963869282075697204) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523358271) (lf 9297969756748374245422) (lf 8523358271) (lf 8523358271)) (node (lf 7852564517) (lf 140754334695542) (lf 7852564517) (lf 7852564517)) (node (lf 3416479) (lf 130854233178222) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 1153051260267364422) (lf 2483200005)) (node (lf 97318390292621) (lf 1144046255204073539) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614601) (lf 1080987063388209216) (lf 114912455614601) (lf 114912455614601)) (node (lf 16980484325) (lf 1153011673955860492) (lf 16980484325) (lf 16980484325))) (node (node (lf 24740957921293) (lf 3539325) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282405043) (lf 1144046255204073488) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 1130493676355878932) (lf 16309215443) (lf 16309215443)) (node (lf 9445818463007429755056) (lf 828752501456273430) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14429642899) (lf 1080956280485314600) (lf 14429642899) (lf 14429642899)) (node (lf 101717040857256) (lf 8855337967672552390696) (lf 101717040857256) (lf 101717040857256)) (node (lf 2048210) (lf 135252279214107) (lf 2048210) (lf 2048210)) (node (lf 2056427) (lf 9002893903664964468772) (lf 2056427) (lf 2056427))) (node (node (lf 88859811120685952352403462) (lf 1008913531129298998) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 565315) (lf 8855337970971087274030) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 7969741112153366380552) (lf 7047274567) (lf 7047274567)) (node (lf 3244303) (lf 140751985311832) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 9076861052532334362712) (lf 4764803079)) (node (lf 8707709976289488486540) (lf 963862685005709328) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8560226109437932765320) (lf 9298167937122211463254) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140203907735787) (lf 7305649321597894688782) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1215980696489771014) (lf 98966985670672) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 101716973740181) (lf 7895990175650529263644) (lf 101716973740181) (lf 101716973740181)) (node (lf 134154915709076) (lf 1130494776941264932) (lf 134154915709076) (lf 134154915709076)) (node (lf 68727329300533) (lf 7674737329858134196246) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1286173) (lf 1080958479508570156) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 9297942734051098345516) (lf 1564861) (lf 1564861)) (node (lf 17248821457) (lf 1130517868967493702) (lf 17248821457) (lf 17248821457)) (node (lf 14093884496544902529118) (lf 1153035864822644772) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 57727112241189) (lf 131948912074816) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490495621) (lf 9297978767246163886132) (lf 13490495621) (lf 13490495621)) (node (lf 16577781927) (lf 1098979473275912200) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 1107994372333289542) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3228009) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221931) (lf 98960341893136) (lf 131403519221931) (lf 131403519221931)) (node (lf 16040730767) (lf 1130493675550572552) (lf 16040730767) (lf 16040730767)) (node (lf 1974385) (lf 9076861011850404134926) (lf 1974385) (lf 1974385))) (node (node (lf 1225023080250851340) (lf 756694358065217564) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9002857884217955877012) (lf 963856087936139292) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 1130517866820010022) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798679) (lf 7674593222366639472676) (lf 7986798679) (lf 7986798679))) (node (node (lf 319523) (lf 1008901980485607470) (lf 319523) (lf 319523)) (node (lf 4094074925) (lf 8855337969871575646252) (lf 4094074925) (lf 4094074925)) (node (lf 1892515) (lf 1130537661385048152) (lf 1892515) (lf 1892515)) (node (lf 141304224686305) (lf 1098975077242667046) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 128105521160357) (lf 1135017068199903304) (lf 128105521160357) (lf 128105521160357)) (node (lf 15503777927) (lf 8855446060660679245876) (lf 15503777927) (lf 15503777927)) (node (lf 132506789159081) (lf 8560226073697495678984) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391789) (lf 140753461772398) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 90117) (lf 3375413) (lf 7969885260326791331908) (lf 90117)) (node (lf 6789194545579406164104) (lf 1144024264971190339) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 48933166964805) (lf 9372080995515052818484) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080992019110232232) (lf 8707836055084459556872) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1140924421) (lf 3162479) (lf 1140924421) (lf 1140924421)) (node (lf 131403519221903) (lf 1135006070465789968) (lf 131403519221903) (lf 131403519221903)) (node (lf 130855843971214) (lf 1130511267736879112) (lf 130855843971214) (lf 130855843971214)) (node (lf 1657386792662171752) (lf 828752501322055700) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10134659219) (lf 819744752848519196) (lf 10134659219) (lf 10134659219)) (node (lf 65425170161703) (lf 8855337961075482624028) (lf 65425170161703) (lf 65425170161703)) (node (lf 1108004270019068054) (lf 1130537658029604902) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 69826975031351) (lf 1153012775078117412) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1400995) (lf 1135014320159031342) (lf 1400995) (lf 1400995)) (node (lf 8389107741) (lf 9298122878036193493036) (lf 8389107741) (lf 8389107741)) (node (lf 1990819) (lf 1130537662458789992) (lf 1990819) (lf 1990819)) (node (lf 141304291786976) (lf 7969930279830390702118) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 1335435) (lf 3522881) (lf 8560226107782356140102) (lf 1335435)) (node (lf 1417261) (lf 1135030259721961507) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 9371954895824997842998) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177963) (lf 6125057699778824273932) (lf 16175177963) (lf 16175177963))) (node (node (lf 5033271307) (lf 3449251) (lf 5033271307) (lf 5033271307)) (node (lf 1080961229026328744) (lf 1008916274136809488) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16174948553) (lf 101164466003980) (lf 16174948553) (lf 16174948553)) (node (lf 141303419347121) (lf 140749300727828) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 99516339626117) (lf 1134992876326379548) (lf 99516339626117) (lf 99516339626117)) (node (lf 100617327796375) (lf 9297969753449839362088) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272265) (lf 17181311003) (lf 15101272265) (lf 15101272265)) (node (lf 7986815065) (lf 1044936279626416164) (lf 7986815065) (lf 7986815065))) (node (node (lf 8412526040113757855906) (lf 1135006073083625524) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564855) (lf 8264961095818015064110) (lf 1564855) (lf 1564855)) (node (lf 15638241445) (lf 792714907404632072) (lf 15638241445) (lf 15638241445)) (node (lf 3383707) (lf 936856486444400708) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 3178833) (lf 8707908152260916215888) (lf 11074084997)) (node (lf 103915728511141) (lf 774704900767711248) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035269) (lf 1144052852273938496) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826572574827) (lf 140749300662284) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10537246859) (lf 3473791) (lf 10537246859) (lf 10537246859)) (node (lf 8929043885775664726162) (lf 9371702679952213475356) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443400389) (lf 138001058529300) (lf 16443400389) (lf 16443400389)) (node (lf 16443662547) (lf 8781388851895389683734) (lf 16443662547) (lf 16443662547))) (node (node (lf 1543675913) (lf 783720904101576748) (lf 1543675913) (lf 1543675913)) (node (lf 516157) (lf 9371909852132142661672) (lf 516157) (lf 516157)) (node (lf 8523620447) (lf 1130512371275055172) (lf 8523620447) (lf 8523620447)) (node (lf 114852565098911132447113276) (lf 8560181053094384680996) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 127005875314855) (lf 1144014369366499382) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630403) (lf 9298122879135705120814) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 936845488643768328) (lf 7986798663) (lf 7986798663)) (node (lf 3391763) (lf 1099009162774216814) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4764917767) (lf 3490145) (lf 9076861061328427384936) (lf 4764917767)) (node (lf 61026049810471) (lf 1008900880973791248) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906513093) (lf 9298240000213807661152) (lf 15906513093) (lf 15906513093)) (node (lf 17114734831) (lf 9002749776382260445198) (lf 17114734831) (lf 17114734831))) (node (node (lf 1171595) (lf 109962102112272) (lf 1171595) (lf 1171595)) (node (lf 134702859493557) (lf 7379508363183486566428) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426780905495) (lf 1130517866685792292) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461493) (lf 9076770944255903072278) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12684861589) (lf 1144021519279570988) (lf 12684861589) (lf 12684861589)) (node (lf 1564843) (lf 8855247897879028072492) (lf 1564843) (lf 1564843)) (node (lf 827427) (lf 1130537660177088582) (lf 827427) (lf 827427)) (node (lf 141304358953151) (lf 1153040262869221412) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 101716168335525) (lf 139646432968739) (lf 101716168335525) (lf 101716168335525)) (node (lf 12027736550504451858498) (lf 1080962874132135988) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047258185) (lf 7969876220142187741192) (lf 7047258185) (lf 7047258185)) (node (lf 3309861) (lf 140751448506448) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155659) (lf 3408183) (lf 8560226106682844512324) (lf 155659)) (node (lf 8560118009301034123400) (lf 1008923970718318659) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729796874311) (lf 1080963973643763766) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960235) (lf 9076842994153359736840) (lf 16040960235) (lf 16040960235))) (node (node (lf 40134926016521) (lf 3309935) (lf 40134926016521) (lf 40134926016521)) (node (lf 131403384938639) (lf 963870381587218448) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750363153) (lf 1130531058946473992) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192107241) (lf 7969732111551181389844) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161207443) (lf 107212853215260) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 8855401011470265925660) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348809) (lf 12349472891) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310323415) (lf 936845490522816548) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 29140078338053) (lf 819754099167117364) (lf 29140078338053) (lf 29140078338053)) (node (lf 12684992669) (lf 9371954890327439704108) (lf 12684992669) (lf 12684992669)) (node (lf 7852597349) (lf 1130538762238869612) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 9076861025044543668262) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3227973) (lf 8560262136579375169606) (lf 872488965)) (node (lf 59926403915789) (lf 1144037459110920227) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485877768) (lf 1080973869248479296) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726061) (lf 7305649320498383061004) (lf 15906726061) (lf 15906726061))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 1080981565829988368) (lf 1466419) (lf 1466419)) (node (lf 16175079633) (lf 140754333827084) (lf 16175079633) (lf 16175079633)) (node (lf 132506789224625) (lf 1153035863748902932) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 810733704834072708) (lf 783718705078321192) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7010591510958326464662) (lf 9297978760649094119464) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761931) (lf 138001998348358) (lf 761931) (lf 761931)) (node (lf 206715971502168) (lf 1107986674409717796) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 1368103) (lf 1144013269854871604) (lf 1368103) (lf 1368103)) (node (lf 2089151) (lf 963865983540789294) (lf 2089151) (lf 2089151)) (node (lf 16443547845) (lf 1153003977105915912) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 972886382975057990) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3408215) (lf 9076861048134287851600) (lf 13221601413)) (node (lf 130304812916909) (lf 900805692213133328) (lf 130304812916909) (lf 130304812916909)) (node (lf 128106595131529) (lf 9371909869724328706120) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826438291503) (lf 1153055654421626892) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11610988677) (lf 89620666875920) (lf 11610988677) (lf 11610988677)) (node (lf 64324987412501) (lf 8264916049926136627228) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564237461) (lf 1130533258775068692) (lf 14564237461) (lf 14564237461)) (node (lf 16309182643) (lf 101166882144278) (lf 16309182643) (lf 16309182643))) (node (node (lf 153933104447496) (lf 94562496806956) (lf 153933104447496) (lf 153933104447496)) (node (lf 1007677) (lf 9298239969427482083368) (lf 1007677) (lf 1007677)) (node (lf 1585320401457348696) (lf 1130533261996294212) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1153060609606975724) (lf 1153030367264423972) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6715398561535624495238) (lf 117658683621440) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1459205866317692932) (lf 9371954891426951331886) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16577798375) (lf 1107982274484158472) (lf 16577798375) (lf 16577798375)) (node (lf 3408153) (lf 140753998577782) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208302727) (lf 3195235) (lf 9076897092324469669996) (lf 11208302727)) (node (lf 11142112669538808283150) (lf 95661806960656) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15839396036) (lf 137997836312584) (lf 15839396036) (lf 15839396036)) (node (lf 140203773485231) (lf 972874286065451022) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11745222791) (lf 123151745310736) (lf 11745222791) (lf 11745222791)) (node (lf 103915996881045) (lf 9297969746852769595420) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511405016791359471638) (lf 1130537657895387172) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023543) (lf 1153052356557783062) (lf 2023543) (lf 2023543))) (node (node (lf 1564823) (lf 95662008434734) (lf 1564823) (lf 1564823)) (node (lf 2056363) (lf 7379517379178834346028) (lf 2056363) (lf 2056363)) (node (lf 1925349) (lf 1130531063778312272) (lf 1925349) (lf 1925349)) (node (lf 9445881521099734106302) (lf 9076861023945032040484) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 101716168335497) (lf 963880282359513160) (lf 101716168335497) (lf 101716168335497)) (node (lf 12027736550504384708614) (lf 8855337974269622157364) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129453998121) (lf 7674737322161552801800) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227943) (lf 140751985377368) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 8560262135479863541828) (lf 1204357)) (node (lf 7181017131) (lf 1135024764781297750) (lf 7181017131) (lf 7181017131)) (node (lf 57729259986953) (lf 8265042165009354391606) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 1153051256106614792) (lf 1941613) (lf 1941613))) (node (node (lf 110512261111941) (lf 3441009) (lf 110512261111941) (lf 110512261111941)) (node (lf 8781505959783715651726) (lf 1144014369366392848) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1513262256791027728) (lf 1130538755527983112) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 132507192074449) (lf 1153011674492731412) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1946329107) (lf 963859940924637212) (lf 1946329107) (lf 1946329107)) (node (lf 101717107957911) (lf 9372080982320913285148) (lf 101717107957911) (lf 101717107957911)) (node (lf 729175) (lf 138002669371472) (lf 729175) (lf 729175)) (node (lf 1144050111280365782) (lf 1071953479344177188) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 88255274414891845003001860) (lf 900818892459933748) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 7896017207143898185774) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 140754334629998) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 118759605272664) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 9076843028238220197958) (lf 1409392645)) (node (lf 11068532865973856059404) (lf 1135039058432458864) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 110514274869385) (lf 1080981565829988416) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980517101) (lf 8781388846397831544844) (lf 16980517101) (lf 16980517101))) (node (node (lf 15944059559947) (lf 3441021) (lf 15944059559947) (lf 15944059559947)) (node (lf 3691405331) (lf 1135030259721961488) (lf 3691405331) (lf 3691405331)) (node (lf 1761491) (lf 138001058480142) (lf 1761491) (lf 1761491)) (node (lf 8892402629997261095088) (lf 1153056754470141972) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5838921751) (lf 900812289283219496) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 1144006672785080360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778267) (lf 138004548485228) (lf 778267) (lf 778267)) (node (lf 2072827) (lf 7969876235535350530084) (lf 2072827) (lf 2072827))) (node (node (lf 88859811120685952419553314) (lf 900819985864613942) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 175926223028284) (lf 1144009971319963694) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892455) (lf 1153011673687425032) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 140751448440912) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 8707908156658962727000) (lf 1006706695)) (node (lf 6936768500368374268044) (lf 1144000075715018768) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107668906121) (lf 9372026963314640552008) (lf 128107668906121) (lf 128107668906121)) (node (lf 13503584177088541573166) (lf 792723703900438542) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 25839664226315) (lf 94568939094032) (lf 25839664226315) (lf 25839664226315)) (node (lf 11363716799950764785684) (lf 6641611578635998052380) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 118761350267028) (lf 1130531059885998102) (lf 118761350267028) (lf 118761350267028)) (node (lf 68727329415221) (lf 140749300744214) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 237595) (lf 1008900885470511148) (lf 237595) (lf 237595)) (node (lf 1007679) (lf 7379481350381815316524) (lf 1007679) (lf 1007679)) (node (lf 141302345441489) (lf 140750642249755) (lf 141302345441489) (lf 141302345441489)) (node (lf 1139548161054703804) (lf 8781587017975575740452) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8486322024707295297670) (lf 123151745310784) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646789) (lf 7379517383576880857140) (lf 1646789) (lf 1646789)) (node (lf 16040911047) (lf 936849886690279432) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 140750643200068) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 1153056760509939822) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 1080959575597105168) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 129756332327052) (lf 1130481580922486792) (lf 129756332327052) (lf 129756332327052)) (node (lf 16040911023) (lf 1098979473678565390) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361898505) (lf 138546787147792) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857885867424759972) (lf 7896026204447548293148) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 138001058676774) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 828753601907441700) (lf 8523800679) (lf 8523800679))) (node (node (lf 1835164) (lf 963865988708352046) (lf 1835164) (lf 1835164)) (node (lf 4362575917) (lf 1008900880973955116) (lf 4362575917) (lf 4362575917)) (node (lf 1925351) (lf 140754334384208) (lf 1925351) (lf 1925351)) (node (lf 141304359002353) (lf 1153056755543883812) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 97318121808009) (lf 1008916274136809539) (lf 97318121808009) (lf 97318121808009)) (node (lf 127008023060679) (lf 8855401024664405458996) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789388489) (lf 9076689871766028861448) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424553) (lf 1108015263054217324) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 1153049061109858372) (lf 1204359)) (node (lf 15772000427) (lf 1080987063388209187) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745221) (lf 8265105215404137693238) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930605) (lf 6051198665889813790732) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 900812293645844612) (lf 3252619) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 132503030849709) (lf 131948912050192) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712329) (lf 1130493675819008012) (lf 1712329) (lf 1712329)) (node (lf 132507191877809) (lf 891809493175287828) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182836931262867980292) (lf 1008913529384468508) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802505339063) (lf 8264925063722461151272) (lf 135802505339063) (lf 135802505339063)) (node (lf 729161) (lf 138004682637422) (lf 729161) (lf 729161)) (node (lf 1144050110474928310) (lf 882806693040783396) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 99517413499013) (lf 1008905283517022260) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309039) (lf 9371756733043346669614) (lf 4228309039) (lf 4228309039)) (node (lf 6778560549) (lf 1152998479547695112) (lf 6778560549) (lf 6778560549)) (node (lf 3449251) (lf 134152768061556) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 1153056757825585222) (lf 4630683653)) (node (lf 130304007577771) (lf 1144052854756982908) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906183) (lf 1135030259721961536) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906676909) (lf 1153012773467504652) (lf 15906676909) (lf 15906676909))) (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 1144052852273938448) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1130494775867523092) (lf 14430134419) (lf 14430134419)) (node (lf 1990771) (lf 7231862349700968775702) (lf 1990771) (lf 1990771))) (node (node (lf 12282159239) (lf 1134999476013858856) (lf 12282159239) (lf 12282159239)) (node (lf 12416630964) (lf 9298059825442386935848) (lf 12416630964) (lf 12416630964)) (node (lf 8389402717) (lf 138005219573878) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 9076680879959936892964) (lf 2072701) (lf 2072701))) (node (node (lf 100617059377319) (lf 1080963977066709046) (lf 100617059377319) (lf 100617059377319)) (node (lf 581699) (lf 9298059828740921819182) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 1153012773199069192) (lf 7047274535) (lf 7047274535)) (node (lf 3408145) (lf 140753059053672) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1543626759) (lf 3375457) (lf 1153051261475323992) (lf 1543626759)) (node (lf 8707709974640019669132) (lf 1134999473395925008) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262138234951729288) (lf 9371954913417183887446) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175194347) (lf 7674584203072756809742) (lf 16175194347) (lf 16175194347))) (node (node (lf 9961448974183116652550) (lf 100066497314832) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702591025331) (lf 8855220867485170778140) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761367) (lf 138000521789476) (lf 1761367) (lf 1761367)) (node (lf 16980549875) (lf 1153030366324899862) (lf 16980549875) (lf 16980549875))) (node (node (lf 10478020865789331144716) (lf 1135001675037114412) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548467) (lf 9371729710346070769708) (lf 1548467) (lf 1548467)) (node (lf 140752589619408) (lf 1130522267014070342) (lf 140752589619408) (lf 140752589619408)) (node (lf 14093884496544902529086) (lf 8560262117887677497380) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 57727112241161) (lf 131954482479168) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907571875973) (lf 9371765743541136310324) (lf 125907571875973) (lf 125907571875973)) (node (lf 15503777959) (lf 1107986672530669576) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 140750777417798) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015240155303) (lf 900818886352863248) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040648847) (lf 1130494775062216712) (lf 16040648847) (lf 16040648847)) (node (lf 62129856946281) (lf 6051207677487115059220) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1225023080250851336) (lf 774708756574732316) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9002857885867424645268) (lf 1008892084880932892) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164759) (lf 1130522264866586662) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986667575) (lf 7969741127546529169444) (lf 7986667575) (lf 7986667575))) (node (node (lf 352291) (lf 1008913530592428078) (lf 352291) (lf 352291)) (node (lf 4094074909) (lf 9298059827641410191404) (lf 4094074909) (lf 4094074909)) (node (lf 1990891) (lf 1130538760896692312) (lf 1990891) (lf 1990891)) (node (lf 1157564759124345056) (lf 140749300875302) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 101716705222793) (lf 1135017065582231619) (lf 101716705222793) (lf 101716705222793)) (node (lf 127008023044231) (lf 9298167918430513791028) (lf 127008023044231) (lf 127008023044231)) (node (lf 1080992019110461640) (lf 8707800026287440527368) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457325) (lf 1108019661100728436) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 8560181070686570725444) (lf 155653)) (node (lf 8560118009301034123428) (lf 1144024269602144328) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729259987013) (lf 900819985864589366) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992018976014504) (lf 8781623031379431981064) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 2751537157) (lf 3211631) (lf 2751537157) (lf 2751537157)) (node (lf 96218744414351) (lf 1144013269854748688) (lf 96218744414351) (lf 96218744414351)) (node (lf 15973531790) (lf 1130512367248523272) (lf 15973531790) (lf 15973531790)) (node (lf 1657386792662171728) (lf 7231862348601457147924) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12013707411) (lf 819740898585133084) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 9298059818845317169180) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108004270018969750) (lf 1130538757541249062) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 140204310421719) (lf 101166882258980) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1466531) (lf 1144009973803499566) (lf 1466531) (lf 1466531)) (node (lf 12685058221) (lf 9371909854331165917228) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 1130538761970434152) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304157569248) (lf 9002947947960004640806) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 1335443) (lf 3547567) (lf 8707800060372300988486) (lf 1335443)) (node (lf 24741897609229) (lf 1135030262339436640) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874249) (lf 9372080996614564446262) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057873069) (lf 792723703766220812) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2885804043) (lf 3506553) (lf 2885804043) (lf 2885804043)) (node (lf 131953275027628) (lf 1080973869248479248) (lf 131953275027628) (lf 131953275027628)) (node (lf 16175079633) (lf 138001058463756) (lf 16175079633) (lf 16175079633)) (node (lf 132507057660081) (lf 972878684514615316) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10537312389) (lf 1144003926019784732) (lf 10537312389) (lf 10537312389)) (node (lf 135801968418967) (lf 7379517376979811090472) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159866687688) (lf 17181311099) (lf 123159866687688) (lf 123159866687688)) (node (lf 7852597337) (lf 1062950678135930916) (lf 7852597337) (lf 7852597337))) (node (node (lf 8412490009117514285188) (lf 1135006070465912884) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325175) (lf 9297978763947629002798) (lf 17114325175) (lf 17114325175)) (node (lf 16443613413) (lf 7969660047360073564168) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 972885283463430212) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3211601) (lf 9003056057440805912656) (lf 13221568645)) (node (lf 97318390243469) (lf 783712100156669968) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455598217) (lf 8265105225299742343240) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856929839) (lf 140749837533196) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11610988683) (lf 3506559) (lf 11610988683) (lf 11610988683)) (node (lf 1482805) (lf 774704902110019612) (lf 1482805) (lf 1482805)) (node (lf 14161584277) (lf 1130512368053829652) (lf 14161584277) (lf 14161584277)) (node (lf 16443662515) (lf 9002749780780306956310) (lf 16443662515) (lf 16443662515))) (node (node (lf 5972877333) (lf 810742501865848876) (lf 5972877333) (lf 5972877333)) (node (lf 499763) (lf 8855446054063609479208) (lf 499763) (lf 499763)) (node (lf 8523604055) (lf 1130517868833275972) (lf 8523604055) (lf 8523604055)) (node (lf 141304224719085) (lf 8781541981979301953572) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 100617059360903) (lf 109962102112320) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 9371909855430677545006) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 972874285662797832) (lf 7986798631) (lf 7986798631)) (node (lf 3277077) (lf 1108016362028974190) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 1153051262549065832) (lf 4765048839)) (node (lf 34637770711055) (lf 1080958476085461008) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027366541) (lf 9372026976508780085344) (lf 14027366541) (lf 14027366541)) (node (lf 140203907735727) (lf 9076536752677232869390) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11745222795) (lf 117658683621392) (lf 11745222795) (lf 11745222795)) (node (lf 101716973625493) (lf 7896017197248293535772) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 1130531060825522212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549813) (lf 1153040261929697302) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684861581) (lf 810743601377476654) (lf 12684861581) (lf 12684861581)) (node (lf 2056383) (lf 9297969755648862617644) (lf 2056383) (lf 2056383)) (node (lf 876647) (lf 1130538759688732742) (lf 876647) (lf 876647)) (node (lf 141304358887615) (lf 8707908128071660404772) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 101716705222823) (lf 139648916504640) (lf 101716705222823) (lf 101716705222823)) (node (lf 12027664485213765386246) (lf 1135006070465888308) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047258153) (lf 8560172030501967134728) (lf 7047258153) (lf 7047258153)) (node (lf 3326245) (lf 1044953873154637912) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 8707800059272789360708) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1080981565829988387) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 1135007169977516086) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726059) (lf 1153049057083326472) (lf 15906726059) (lf 15906726059))) (node (node (lf 4899282953) (lf 3342703) (lf 4899282953) (lf 4899282953)) (node (lf 7010555477762724118670) (lf 1008906378532012048) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843385361) (lf 1130533257969762312) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419363565) (lf 8560027921910960783380) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14161436819) (lf 900809546141335580) (lf 14161436819) (lf 14161436819)) (node (lf 11437512780695877238806) (lf 9298122869240100470812) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510288983) (lf 16845832368) (lf 6510288983) (lf 6510288983)) (node (lf 140204310323383) (lf 972874287541846052) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 55528894341157) (lf 98966985769012) (lf 55528894341157) (lf 55528894341157)) (node (lf 16980091053) (lf 6715425586424339398702) (lf 16980091053) (lf 16980091053)) (node (lf 7047258181) (lf 140754334613612) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 1153051258119880742) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 8707836089169320017990) (lf 1409359877)) (node (lf 11068316684945203691532) (lf 1144037461594194016) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 99135754527527676485861384) (lf 1135017065582231616) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 139104396091621) (lf 7674584201973245181964) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476787339) (lf 3375485) (lf 11476787339) (lf 11476787339)) (node (lf 3691421747) (lf 1135024762163740688) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353737) (lf 1130493675953225742) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419117745) (lf 8560262109091584475156) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1237015) (lf 92369916002344) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 900812289283194920) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007709) (lf 138002669437008) (lf 1007709) (lf 1007709)) (node (lf 2056315) (lf 140749837729828) (lf 2056315) (lf 2056315))) (node (node (lf 30239724216359) (lf 100066497396790) (lf 30239724216359) (lf 30239724216359)) (node (lf 175926223028284) (lf 1008901980485582894) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443547813) (lf 792723703497785352) (lf 16443547813) (lf 16443547813)) (node (lf 3358987) (lf 140750777352262) (lf 3358987) (lf 3358987)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 1153051260938453072) (lf 11074183301)) (node (lf 130304007577741) (lf 963856087935844368) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107668971721) (lf 9298167929425630068808) (lf 128107668971721) (lf 128107668971721)) (node (lf 13503584177088541573222) (lf 6051198666989325418510) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 11611119757) (lf 85766403489808) (lf 11611119757) (lf 11611119757)) (node (lf 64324987297813) (lf 8855211860285916020764) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443449493) (lf 140754333892628) (lf 16443449493) (lf 16443449493)) (node (lf 9224480056519836713138) (lf 936845489583292438) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 153937533648916) (lf 107213926957100) (lf 153937533648916) (lf 153937533648916)) (node (lf 516147) (lf 9372080988917983051816) (lf 516147) (lf 516147)) (node (lf 1585320401457348688) (lf 1130534361507938372) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445872513900345131196) (lf 7969930278730879074340) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8486322024707362447522) (lf 117653516083264) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11953940559313576148996) (lf 9372026949020989390894) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257863) (lf 140749300629512) (lf 15638257863) (lf 15638257863)) (node (lf 3424537) (lf 936856486981271620) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3228003) (lf 1153055660864077932) (lf 13355786375)) (node (lf 11142328850567594852390) (lf 900815587817930768) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 13960249484) (lf 137998775836694) (lf 13960249484) (lf 13960249484)) (node (lf 16040943791) (lf 140749300678670) (lf 16040943791) (lf 16040943791))) (node (node (lf 1433743) (lf 123158389325840) (lf 1433743) (lf 1433743)) (node (lf 134702859460757) (lf 9371756723147742019612) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748167) (lf 1130538757407031332) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800691) (lf 1153055655092715542) (lf 8523800691) (lf 8523800691))) (node (node (lf 1564815) (lf 107214061174830) (lf 1564815) (lf 1564815)) (node (lf 1126004373065187498) (lf 8264961094718503436332) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1990885) (lf 1130533262801600592) (lf 1990885) (lf 1990885)) (node (lf 1153061709118619838) (lf 1153051257985663012) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 128105521160359) (lf 963880277192015939) (lf 128105521160359) (lf 128105521160359)) (node (lf 14430052551) (lf 9298059832039456702516) (lf 14430052551) (lf 14430052551)) (node (lf 7047028777) (lf 7969885227341442498568) (lf 7047028777) (lf 7047028777)) (node (lf 3260711) (lf 1099005864776204392) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 8707836088069808390212) (lf 1335429)) (node (lf 7181033515) (lf 1135024762163740739) (lf 7181033515) (lf 7181033515)) (node (lf 48933703852101) (lf 8855337975369133785142) (lf 48933703852101) (lf 48933703852101)) (node (lf 68727060930667) (lf 1153055654153191432) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 92368171745412) (lf 3457393) (lf 92368171745412) (lf 92368171745412)) (node (lf 8781505959783715618958) (lf 109955995140112) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1513271052884049936) (lf 140746615382024) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 132507192074417) (lf 792724803814735892) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3556941843) (lf 963856087936163868) (lf 3556941843) (lf 3556941843)) (node (lf 135802102669491) (lf 9297933724652820332584) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288969) (lf 138003206242392) (lf 6510288969) (lf 6510288969)) (node (lf 1144050111280365750) (lf 1098975077108449316) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 99517413531813) (lf 900818886352986164) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592311) (lf 8264952088618760306734) (lf 4362592311) (lf 4362592311)) (node (lf 7315693605) (lf 1130538762775740532) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 127555698294888) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 1153049061244076102) (lf 2483134469)) (node (lf 11068532865973856010252) (lf 1135039055815114819) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119311039013063) (lf 1135024762163740736) (lf 119311039013063) (lf 119311039013063)) (node (lf 139104396091565) (lf 9002749775282748817420) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 24740152582155) (lf 3473789) (lf 24740152582155) (lf 24740152582155)) (node (lf 7717969971) (lf 1144037459110920208) (lf 7717969971) (lf 7717969971)) (node (lf 1990867) (lf 1130531059349127182) (lf 1990867) (lf 1990867)) (node (lf 9445818464107209818288) (lf 6125057705276382412822) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10256777044238822162438) (lf 1008898686447255592) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653868811560468630) (lf 7896107275837910876200) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608356753915930) (lf 138004682702958) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089211) (lf 8560172045895129923620) (lf 2089211) (lf 2089211))) (node (node (lf 88859811084653856798556166) (lf 1008906383028650038) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 21475369022) (lf 7896107279136445759534) (lf 21475369022) (lf 21475369022)) (node (lf 7449944167) (lf 792724803009429512) (lf 7449944167) (lf 7449944167)) (node (lf 3162383) (lf 1044953872617767000) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 9076843038133824847960) (lf 1543577607)) (node (lf 8707709976289488486564) (lf 92363272028176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560262142083443769540) (lf 9372081006510169096264) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13503584177088541540398) (lf 828752500919402510) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 25839664226311) (lf 95668450738192) (lf 25839664226311) (lf 25839664226311)) (node (lf 11363716799950764670996) (lf 783712101364776988) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 134154915823764) (lf 140747554906134) (lf 134154915823764) (lf 134154915823764)) (node (lf 8389566565) (lf 140749837615126) (lf 8389566565) (lf 8389566565))) (node (node (lf 221203) (lf 1008900880973979692) (lf 221203) (lf 221203)) (node (lf 417835) (lf 7895990184446622285868) (lf 417835) (lf 417835)) (node (lf 15101272273) (lf 140750642700356) (lf 15101272273) (lf 15101272273)) (node (lf 2089087) (lf 9002947946860493013028) (lf 2089087) (lf 2089087))) (node (node (lf 1384489) (lf 123158389325888) (lf 1384489) (lf 1384489)) (node (lf 15369576645) (lf 8264961099116549947444) (lf 15369576645) (lf 15369576645)) (node (lf 16040911015) (lf 972878683709308936) (lf 16040911015) (lf 16040911015)) (node (lf 3440925) (lf 936857586492899398) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 11208417415) (lf 11208417415)) (node (lf 97318524510375) (lf 1135002771930857488) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040730823) (lf 1130484879457419272) (lf 16040730823) (lf 16040730823)) (node (lf 17114718383) (lf 1107986672933322766) (lf 17114718383) (lf 17114718383))) (node (node (lf 44531361882121) (lf 139648916504592) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857885867424759956) (lf 9371765730346996776988) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415255) (lf 1130511269750145062) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800663) (lf 7231871364596804927524) (lf 8523800663) (lf 8523800663))) (node (node (lf 1335331) (lf 963865983540813870) (lf 1335331) (lf 1335331)) (node (lf 4362575901) (lf 1144008871808335916) (lf 4362575901) (lf 4362575901)) (node (lf 1990887) (lf 1130531064315183192) (lf 1990887) (lf 1990887)) (node (lf 141304359002337) (lf 101166882275366) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 128104984289445) (lf 1008916280780783688) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503909063) (lf 9298122882434240004148) (lf 15503909063) (lf 15503909063)) (node (lf 132506789388457) (lf 1153030365385375752) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457321) (lf 140753327554668) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 9076861041537218084932) (lf 1335431)) (node (lf 11745452171) (lf 1080987066810892384) (lf 11745452171) (lf 11745452171)) (node (lf 48933166948361) (lf 9298122883533751631926) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792429613) (lf 792714907673067532) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 109962438189190) (lf 3375481) (lf 109962438189190) (lf 109962438189190)) (node (lf 132503030849705) (lf 138546787123216) (lf 132503030849705) (lf 132503030849705)) (node (lf 1843409) (lf 1130494775330652172) (lf 1843409) (lf 1843409)) (node (lf 141303419347177) (lf 936845489449074708) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 99516339626131) (lf 1080953531236483100) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107859607) (lf 9297942731852075089960) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272279) (lf 134152230699035) (lf 15101272279) (lf 15101272279)) (node (lf 9372058511608756486326) (lf 891813892295540772) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 125906229502117) (lf 1008905279020490804) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341879) (lf 819750793988456494) (lf 8523341879) (lf 8523341879)) (node (lf 15906709733) (lf 792711608869699592) (lf 15906709733) (lf 15906709733)) (node (lf 3482023) (lf 135252279689334) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 8560262142076933308496) (lf 4630814725)) (node (lf 95119232770189) (lf 1144052852273938499) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502125705) (lf 1144037459110920256) (lf 119310502125705) (lf 119310502125705)) (node (lf 16980484269) (lf 972874285931233292) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887580933094851559428) (lf 3383707) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16308936883) (lf 756690503600504860) (lf 16308936883) (lf 16308936883)) (node (lf 14564352197) (lf 96766955577364) (lf 14564352197) (lf 14564352197)) (node (lf 7986913395) (lf 7305649325995941199894) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429642887) (lf 1144006672784883747) (lf 14429642887) (lf 14429642887)) (node (lf 101717040857256) (lf 9371846801737359360040) (lf 101717040857256) (lf 101717040857256)) (node (lf 6510321693) (lf 17181376539) (lf 6510321693) (lf 6510321693)) (node (lf 14020088513050675347516) (lf 1153029267752779812) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 96218610196615) (lf 1135007172595253302) (lf 96218610196615) (lf 96218610196615)) (node (lf 614467) (lf 9371846805035894243374) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 101166882029576) (lf 7986864231) (lf 7986864231)) (node (lf 3457297) (lf 1099008063262589036) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617368583) (lf 3408225) (lf 9076897081329353392216) (lf 2617368583)) (node (lf 8707709976289488437388) (lf 1144006672784883728) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8560262142083443769480) (lf 9298239994716249522262) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 140203907735783) (lf 7969732108252646506510) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1215997189231337482) (lf 10939269136) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 99517816152213) (lf 9297942725255005323292) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254343) (lf 138001058660388) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576181) (lf 7969930271034297679894) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478164998020038606868) (lf 1135014320024813612) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548459) (lf 810742495222071340) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 1130531063107223622) (lf 843877) (lf 843877)) (node (lf 14093884496544902398014) (lf 8707836070477622345764) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57727112224777) (lf 138549404860480) (lf 57727112224777) (lf 57727112224777)) (node (lf 1876165) (lf 900818886352961588) (lf 1876165) (lf 1876165)) (node (lf 9076870068535266164902) (lf 140749837500424) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178789) (lf 972891881070067792) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3342697) (lf 1122313) (lf 1122313)) (node (lf 97318524477583) (lf 963869282075574288) (lf 97318524477583) (lf 97318524477583)) (node (lf 15973613766) (lf 96766150270984) (lf 15973613766) (lf 15973613766)) (node (lf 62129856946257) (lf 792716007721582612) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1225023080250834952) (lf 783715955829489692) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1499191) (lf 1144000075715313692) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 1130531060959739942) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975260759) (lf 8560036937906308562980) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 417827) (lf 1080959575597277230) (lf 417827) (lf 417827)) (node (lf 8389107765) (lf 9371846803936382615596) (lf 8389107765) (lf 8389107765)) (node (lf 1925315) (lf 140754334449752) (lf 1925315) (lf 1925315)) (node (lf 141304291885296) (lf 1107986674543935526) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 128105521225897) (lf 1135017070347386952) (lf 128105521225897) (lf 128105521225897)) (node (lf 8486466154191170060422) (lf 9371954894725486215220) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461608) (lf 9076734907762302648328) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359023) (lf 140753864425588) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90119) (lf 3522869) (lf 1153030369411907652) (lf 90119)) (node (lf 8560081976655523119240) (lf 1008923970718318627) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 40136939708425) (lf 963870381587300406) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 9076770936559321677832) (lf 7449976939) (lf 7449976939))) (node (node (lf 2751602697) (lf 3244399) (lf 2751602697) (lf 2751602697)) (node (lf 131403384971431) (lf 100059853537296) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712209) (lf 1130517864806744072) (lf 1712209) (lf 1712209)) (node (lf 1657386792662138960) (lf 7305649324896429572116) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14161191059) (lf 89620667170844) (lf 14161191059) (lf 14161191059)) (node (lf 11437260579116744491030) (lf 9371846795140289593372) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1108003719927611542) (lf 140754334040102) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310421687) (lf 882802294994272292) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1351717) (lf 1144009971319988270) (lf 1351717) (lf 1351717)) (node (lf 12685058205) (lf 8855446056262632734764) (lf 12685058205) (lf 12685058205)) (node (lf 1876069) (lf 140754334580840) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 1153035864956862502) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 9076734941847163109446) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 1135030259721961539) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333745161) (lf 963880277192015936) (lf 57730333745161) (lf 57730333745161)) (node (lf 16980484331) (lf 828752500785184780) (lf 16980484331) (lf 16980484331))) (node (node (lf 80396297311661228071944203) (lf 3539321) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 131953275027624) (lf 1144024264971190288) (lf 131953275027624) (lf 131953275027624)) (node (lf 15101206729) (lf 1130512367516958732) (lf 15101206729) (lf 15101206729)) (node (lf 141303419314385) (lf 140749837598740) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12147990677) (lf 1144000075715338268) (lf 12147990677) (lf 12147990677)) (node (lf 105015642742935) (lf 7896026211044618059816) (lf 105015642742935) (lf 105015642742935)) (node (lf 778333) (lf 17181925552) (lf 778333) (lf 778333)) (node (lf 206716105818200) (lf 1071957877390688292) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 8412526037914533249156) (lf 1144013269854748707) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564847) (lf 9371765740242601426990) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 1153002877594271752) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 140750643134532) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3244369) (lf 9076843033735778336848) (lf 10000375941)) (node (lf 130304007577765) (lf 810733698323546128) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668906181) (lf 8855401035659521736776) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826572574767) (lf 1153030365653811212) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95118293049477) (lf 3539327) (lf 95118293049477) (lf 95118293049477)) (node (lf 29140480991253) (lf 7379472334386467536924) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443400341) (lf 1130522263658627092) (lf 16443400341) (lf 16443400341)) (node (lf 16577880275) (lf 9076536757075279380502) (lf 16577880275) (lf 16577880275))) (node (node (lf 5972877321) (lf 819749701120606252) (lf 5972877321) (lf 5972877321)) (node (lf 499755) (lf 9298167911833444024360) (lf 499755) (lf 499755)) (node (lf 1843297) (lf 1130522266879852612) (lf 1843297) (lf 1843297)) (node (lf 141304224719037) (lf 9002902910864219226148) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 127005875364007) (lf 109955995164736) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 8855446057362144362542) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 1044931879700856840) (lf 6912794663) (lf 6912794663)) (node (lf 3277079) (lf 140753461706862) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 1153056760107286632) (lf 9597689991)) (node (lf 61027123585063) (lf 810743593928343568) (lf 61027123585063) (lf 61027123585063)) (node (lf 15906513037) (lf 9372081019704308629600) (lf 15906513037) (lf 15906513037)) (node (lf 16175194287) (lf 1153011674090078222) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 117653516083216) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025317) (lf 8264952078723155656732) (lf 134702591025317) (lf 134702591025317)) (node (lf 103366625961301253300994070) (lf 1130533259848810532) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443547829) (lf 1153049058022850582) (lf 16443547829) (lf 16443547829))) (node (node (lf 103364630315148) (lf 819750800632234030) (lf 103364630315148) (lf 103364630315148)) (node (lf 1466539) (lf 9371756731943835041836) (lf 1466539) (lf 1466539)) (node (lf 106994141370981130044981282) (lf 140754334302278) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204310388927) (lf 9076843009546522525732) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 97318121824393) (lf 139646432993344) (lf 97318121824393) (lf 97318121824393)) (node (lf 12027736542807803314182) (lf 1144013269854847028) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7584161865) (lf 8707745983091911983112) (lf 7584161865) (lf 7584161865)) (node (lf 3162407) (lf 1098997068683182168) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 9002947964452679057476) (lf 1106053)) (node (lf 3154485291) (lf 1080981565829988419) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745223) (lf 1144014369366474806) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943787) (lf 9003074032256896827400) (lf 16040943787) (lf 16040943787))) (node (node (lf 79791760605864921497911300) (lf 3375473) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8781505959783715651750) (lf 1080963973643681808) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192721) (lf 1130534357481406472) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192107185) (lf 8781388850795878055956) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 945853788350218387) (lf 900805692213452828) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 11437512784544503480342) (lf 9371909845535072895004) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510288983) (lf 138001864065092) (lf 6510288983) (lf 6510288983)) (node (lf 140204310192311) (lf 1044931881579905060) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88255274414894044227608610) (lf 98960543318068) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16980091037) (lf 810743594733699118) (lf 16980091037) (lf 16980091037)) (node (lf 7047258149) (lf 1130537662861443182) (lf 7047258149) (lf 7047258149)) (node (lf 3227907) (lf 107764488994884) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 9076770970644182138950) (lf 2483101701)) (node (lf 11068532865973856059428) (lf 1144037459110920259) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 119310502125765) (lf 1144024264971190336) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175177957) (lf 7969732107153134878732) (lf 16175177957) (lf 16175177957))) (node (node (lf 93468018966667) (lf 3391869) (lf 93468018966667) (lf 93468018966667)) (node (lf 3557187603) (lf 1144031961552699408) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 1130494775464869902) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014928) (lf 1153049057888632852) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5838659603) (lf 107213658521640) (lf 5838659603) (lf 5838659603)) (node (lf 9076653869361651925142) (lf 1008898681950699560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761883) (lf 138003206307928) (lf 761883) (lf 761883)) (node (lf 1024123) (lf 7305793448880598712356) (lf 1024123) (lf 1024123))) (node (node (lf 30239724199943) (lf 100060054945846) (lf 30239724199943) (lf 30239724199943)) (node (lf 175926223028284) (lf 1080959575597252654) (lf 175926223028284) (lf 175926223028284)) (node (lf 15369543845) (lf 828752500516749320) (lf 15369543845) (lf 15369543845)) (node (lf 3178765) (lf 972891880533196880) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 1153055658985029712) (lf 13221798021)) (node (lf 103915460010125) (lf 1080949679992307728) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311039013001) (lf 9371954905720602493000) (lf 119311039013001) (lf 119311039013001)) (node (lf 110621361578709332567834670) (lf 6051207674188580175886) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 774704907278172292) (lf 107212852920336) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11363464594523139899412) (lf 9297933718055750565916) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 16443285653) (lf 138000521674774) (lf 16443285653) (lf 16443285653)) (node (lf 2007157) (lf 972874286602321942) (lf 2007157) (lf 2007157))) (node (node (lf 153937533648904) (lf 963864889196724268) (lf 153937533648904) (lf 153937533648904)) (node (lf 516139) (lf 6641611587432091074604) (lf 516139) (lf 516139)) (node (lf 1585320401457315920) (lf 1130537660042870852) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1153060609606975676) (lf 8560226089090658467876) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8486285992611741450374) (lf 117660831105088) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940559313576148996) (lf 9372080992216517935150) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257831) (lf 882806691161735176) (lf 15638257831) (lf 15638257831)) (node (lf 3490073) (lf 972885284000301124) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134610055) (lf 3260771) (lf 1153056760375722092) (lf 10134610055)) (node (lf 11142328842320922066958) (lf 963865983540641808) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15839395980) (lf 138004682096667) (lf 15839395980) (lf 15839395980)) (node (lf 17114718439) (lf 972878684111962126) (lf 17114718439) (lf 17114718439))) (node (node (lf 9346855575561) (lf 131952334995472) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322458773) (lf 819740898383806492) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748119) (lf 140754334023716) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986896983) (lf 1153056754604359702) (lf 7986896983) (lf 7986896983))) (node (node (lf 12751913102) (lf 900815587818102830) (lf 12751913102) (lf 12751913102)) (node (lf 1548349) (lf 900814488306450476) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 1130537660848177232) (lf 1876163) (lf 1876163)) (node (lf 1153061709118554302) (lf 9003083054849314373668) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 128104447402121) (lf 1008916274136809507) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503794375) (lf 9371846808334429126708) (lf 15503794375) (lf 15503794375)) (node (lf 108807456308923179341512744) (lf 8560181037701221892104) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309863) (lf 1108013064030961768) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1153040265016705092) (lf 1597573)) (node (lf 11745468587) (lf 1144031964036055126) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 9298059833138968330294) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792478765) (lf 1153056753664835592) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 109960357789828) (lf 3482023) (lf 109960357789828) (lf 109960357789828)) (node (lf 8781505959233624260750) (lf 117653516058640) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716473473078722576) (lf 140754333794312) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419363537) (lf 101166882127892) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1946329093) (lf 1008895937198424092) (lf 1946329093) (lf 1946329093)) (node (lf 105015777091751) (lf 6715398561528040243240) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288969) (lf 138004279984232) (lf 6510288969) (lf 6510288969)) (node (lf 1144050111280234678) (lf 1107982276363206692) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 99517145063557) (lf 963869287243235380) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592303) (lf 8855247898978539700270) (lf 4362592303) (lf 4362592303)) (node (lf 7852564549) (lf 140754334679156) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 129754721550444) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 9076861042636729712710) (lf 4630618117)) (node (lf 97318390292645) (lf 1144046257687216240) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035271) (lf 1144031961552699456) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175177901) (lf 9076536751577721241612) (lf 16175177901) (lf 16175177901))) (node (node (lf 24740152582149) (lf 3506557) (lf 24740152582149) (lf 24740152582149)) (node (lf 92487031301390908245950482) (lf 1135039055815114768) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728659) (lf 140754333843470) (lf 1728659) (lf 1728659)) (node (lf 9445818464106941382832) (lf 792723704437309462) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12282159251) (lf 1008913530189774888) (lf 12282159251) (lf 12282159251)) (node (lf 101717107974313) (lf 8265042157312772997160) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056403) (lf 138005085356148) (lf 2056403) (lf 2056403)) (node (lf 2056435) (lf 8781532974780047196196) (lf 2056435) (lf 2056435))) (node (node (lf 88859811120682653817520134) (lf 1008906378532118582) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 21475369020) (lf 8265042160611307880494) (lf 21475369020) (lf 21475369020)) (node (lf 7986815079) (lf 828753600028393480) (lf 7986815079) (lf 7986815079)) (node (lf 3211535) (lf 1108004267401068632) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617319431) (lf 3440987) (lf 1153049062452035672) (lf 2617319431)) (node (lf 8707655931444491223180) (lf 900812289282998288) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7969930299079227113608) (lf 8855446079352376918102) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13503584176538450182190) (lf 7231862345302922264590) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 9961448974183116652550) (lf 95662008287248) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740197) (lf 7379481341585722294300) (lf 101716973740197) (lf 101716973740197)) (node (lf 134154513055892) (lf 140754333909014) (lf 134154513055892) (lf 134154513055892)) (node (lf 8389566517) (lf 1153029266813255702) (lf 8389566517) (lf 8389566517))) (node (node (lf 221195) (lf 1008913530458210348) (lf 221195) (lf 221195)) (node (lf 94905178124558540946620442) (lf 8264925065921484406828) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17248821465) (lf 140754334285892) (lf 17248821465) (lf 17248821465)) (node (lf 69826975227967) (lf 9076734923155465437220) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 22542605918217) (lf 131952334995520) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490495621) (lf 8855256909476329340980) (lf 13490495621) (lf 13490495621)) (node (lf 16577781959) (lf 1044936277747367944) (lf 16577781959) (lf 16577781959)) (node (lf 3473693) (lf 1044943977549987910) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 13355901063) (lf 13355901063)) (node (lf 97318524510351) (lf 1144009971319816208) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027382927) (lf 1130485978969063432) (lf 14027382927) (lf 14027382927)) (node (lf 9372026984762366017710) (lf 140749837549582) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1224988445433233416) (lf 139646432993296) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9002839869819446395028) (lf 900805692213428252) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116164807) (lf 1130512369261789222) (lf 135804116164807) (lf 135804116164807)) (node (lf 8523800631) (lf 7305658340891777351716) (lf 8523800631) (lf 8523800631))) (node (node (lf 303139) (lf 1008901984982138926) (lf 303139) (lf 303139)) (node (lf 8389140541) (lf 8265042159511796252716) (lf 8389140541) (lf 8389140541)) (node (lf 1892547) (lf 1130533263338471512) (lf 1892547) (lf 1892547)) (node (lf 141304358904033) (lf 1044931881714122790) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 101716168319113) (lf 1080973869248479299) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430036103) (lf 9371909858729212428340) (lf 14430036103) (lf 14430036103)) (node (lf 128108474212521) (lf 7969930263337716285448) (lf 128108474212521) (lf 128108474212521)) (node (lf 3375405) (lf 1108016362565845102) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597575) (lf 3473729) (lf 1153056757691367492) (lf 1597575)) (node (lf 15772016811) (lf 1080987063388209219) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 8855446061760190873654) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429734148749317144620) (lf 6051207673089068548108) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 109962438189188) (lf 3408249) (lf 109962438189188) (lf 109962438189188)) (node (lf 132503030833321) (lf 139646432968720) (lf 132503030833321) (lf 132503030833321)) (node (lf 1974481) (lf 138000521592844) (lf 1974481) (lf 1974481)) (node (lf 132507057856721) (lf 972874286468104212) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10537312403) (lf 1080949679992627228) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 7379508369780556333096) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384969) (lf 138005085290612) (lf 14564384969) (lf 14564384969)) (node (lf 7986913385) (lf 936849888569327652) (lf 7986913385) (lf 7986913385))) (node (node (lf 125906229436549) (lf 1008913530995081268) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523341871) (lf 7379517380278345973806) (lf 8523341871) (lf 8523341871)) (node (lf 16443580645) (lf 7969633025762309292040) (lf 16443580645) (lf 16443580645)) (node (lf 3514795) (lf 17181376688) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3244363) (lf 8707836094666878156880) (lf 9463472261)) (node (lf 130303739125925) (lf 1144052856904466556) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 1135039055815114816) (lf 128106595147913) (lf 128106595147913)) (node (lf 9298240007368016167084) (lf 1098975075497836556) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9887652990688889487364) (lf 3408255) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282388627) (lf 7379454319987958022172) (lf 12282388627) (lf 12282388627)) (node (lf 16443449555) (lf 96766956363796) (lf 16443449555) (lf 16443449555)) (node (lf 7986896947) (lf 7674584207470803320854) (lf 7986896947) (lf 7986896947))) (node (node (lf 14429905047) (lf 1144006675268616232) (lf 14429905047) (lf 14429905047)) (node (lf 12416630952) (lf 8265105207707556298792) (lf 12416630952) (lf 12416630952)) (node (lf 8389369885) (lf 17181376635) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675216444) (lf 7674737337554715590692) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 127005338443943) (lf 1135007169977540662) (lf 127005338443943) (lf 127005338443943)) (node (lf 680003) (lf 8265105211006091182126) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 882802293115224072) (lf 7449927751) (lf 7449927751)) (node (lf 3490065) (lf 1108015262517346412) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764852231) (lf 3440993) (lf 1153055659521900632) (lf 4764852231)) (node (lf 1433647) (lf 783720896249823248) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443753096) (lf 9372026971011221946454) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175194343) (lf 8560027918612425900046) (lf 16175194343) (lf 16175194343))) (node (node (lf 1215997189231337478) (lf 4496818192) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 103916265447589) (lf 9371729701549977747484) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 1130511269615927332) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662517) (lf 9076734915458884042774) (lf 16443662517) (lf 16443662517))) (node (node (lf 10478164998020038606860) (lf 1144008871808172067) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056381) (lf 7896017206044386557996) (lf 2056381) (lf 2056381)) (node (lf 876645) (lf 1130533262130511942) (lf 876645) (lf 876645)) (node (lf 14093884496544365527102) (lf 8781623046772594769956) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1333122667058069512) (lf 138546787147840) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 1613957) (lf 963869282075672628) (lf 1613957) (lf 1613957)) (node (lf 1908841) (lf 7305793433487435923464) (lf 1908841) (lf 1908841)) (node (lf 3195173) (lf 1044949475108126800) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1140924423) (lf 3178861) (lf 1140924423) (lf 1140924423)) (node (lf 131403519221927) (lf 1008905279020367888) (lf 131403519221927) (lf 131403519221927)) (node (lf 13960265870) (lf 138000521560072) (lf 13960265870) (lf 13960265870)) (node (lf 62129856913489) (lf 6125057704176870785044) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1543675923) (lf 810737553593761820) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 7896107269240841109532) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108004270019068102) (lf 1130533259983028262) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 69826975260727) (lf 9002758795676143108132) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1351843) (lf 1135002774548742190) (lf 1351843) (lf 1351843)) (node (lf 4094009373) (lf 8265105209906579554348) (lf 4094009373) (lf 4094009373)) (node (lf 1925283) (lf 1130533264412213352) (lf 1925283) (lf 1925283)) (node (lf 141304291885280) (lf 140749837746214) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 128104984289417) (lf 1144024264971190307) (lf 128104984289417) (lf 128104984289417)) (node (lf 1646665) (lf 9298239976024551850036) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 1153035862943596552) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457327) (lf 140753998643318) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p36072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc41dc80511d7e47e477c817923ca21d445487e7106246b409983e8a3f301c478581e5067e47de18b816ea3eb434441951f3899a3a228f8cf3100d601b479f84051f020ee402891eb079147be42c87eea3db0f348f5d183104d47a6033806902dd479e2ab8f58a3cb10141dc85ef0cf219ec7a98f5923c2478e3f488ab238547860bc81b7238206d417e8f5704be477e2e8876122f247762bd8676a3b7223432851d987ce475e89f8874a3ab0c847ab51d38772165c1e751d18f56473e40b883907cd47363b08f58a397058c8ce43e587760f928e4c7150cd616128e3c4b30a05471636085ab0b09470e41483cea3830c148d951bf8e4a3c7c1748f54a37b00bc0158e2ca377170c27183e8a37321643d451b780d2026a199c5d700da0ff2198c33106c20cca8dac59f0c0146ce0bc91aca363010c036809a81af035c3f587b991361ee28d7c4f307f946b62dd8061036d1f1e44487c6a3570804229809e85f7065c09482f785f60d6c17b51a987da13fa867c079219d469e3318768a1bb0ea486e51a5888616842fd51a3a3422f941c08b5ca3430ddc1b8837316c9467e0bf804903414676081812aa3370d7c1ac87750edd1fee44b87faa33322a4418916aa32f083c13851958b5e06a28c9c4c50a71464605480cea31f1b04374518d826e04248c5c2f90675074e1d183a703a546261d0832aa30f15a42b5867690fb205c43e51858b4e42fa8c1c8a910620f9a7c0c5b90b763e020c8c177006a08ac0c851818d8245e28bfc12705e91c6e39a87330efd1c5e38b85750e3545f62ec81d2902b0d5c4128814a2f70c2c460880d914620328bcc5d10ec21c528bbc73506d945d638a8713065214028b9c3210a0145c625a86cca2df0b64095516d83060864013515b80b2456a8b5c5c707cf0eec1f3428185021d9433b4ffb9ff61c947f45169877601941f44fe58e423f928b3c1810baa16128b2d0890f49458e0f585d500d6073a8b0c8ab0f4d457e8448874a2bb44fc421515b87760f9c047883111521e928acc71f1a41455e38f8d70a2ab10942058c8491231cbc44851538b0a1cdc8a8c6c70a71453e1dd81790fce20c40db86fb07d145362e485fca29700343ee88a90f0d45261ab8819117a203a8a3c5230f0922be1cb83ae8f3322bc3cc885d0a95228645987270f371e6c450514586ee1cf28a1c3b907990f8e1dd83e2a2831f7489fc8a9106144f60bb81908e7b1cbc39e513b80d2025a89cc72f06fa1cf2899c737226544de1dc858d082e0f3289ac23b06d944ce3618538a2631b943a7512f87561dba896d1230a9544ae1e9846ca2531cd4387876ca20f0e5c88351278dc21b6c2c247598e621bd43ac51258a9a448e1d9912190c6219441047518e7219a43b783630c21002e399874f0ea21b042d28584800b002c00280bca23f05fc02185ad05ce07dc0d3409f813e003c04e478d80d202723c5c00d0f1a1e2a884c4fb0a7139d62a6875f1ce7420442d4e7191461f32737c5df1ce239bc2ed87251cea39cc27e9108a23b0ea43b8511b83020c740f681d0a233163c0c851178302445a3f2c3c30fc9445e0f2831d03a144561d2876aa2271ab415351118d5610dc301510f89e20ff2886c4c30a71442e0c085cf03d2073a884c32921f9441e1bb83b2a20b040c0a04e719cde1c8c73847718e6a1dc2881c3c102fe013c0135101896614e2441c8a9110543fe42c882ca11b1aac84647df91561f7a87ec6c10e3143ee162833a8fcb13cc21a83fc8f2f1e5c3f2427b84f609d41b650f9a18a0f3a87bc49d08d943d623b8475052543ce39a81d30baa17643b850f18bb20742877c18103a543b610b8299052543ae33a90e981da0a4a873c125023e009a872c57b0dd1438e0768480a1c3432c2a650df8936120286ec7350cea1dba86dc1810bb6074a86cc4a708d9435e31e8b7ca1ab1dcc61d48818c2608ba3d9c89b0f651f1644487c4900f226c44047a18f42201a869c7330ea143464558828a19f176c0e84849917a2122866c7d310b91fe645887f8a197420c42e484f90ca213a864c79b1099431e41688590fc51dae39a876aa18b20a44558876a1870e641cf8ba8a1831b5c1be873ea17f182c31f488f911e1a12302c217051d180e30185690c0942f62a888b69177174438a488f917622f4447489582520f7c26c479d8f3a2252851c37f214542ce1bd90b2a177060c0c2836ca173085c12c50b78fce22a441350b58e660e3431e8752a11f1cbc84747a38f46202418550b38e5e14fc36b873ea1630e5484850af90361f4e45887d28f7f42541d7479f904203e43cf87bea15b06541c28252a157206c402c8b1100942a61e28538a14f044436784d4a14b186c11950a38a7e186c3a050a18572427284fc37706ea2c1284ec217070a0db284dc1530a7e057284cc1110299425e39786d7075e1cf484ad0831035424e3d1884909d12e7e1cb8395173d4246156830aa11f14fc39f508d83fa0a9a845c7dd211322a43f34869875e208e3d088228f131e2443485668fff225c3ff47fd917a1ff2843c103004d421625984d491231a143a08891210722c44575081917a22ea83fc0b104b141f61c28254a0f70ecc83cc8bb117a206283bc3970fb30dd40a983b3017220840af85518f3e1f621dbc7d311621eea1a1c3b706860ed22a7c5510a4e153a83ac3950769) (ReplayFast.packedGroup 6 0x3d5c2e1805907c201f42e78f0b221607a48f3825f0ac63d4c41b860710b2222c32b86510eaa19e47ac85fd0c0616843c1855708ad443e8fc8f3f1e16443c7a68f1f03fa493a906c5a12471482e27b8538a3f3486c77c91e324163d3402b8f1f23f20cfa905d21b1df23c2c8f185cb2485480e90587f0a3f3171c1dd82fd0642489475f87f109be205c41c83e8a21f0f0c2e5843b221d158e8f38f53098b16fc1f340859e9e021426281d50b0e3c2c2b185cd228f492c2fe8f310d42164c7a84563a3f23d5c26292031df23c2c78f805703aa157479f85630d4249540ea8f0b1e3e158c3508603088e3cc42cb8f55228e3d628e7d1cf0fe1482613b823b015a08822b1cf5700ae158c2ae8f510b22164c7aa8f3109923d348f8883710b21fbc902924124a547e62628f1f03aa161c2e591f90c023d442c98f31088e4922901c4c503aa161c2e785fd0c023c7c88d8ebf24063cc42c9920d1ea1480e223923c8f53165c7aa456180b247c2262c7a92476157479f85610b9e172c77c921d0989158679f87a90ac2480c26292351df1158679f87a924063d342b08f3100b248240478469237948262ae91d08ac301640188597011e15847aa52038aba48723d4cf510b263cc43d4924b23c748ac78f47a99ea2164c79885911eaa3cfc3d485cf0b963be426484c48f5301647a885931e6216447aa84c91e9a1ea43d58817107247c47ab85618d8215823d4c08f028e052401491bd1e3e3afc744816105d246722b0c5610aba1eac3d4881710b220e43f783e92422136c26f92091df102167a79203010a16740ea91e30b9a48ba8f1c08523f23d5c0ea8f3f00b2170c92885cf1df23c7c78586a123c649567a691f1106e21643f7833f02f20bf4929c1b904be0a9a8f1c1d51e163c7c19f86a10c06111c798921702f23d5c2e1805907760bf4929825f23c606e2929d2531eb121ae455886b0acd494e67182a30682092c11d82b906da0e942ab8782a28f1d148a352518b3a075491751f98b3a07542e5922ea33306040e84085810a17340ea91f91e9a49447ab91990bfa167c923525183aa3d3478f924f828e3afc926c321067d492e2e684312467168430051f9810a075421d86032333490478540859e7e01641dd8f5103aa3c7c9198ef902f2171c8cc85c90b963d4c7ab8607010a47e47a691f1029220cc74488ab10d60d042b382e90d7a3d528fccf510b923d4c30385cb1eae171c0bc83bb22d620cc455886b1052159c90f86bd23f146660ea8f0b233249267a6833f028e052475f8e8906423d5c1a082e9248f1c847aa5199a42e48cc8cc8ef8a48b20cc8b55243a42e466602c83bb2486168479883cd2332209a921c5fd24831aa47ac523f808e05840558239019d48ce02c83bb0302173c88d81d11d7e0c7c7ab91bb106622ac4149233247b051c7a652338776485c0a192211d11480e7a79203246648ee78f920d0b9a167491585fca47310c42fd5237863e0742919d203246e3be479f9233006246f42348f30a46f3d3c2e79203246b1674918d2311e3d48ce2e3915aa46307b4917d20d0bf948b627a9104a41b1a747ac52098e320ca475f52039e9e480c9048ef900ae3c7c90687a7115620a4916843124523cc2916c5cd24523cc42d08601245707f4785522987720f3a906c5cd0786338c04780311e6210c488083fc879f00c41e752099ea248347a685cd24123c7a913c21f06d945868b08828a43300c48e9520d8b9a0f0c21d83fd09e613c475f8f5700aa48643d587a9102e216444687ef241a3be40bc85c5060a06da906c5cd078610ec1fe84f11eae060478f81ed039e180c12f86790cce3d4c30385bd0ca1480e7a78f3f240648347a7522582f2171c0db52238b9e446a906d217241a3d5c2e1915aa443132c90fc3cf1e6148369068ef92437486c18f8f1ea43b485c8ad521b8b9e06040e881e91e15483602c9217241a023a90bc031005a485a90cc08f028600c490bce8909963cc290ac02d22b5484e0b48e5aa4073d3478f92031df2173c90452039e9a13149018f1f06423c2c0fe833ea4230eec0bc85c7036e0fa417e84db0e31131679f85c702f23d3402c8f5723e220dc418885911521fbc3d281b7011e0bf4182814900623afc7448f310206050426284fea41f20dc8f781b4a41b1eac905c817107245aa904d11b2407051c75f51f18776170c26e83e8a3cf09fc885514f83f6027a7c0d14f00a2479c6d8806d00d201ac0338f3f1d7e3be47c08e5b23e20ffc901518b8746462a903c4b30a0d47c68f881d51e3e027c2248f4d068246fc0a28e88a40b0bf419f51f1a3e23d342249203813e3c7c0fd8f0aa3e305e41dd84df07d220dc42c87ef10f606d42f782690cf247c2900c5570a4947fe0a18e88a3e33d4c8f08f58a3cf453c8f384cb1d12050c75f91f11eae1c7c8fcc4c91ea947c61e991fca3cf3d343928f55099e47928a7d1f11b62453c03b80731d7e396c0778e2d028e3d340a18e8902c2479c0b9514fa3e23c7c6d88ce3229e07540ed8f0b1df201c472d80ef067e38b40e2831706220a848d6c24904720db28a7cf3f0b72177c8f884591e3e3cc46d8841f00620ee402891ad00ea3be48fc8f4d23fa3d5c8a788a9104e0f3a8fec4f523f7479c29251f98e463d5c190833b237e47960a48e88a35b3cfc2dc91f11ea23c7c7988db1083e)) (q (ReplayFast.packedGroup 6 0xc7c87e46bb82c205ca11cc07b1b621aec11c84f11eae13cc3d48ebe8d7708e47858db11e3e1aec02b885703ca3be2716c17904d206d235dc07b0d763d5c38f8f5519c621f625f85388d7708e435d8ebf00ee3c7c67185d706421c5c87e910502824734897833b231a155c418c38702e520b61dc858d07991aee35d8f571b6201ec3d4c71f1eaa050c8f946bb90623be46d8823902863a242eb807b0b7647ec2178f310772163401887a900f616ec0bc9221105a216443887ef036a46cc17e87170e32473435d8f530c8a159a418cdb11e3e08e4785818103ca433c0a1831f24363a223b1c3b9079f16341e741b782f206da27ac58b24d508e66d88f3f00b23c7c03d85b9077621f426d83e9106222a43d2883710b21fbc7858ce30ec613d47ab871f1eaa3d649098ef902f206dc0da82fd04be0cec17182db02d205ac72d836d04d238b411c8f530d320a923b1cdb11e7e016478f807b1e163afc3b18f570e3e47bc7aa8ef903ca0d0417491fe8ec73afc6d88f3f00b23c7c03d85b9077621f426d83e9106e216443d87ef1e16338c9378ef902f206dc17e81431d120cec17482d905c23d542c585ef1eb219e42ab91e10f063d4c3b1920f0cf642ec1b68e5b1ea248263069208a4df3c2c0c081e5063e17640e881cd00e209fc241526d863a01d488b81cb0baa09f4241487d90fa3d5c03d85df0e3e3d647aa85570a4a132422c521383ca0c7419f487d9e7e3c7c43e83210e2e473478f83211b62016403d85b91e163d4c19f81e51df2484c907c179098a09a4907487d90fa3afa935cf550b1a132479851bd8ec21c4a716ce2d237a49a6077808ea2fb01d40c0832922f9499e2dc83e6a4c701ec0a38ebf09fa498a2afc55f0bdd49960b0812aa4c71c8c7ab5237830248da8f2d10523c949860728026a47b137c1f4485780ae48f40c08ef8909b139429a884d1146215a92fc07b0e3e3d54923c2e9068148f602b80551df23afc91bc31d219d487e2dc91d88fcf22a43f391b2a43b176491b487d9b6201ec2ef81431d1221f48fd51fda3fa3d5a90dcf5700f6133438f8f548f5301ec26587a91e6217bc87cc3b9006243e243ec4cb08b11eae3d5887d0bdd485e33a911ca35f1fc42b3881710e5446e03b91ae8983130429c4f4f878601dc27e83fc9ceb150c73a407b9e3e01ec78547b591521ed203dcf4f00f60ffc88d48879136221a906ce8902863afa8f1c3ff012d4756020809aa3771944446c7f1102e2232449c21d0519203e0228096810b22f4407835680f73d3c042807b1e3e01b46d880771d7e48f421d911b1e150ed62e6920c80f702140288f4f1e7e0eec78f807b00d201ac0338ebf1df2396c2e38f0b23563d3426f83e9106e21643f7817904020cfc17e81b904be09a490e82a684cb09e41b6407b9e9e02146d88f1f00f63c2c0fe82651e9a05247448341249a0ba49238f5684cb3d3c6d892170a12021478f91bb1df23cfc2e3807b1e1607f40378e5b025a05e41dd805119c60d0419f924d05720bf418c91e302220b840a6836d0f9a228c449881d10be09940dc91d50fd109962848f0b1e9e338c12f826504d23d4c2e486950c1e19dc3b685570d0e0ed42a78c38a3c7171c0bc83bb23c606e43f487f11156205c4148839098a3d4c2e486950bfa161c2d0921ea3c7097c1348f530b921a542fe82a30b3e0e1417c407ba3c646ec03d8f0b01ce486a92ec6c10e2546ee6d880751d7e46ec91e5245a48a13128ddc0751d7e3c7c0f68f3f00a2485c0a18e89067e0eec18f8f5723764754419525783aa027a8eac8ab10521ea4910409d8aba0f9a042cf4f010a36c492b80851b623d3c79f83bb1e3e08048d5809d012a3d34225801300523cc492e922323aa3be403285c707d220cc4558829079549760428db11e9e3c7c100809500823a248d58f4d028a3afa92dc181219d49660208096a4af10fc92a8f1ea49f02849275253828a494a92ac201013d475626d84dd23aa0502929ce8924a3010404a524fa48a47c2924c3e7248b036c921c7b9106949062e585fca47720a445580652489476e01f8094a28f00fc04b4563889648ca042cf4f010a476c78f85cd0ac6161c78581fd228d480e0b4847ea3b73cfc78f8f0b03fa021c02c85630aba157c19f82fd23b638b49018ef9239e48928edc1fd06820cfc15c82fd00b2338c9188e8902863afc18e83191df246b491282a105521fc412f86790d2a205c8ed8f528f53132c26687a91e6148e61708340a46b097c3285231a47e0d0419f83a3245f0b8416c836ca457181c30f521d8d2a3d4a90dd241054d47e618a831b2359443e26d87168ac7021c2b18f3f221e38b40778f0b1cb647e40b48ebea3f3051c7a68f1f0876446e0fe92410c05443e88d85631e7e443c6718f0b23f246bc7a681491e3e3a240fe804702c2040c91f833f068245bc18c82e106d947e67ab8ef91d7e0c140a381431e9a3a2478f843b03fa2c941a083a305b20cd28d7c5cd078646ba88dc5631e7e17348fc911b1e3d46be21d91aea423009c25b8538a40703bc78586571cb547e675f81810ac63cfc2e68ce31e16442c0f481d102863a2478f831106820b8413d465784fa442a2b1c6570ac616742e792308ac73d442b186578cae3be28f7c3bb060a46ec912888ba3de20da32bcf0b00b23c7c0fe833f05fa480c9124563a21e) (q (ReplayFast.packedGroup 6 0x12028dfd0c522dd469e3dc80d8a32b108420a8f34a31b45bc2c6803b10ee462e8689142a2eb0bf4882516f8b1a17ba898c5d307f94466791840b1e3943ce784840b1e1d4356878888b911645aa852d0a521e143067ac8e64916322c47a0840b1eb5429641c922d0369428e13f8fe58baa073a45ec8bd1e82100479948bd882a102479748b1884210247a148ab8bb60ff2454c5cd07f9228e081918c913717448e448978bb245d20e8c1e503a11fc603287f08f9b011c3e643cd87720f32444c5bf241d21ce0c090f290e30e04852486f80ce4782436c3c12389219603291ee820b04148b748638e3e3f92140c699050121660bb911890ab1ccc89847598a8a1d62429c77721a905760a9815c8e871cbc3a1418f82ee063a0c9c1770325057e0a9815e82b7054c0ad43c987720f221e5c3b907950f461dc83d0837305e40dc43e987760fa20dac179036906ce0bc81b28eb71cc43ad475d8e621d72423c72f2145210639790c08e7f1cbc39f43eb87760faa3a0c72f0e811d7e398875e904b106c67147db904a1f6a3e0c8250f81205e43288628f9f21943e74795902e1e523c9c8590f2520de42c88369077225c41d47f5912e1fd23dec8970f791fce45187f2900322c4400479191621e42080c8b1020114d645e8534814f22f40534809917a202215bc889056d1f0e44d87c2907f226c42347b191561ec23d6c8a90f591e1e45487868acf21cc2b3483d90e2159a409c86f0acd204643685668a6b214c29a480190aa14d2230c84108c11f0e41f84608f5b20f4230435790260d5a3c8c81106ad0ade40082b682031f0c08040a78f5a029a006c79100191e3e3c7800c8f0f1e1c00647938f2600323cac7950019131602f84c4a2e301a48ed516b80ca4892199c3c306651586208856083a706040e9516382fe4652897c18122c544a639b9170832316540c851178e6a469a878c06522d5436e03a91168fcb01dc3f246cd8e6e1b32110c18304411da639a87688edb1cd43b6476f8e6a1dba0e7c181039d07360c081cc835305fc0d441a782fe069a0d1c17f034506960bf81a4839706040e546118e7218423a7c7330e9d1d36399874c8e971ccc3a543fd87860ff2161c185058506860bf81a08ea71ccc3a9508f8706423a7acc07521e13d3e2eb8f4e9eaf01d49114f4d8306482232bc0710cad3cfe1d291289d131cd48974e5b80f2436a3f8c3bb0b8e48943f88817107245ac28883ea8f53017c0328e5086c30d9c1b1832c80f701ec79f836100be396c0b48e88847312cc27f407b84723a2403d8f4d087a1ea2176c2ed23953d563da88268f1b07ec3c64f1f83d648da03dce8900f61c8c3928f1f1eae3d54785c4fd1df3175c75fc32121f93a267448f1e84bb01ac0c081e704fa073a12bc25706ba0972744c2391d1207ac77c8f4d1d7e3c2c1b04ebf84723be47a68e8903d63afc0318f3f1e1710f404f4ef984723a240f5806b24a63afa744cebf04723be4030836100da3c7c7ac8f4d028a3a2402091e11e153e0620d882c9eb308e40308361087a3c2c8a782389ea70114219809a9e63028406d4ce3807620b23e6c1610256008406744f5887a0f0c278833286c301ec79f836109ea0ffc20784051e9a3cc42648f550e3e47f227ac36100f63c7c27a8f4d0e463d5c19091e489eb3c7c1b08f0b047207ec7ac8341067e0c4c18c920d1d12475c79884f51e7e0eec671926b0d323d4c26288331156470a1b0c07b1e7e08e475f87cd1d12051478f8f4d1f020ffc2028f31008a132404b806702de0d841ac918a9f033afc3e68e891e3e05147a68f0b0472453c2248f31007613d403d8f3f0b720eec8f647cd9e7e01ec78591bf1e9a3e042028f3109923d5438f87cca37f08e403d91bf243a3c7a7c0cebf1e7e49b477c8f1f24361f367ab8f0b04723c7c0fd84f50a120104088807d00f6338c0a88095067e0d043e682b90636228c935881d10be153c7ac83430aae1a8c7c08a98a4db3c2c11c804123e701ac8f951c38076470a935c2a7213a0aa2931c2a7055242861d090a0a4bf011404a44f589ea01ea91ec06b03d60f3a916c8170fe148863b08716a43b07ec1a0521b80f61c7c8f78f5503aa491a906c23900f601a42668f550e3e3d5c190922ca3ff0e8c19f51fb86220db21e6c037079947ce0f38094a3cb08e478581fb067d47860fd8094a3b3019c04b51bd8ba246f28afd15f0bdd475e0228449236d473e305847ca39b16e48e751798282004c04a50f183020ca48784db1a3b217ba414d1d70bdd08e66d8807b04723c7c7858ce303aa076c77c882900f2176c0e892371d7e050c91c8e88905336c403d82391e3e20a474481db1df207548bc8f5704723c7c0ea925e905336c403d823903b63be40c08f1f03aa3c2c414926d1d7d45e618f833e83a306040e881cf062209ea414c1431b610f3e0c0921c847336c403d8239083e3cc42138f4d099636c403d8239084e3d342098f3f07fe0f3c3d4c4f323f50f3e9068db084730f3c3d482391e9a498c6d843cf8f52136c11c8f4d1b6201ec79f83bb0b7201641f48833115620a43928f5502923a2403d84cf079e3cc2867c1e5246d3d4685783ac8f533c7c11c8f4d1b6201ec39187251eae3d547ac86c10f523be42dd8057028e3afc19090fd22f2175c7a98f3f241e396c03791e490af0eec91e47a98bb2) (ReplayFast.packedGroup 6 0x3dbc7628f708abf3a3c17c8e910abe3a4a3d9c7b31d8d1e1e39283e124123ca48ba8f2c817b01ec199800507fe1e1c77e8ef700da10cc05e478780f60ccc00287e7111a1e1c7a1843d1eb51e1e79783ff1d0a10f46708ebd1e3a48143c38e87246238e471547878b760ee402e817901fe00ec89b8827105642243c3883f036e06e42f480d309293a167a0806d23b638bc71cc0f1243522368b88f5501e238bc21e8e2a8fcf017419983ff00f61f9c7a1806d0866476c77c8f348fcf01ec199888d0e4a1c8c8d387e71e8e3d223f3c33f05fa16ec02e806d0866476c04a80411d0a1f9c41387b5211206e406c825f04d238e47628e32a34f14248d38f1d00823d2e0368094911b1c8c284805d00d245c452c888d002601040a091a7064238dc0788f4aa34f482402e87250b763c747418f291e5a10cc2eb86c10abe3c6c8d387131e4e20942f4875504d24a2a947d19509293d567aa8ef7087a3bea7aacf2f00ba4a3c21e8f551e854a3e02e8f5b1e9638ba797d28f087a3cba947cf4108663cca946c7552517209c4418654911b04b494584331e6a1c8c392888d1e354a2e7a187231e3a49347a45289a51248c470c5289806e0f2a943ca5900524a1691d83caa50743c48ae8492a3db336477b8efb00be47b475a84df07ca20d43dc80d91c46051477992311cfd47b68b88a591c4600a407891eca5030584067824d0792164c7ae40d981e2036273dce7b24ff00ec1e5527d8d2a453293dc695090549e61d2836ca4ef428419f52218b260f2206cc0a101b1486e02e8f4a9eab3d2c7154ec58d320a9a52cc06901291fce52c8a9703be1fcc40e83429d87051474347b39d863b242af8ec4817b3bd48ed8e2301e2028488c80371eaa20ac2a387b3017a43ce0ac81729eab3bd490d8e228fcf20943f34ef99df238c27a5c0a11eaa446277cc03701e2028477c882707953be63da80d89d0b3aec733c1451d091f9e88c8e1a800b00140ff90f2800b001478780050fce394a671c7251cc645d473347e780f60ccc0028ce30fce3bc419981d51df13cbe2248f2e9df3016c1ff8ef89e8f3d1c7a591758abe120a3f3c3ff087a10cc7788f0d03aa1c8c3928f390b763c1c78b8f1522de175c87e887505fa1f9a77ccf0910ca222486a8f171e260bf49108f1899c70014729807b066600141028ef91d6e3bc41ff91750122075493b82fd220a3c247868e8121e211244198f0721a2338a93bc3ff21aa3c228bac1d50e461c9478b805d1e123c5478c88890abe3c4a77cc09103aa0ffc21e843324ee45d47278e5d0e461c947328ef91cc549de75a8efb0e461c947808ef91dfd45d678685bb00ba1c8c392888d0b1a3ce42f7887710ea43448448825036e3a048ba8eb69e7319fc7898f171e2a157c78c488d9d763cec77c8f38800b07ec79181fb1caa00140fd833300f62234779482987ce19fc414488d80b607ec0ea83ff111a3c74432888921aa3cac79382fd0e2e1d84796488d8b76075421e8f2124121c942eb8f291e5a1b0438c91bd0e260bf47938755236609a433f888d0ca900160fd80051ca93ae689f90f0800b07ec0028eb885db1b1c38c400583f60ccc04883ff05da00147918ef303aa3c7478d90f10b1a435441982fd21a205040818e831e4b00ec8a1400585da00140fd83331e4607ec0ea83ff00f63c7477985b921e244fc43a84691e4a49be2c486810bdd0bb600281fb0666024404981d5087a10cc7798f2319ba3c8402e91a7020605041d192090e4a0c9479482ed247e0db28d3cf230b763c8478d8e8324de20942eb88270e4a422479481b70d820bf438c400583f60ccc1ff807b000a3c747798e2700ba028407890f1216f469c41a400583f60ccc04881d507fe01ec21e84331e360014081814105fa3bcc7918e2700ba16ec88c90b7036d00160028f231c4e03c488c882b0a3220fc249400587723bec7458e2f1eb605e402e803301e2028488c882710561e1c3d981130009488e75e8ebb1c3e017c050809d813a036a199c333013d47167878f0724463892199c33303d6079c78251c38242043a88cc037226d157e36091bc86670ccc2af809f21e70804782455fa4ee0cce199855f1ca522c609983e88abf0ccc8a78e54866711fc04f806d07fa16cc89888b1238a01ec0ea855f21e601b489883fd0b6607542af83330662451c88c80f11c4d44665508133151143ce0fd806d012e00fc8f28aa102662a24443c3a302dd157e7608eb51d860174134867f036a1fac844888710ea157c32848b1813e43cc0ff88b124023c62879c09f238601ec88c81fb21e5446603d9119238701b48e15253840a027a45ec5cb0c0122c603d88bd1162494c93bc1ff013d22f645e9275808a49ce0368096a4e300ec8e9526fa4123c82936c2bb021d49ae34885faa4a73c342048f08a44b47d41f45223806e44dc2dc91eaa43b079c03590a2a43700dc89b8493232b20fc41548bd917a01b445491951e66105c7ad520f9c3e137c717520d8b4e11ba904cf2b0e463c8a8fec6a90c0547be03688a88f6f017c8e491ed1eb2173c0e7825f01be1edc3dc90d1106a0f9c2ae85c322863cea8f6c05f1c463bd405080d9013b1edc3dc90d1106a02748a151e581e238927aacf5501b1472602f91c921e1472e0f38e52a38b471423f51c9906a1ee406c80a11c49471603491c3a262)))) (q (q (ReplayFast.packedGroup 6 0x223480e8cb9808a4782446cc9b1d6220ac7248033111a106c2c6882510ae463441780430cf21e5c7b5913d04460aa2656c06724bd326e0339250911b16cc2dd825d1f15215e033855e90573efc03387e7807e157a3dbc1fb1fe5001e01f8e49000e19fc834906f1f7e0a0c7f981fb1d8917962f2803f08e517967df855fa3c23fca1f2c03d22850cce2dd81db03690c6e405830a85170a2c2ea90ee817b0a2c7f2409d826e009a003d1bf223100161998005000e02f472c806b013a393c21e8e5d2396025402081451c99027621f8e5f087a027205ec007000a01ac19983ff00f602f404a80130052011401f8e571c32394c8518e610b7e0c6c72f84531cba0f2c413913f07c607bc26e90c11c9d0c6e2df9119104e44fc1f380631c9e050418e8e5483df018c42b40bd800e472c002409d9e3e39ba003c00500d60ccc1ff807b017a10fc0f7844b23b6001c07891e5012a38ac71487e70052131441990d10795001e00280bd03de01ac8ed85cf039e097c199844b087e114c1ff882b00be001c18d83e51c5e028401b809c87cb01ac0f785cf039e097c8ed831b00be157c9078e1f07ca20cc41a90d10f72036c0a280031c36474c71a92471c4d157e02f80a1006e036c91187b909be20d41f2431b80be157c18d924307c9001e415805f000a02f40f7806b23b6173c0e7825f0666112c22983ff1eb217948f380071c5e3d8405085c32491001e02f888d000e1edc3dc8037106a47c471b488d80be38a49278f3a9057001405e8333087e01ac24191e71e11179619980bd087e120a2afcf3309be3aea05ec00500d60ccc1ff807b017a0f8402f882b03d648f48ed855f1ece38c42e180f101420f9c41a87b901b6097c89784828abf01ec05e805f06660ffc415800500d607ac8ed855f089217948e2455f80d60f8422a804523c2157a415c5e51e09090612088018c1a1ea23f9c54b100221722afc55f1e191e1e33f8f128bcb02f41f0800500d6079c851848281bb058417b40bd8666037421e85090bca3cbc00283ff00f63c2403581e72146476c7a28e2b0cfe03c405e42c1858244a218dcebb1c52016c79840df843e161206ec00506363c342af8f0e800f037c00380dc86370014035833303ce0c6c8f0804508aa433c8fb925a8637001403581e700f60c6c078882b000a01ac0f3925121460ccc03d8f1d0866176c0e7825f0f0e1fca18dc00500d6079c92890a3066601ec18d800500d60ccc03d8f1d0866176c0e7825f1e461e1e3928f271e363a0c3c385b50cfe4a34412482ba3b638ba3f9d1db1c610c6e79785e506363d023f3c06b2146476c71947b38c1e1ea605582208f0f482492e8f288bcb17947a184531e81179621e843f1eb50c6e03583ff087a3c340f390a323b63d7c18d8e2e8abf1c8c782923d1e2d0c6e33f80bda51e4462002c0bd1ca602f477883330bca112c22983ff063601ec878883321a202f4002855f1e1a3c1c75b878723ca051401f91db1d023c1400d816102560ba478a859707911e1e18d80bd00f60ccc1ff85e508a61e1c78645e5817a0ccc1ff831b21e23c3c0028f05106643442f28f0d08923c1c2c68f190aae3c941a08173024e3a022f2c0bd06363c3c1f087230e4a3c5c78a91751e31157e8b891e523910c6e03d8333000a02f478483ff087a10fc036843323b63c348f28f0f1e0e389488c882b107e1c8c3928f39092903662e4859d0d1617f205ec00506660ffc05e8e5101b239643d4831b1cba114c2248e5f0abe395a18dc33301b239642e38cad07fe395418d844b1cae4a1c72784df07d220cc86881452512393218dce5f0e46338c73240d9887a10fc72e8e5f0e461c9472a8e651cc6175c87e80d9063605ba2afc58d111a43c206cce550e46493473240bd800a0ccc1ff807b017a114c21f844b23da0ccc05e844b087e114c00283ff00f601742af8f411e6643c4419883521a21ee406c8e2f007e476c00c85e525023a2a2f2d0d10076450c2c98f5d0d420934154455f8666112c21f83ff00f6157c3d980f10fce17940208095003249ec3f98161019e093423547f39936337c71345e5a1e220cc86887f30d5217923f9c5c721e220cc8688839245a03c43f98e7b028a3a0c65c8cdf867e498c1a047f380ba01a48b88a59002600a40a091d305fa38d40dc859f04d249f471947e799be38a48b88ebb1e3648c473347b38abe01ec19983ff0f0f146494145e5a4fe3a4a2afc333087e01f403d8f1d0abe33840788e2b22e248c47618ebc8abf177c28987f2817b001419983ff00f602f402f855f1dfa16e41f38833106a43443dc85e51df6112477a858d01b2388c78185570d763c9473f45e59dfa0f8428487230e4a3bcc22a8f011dfe133c9268e7f028a3ad22afc05f00f60ccc1ff90f1106620d486887b90abe17947ad84491e6a0364718803f23b600649108f65049a033c0b0927f1d1917961ff90f1107248b42e3805f0f0e0cfc17e90d50372179413487b30fce223641990d107911f9e17e81b904be3cdc7628f3c8f670bf40dc825f08923d7c7628f628f0f0ffc878883321a23c842248f1b0b1a0f222afc33307fe01ec8788839245a0f8403e850908aa011452c855f19ca3b0426f8f230fe603c40a28e3124623a322afc5c700be1c8c3928787067e0d0417e82b90372097c13482a1070a1ecc0a2855f05d2) (ReplayFast.packedGroup 6 0x450a71ac3ff06323dac0828e490cae41a42218437203a40dc2cd85bf2306209c1e64319800e38440828e490056195c04085a30632399480e8e670b66173481b8e63209638d422690592306209c0a491d31d6241ac7f9804d05d2069a733c5a31cce412c35585fc9ccf3994082848708e5399618c85a3020a39240409069000e38447328e67209603d452b8e7b886240dc737c5bf1cc5399e35584430bfd399618c81051c9202040038e110b66173481b8e632096110c71a4e63805603d48ad4e358d56180a718c5cd0bfd195e0038e1100ae014c7c586571cf104167198e310d56001c7088d8b1fe6396482c81491d62011c0b0908d055204141d391ac9c6338c4719c1fd1fe538c67f98e311c6a3e2a718c0071c22412c18c8e31048a3dac017808120d238bc73c8e331cc305a47744e5f8b424072717c5c100ae03cc446c269011e45940da41d1a3fa41ba040d069010238bc83181d11f7e075418c41d19f7e38bc8318029001e07540038e1103a23e2c0eb8f6b009e013480e8eb11c9e223272ec14920b1396622686029caf20dc1f34e5188ee39e2727c0071c22050c0a48ee9223641620e8c5cf000e38446c58e4f1dd2050c7f98eb124720742727cf571fe538be00781d5000e38440ed81dd1f163fcc7df8f6b009e0134024901d1d62392420f8e2f206e01647278ee9063a072c12f827d1cf2028407792449c9f001c0a18e109c5f001c7088ff303b63e2c0ea92370f63050c7744081a0d238bc72487b101010c661ff80071c22180c18c86ab206e103482547b1800e02347084319800e38449259111203a106482540bb800e384420684072096407435591a48103001c70881d51b16020404380bb20c60c647b581d71f163efc7f985cf0cae3d5c73c8ee90142050c758834105c2074403c9037216e131218cc1d50b46069c0d283851fe63efc11b827b1dd2362c16b836d06320cfa13dc0071c22050c7f982e51d6102ee0038e11010e00ac0ea8d8b03b607747c58ff31f7e3dac13d801b00f201d403890371dd239e40a180a1098a3ac441982e50f620684095822302b202ea13dc24303a215a40d381a505ae08dc13d836d062e072a121c24305be0682726c5db039d38e60d381a505be38de11b836c9c5f07540038e111c5e3dac0ee81d720c63e2c7df8ff31c6b3d5c7748e33800e38446c5814324623ac2718c2a90d5241ba717c1d5000e38447f98e2f1f16076c7df9063048a326a717c1d51b163efc127c24f048a06948cf85690ad60b5c0e8827b00320734110831706d9093e16f824e9c57136c714c5550a49389e8a190c50bdd388e75c8f8a9c3f132c7584e1b8b5a069a70cc5690349337e1c290b89937168c0d2482b8b2e00ec415482f905e1e5c0c94007800e3efa3f3ceb90fb9093e12781a08abf019c8a3425d8b9249aa0f7c043012d017e89e90c72285016e2d781a6800f09742af8f8b243a41a403580071cf207bc81b805f098a20cc41a90d10f721f9c72480a100b6412c07880db04be442c8319119203a01148f9405b8abe3e2c0f3805b20b2215e227809e80b7157c7c5806b03ce215c80e805b1d621f9c7248033000e39e490e906903de40dc262883321a23e048a190630b0e173c22886ab0bfd215e022844501311f9e0038e790abe3e2c90e906903de40dc262883321a2079c035805b1d6200fc04c87e708a2113c222906320b2209480e47e78abe3e2c003921d03de120a3dbc5af034907be2af8f8b00d607bc2af8f8b03ce1edc21c809e8f6f157c7c5921d20d2079c02d8eb1000e39e482580f1013e10cc21e843f203a416483188250cfe4a3a2afc7b704ba016c758885720c61f9c0348cdf203a00ec2af843f111b4a1481b47e79dd2016c75887e7028a416242bc7b70fce416402d8eb110ae07647b5804314b2051477448579fe6001c73c805b1d6209743f387b710ae3dac82c911f0e4a41aa42bc5bb00ba00e42c7885710b2088c4468875211206d412f82a0911b17bc33c82a890af16ec3ee87df211221dc0da85ef04be19e415347e784ba016c758855f089210f4229901d206e418c01d858d105517960c98f6a84bb0ffc2af405b84ba40dc036805b20b210f492c425d808247cc7c5825d0abf453c7f9425d80b64164224901d08a6418c227904b000e39e402f85b907fe0f9c41990d122323924020855f01223fcc12e81d91ed6091417281a084bb017c2dc83e7107248b40da888904be09722afc05b20b2112480e845320c6113c82580071cf2017c2dc83ff07ce20cc868911903df1f9c724405b8082016c77480690abd016e020805b206e01b404b84330872179202dc04123e63e2c0038e7900b6171c7f981fb013e0ffc0f78839245a48140fd80071cf206e412f826904bb0a9c834869920dd001e033800703aa097492f901c84bb019c7f991e104ba3e2c42b83ff000e00a40218f6b0b36076470c9062905748ec8a1425d9fe6215c1ff800703aa019c32b825d04fa418c2d985db039620ac81b831d1c923ba403183e71066434415391190946412a42bd257000f1edc033888d000e407402284490131001e4468857013e0ffc21e8453089e40dc831904b0b72001a446c06719363ac444690630cae3e2c66f901d0076215c0218f6b0b36027c1ff8e19887e338e8a1923b206d337e022844b0131223682c80671fe6)) (q (ReplayFast.packedGroup 6 0xb942f247b581423e2c0038e111cf2014c127856b203a00c435d808f0f4a42242ae81b705fa3efc7f987a70fbe02ec3f181fd1ed60cf42cd82c50325157612780071c2239e4029856b203a00c435d808f0f4e43442ae91428d7739e40038e1101e6412c35d855920dd1aee0038e111cf203bc72486bb0175093e2b5901d0102001c7088419080e093a349c0850fee08ca32ac0bb01423e2c0038e1103ae076c7b58ff30caa418a2b5c0bb1b16464a05dc0bb1fe5074602481a481773ac40038e110176397206bd0fb032502ee05d9063000e384401680a11f1639e406b80ef01e639248258465203a107c2c6808108ea338a06bc0071c22050c73c80bb20c6001c708802d00a602847c581db01ae023c2dd9215206e02043d390d11dd201dc2799131085e1ed205dcfbf000e38440a490591c9e40dc0508f8b11123dac0eb80810b9200b473c805303fa1a5405d81d11cb2023c079904a86231a4c82541d181021a542b580810d2a1e9c86880071c2200b40e885870b420c42444c0810b4607e493e8fbe8fc7013432a456b87fe180a262c59b07c90c468a1901c81af001c708841301ae40da151c04d0b5a0bbc0d340a181423efa06bc081000e035c7084243a3161e9a050c0810baa001c7088d8b04fe02840ea81cf039a006400782a30d2a418c0ee8ff31ed60c5c188824306da08dc30782208547020413f85d503aa0734151856b0cee0e94762876c8547020413f85d503aa073c00781cd000e38446c582a320c607747f98f6b062e0c4471c42a383aa07468a680808143020413f85d51cf2028483191e703d21a5403c903705d607443d387df229a020434a80071c22161c2d18f6b005e44f411182a285d7001c70883ff080e397c2ff40a1810239e40038e11014207442128413049f412c23a903683a302042ea80071c22014c3f18e4903a23dac017808f01e6412c70c8ee921b63fca0e8cd8b03c2012412740d7884a11d482540a1800e384473c80531fe6001c70887a5227e020413f85d503ca073c03c90370826499a040c0071c2241a404082eb1c92035c0508ee91f7e07447c588891cf21f8c3d28ff3227e433c26241d1800e3844834808100ae035c1758e4903a239e4444c0a11cc11f8e015805324d11ed6416901c898b131481b47ab83c648da050c0a11ed609ec7f98fbf03e20d02082c1f105ce069a050c0071c22015406b82eb1c9241a408290630b6a02042c780db2096028481b91d1020a418c834808101ae163c2da80071c220bac724805501b6412c05090370f5617bc83786790056023c0a380ef20b239e42aa878302da1dc23d5c3bb02ee0154015887710ea21ec3ef913f237221641f4808f025e02d43c540db805616d407a867f0f56023a050c0071c220bac72487e3020a418c2c780071c22015406b82eb1c9200ac83485b50102023c3d387a523721f7c3da887b10b217bc1118fbf0cf211dc73c80a101b6097c15240d781ae387c77440d785d639240829063000e3844212904b082640dc2139059111241a43f285db08ee3e2c73c805704d2028406b8e569c3f041483180071c22109c82c841f203a050c70f44ed89da14e2444c0071c221f8e0778e5085d7041483180071c220bac212841f1cca412a175c10520c60bac7b5858f111241a42da8081000e384473387e30f4e1e948dc87df211221ec42c81930bde088c16286791f7e3fcc1528e350681399e0038e1100aa014c77481691cf11f8e4448081000e3844047810520c60bac7b5858f111241a42da8081000e38443f1904b0cfe03cc2f78e7910ee1f7c446c8590326088c16287cd11191f8e082906305d63dac2c788890fc640dc04080071c2238647748465203a399c758814920b210d4279920120dd399e0238161233a0b1441791429c33001c7088143028e3ac482c81610f6315540b942eb91121f8c81b8081000e384402482eb1d621ec473c80531cce0524047814320b203cc7748ff320963efc0f887e5048a3862733c7b11cf2399c7df47b180921f8c81b83c302fe01cc054802705d63ac40038e111b1614e408587b085d73efc6c58245247e1f3417582dd04f60db40b58ee89ccf001c70880530092041483190690f4a422473d8f8b1caf09a41994889800e38446c58031005a40748c98eb08fc7001c708805920d2041483185b501022224014804b009240747b5858d1b6241a40829063000e384402c85b51cae04148318fbf0cf202040038e110fde1f8c42c8ff304460aa41528e3583ca097c1998f8a9113001c708805920d2041483185b5010238d473c8889098a3e2c41988370fbe21ec7338fbf1cf63dac2c788590bde088c33c8ff303ca0aa273dcd8b03c2093e1278ff29ccf0f8424180071c2200c4732c465203938d60038e111c6a00bc0168f6b1d6205848c882451f7d38d671a901d1cca11948254e65800e384402c9069020a418c04088290b0e163c7b58fbf048a0694731c1f11fe520a62da88289c6b001c708805920d2041483185b523d604144169062911b3ac40038e1102863982082c1051f7d195e0b091908cab07e42d1865385ca069a2b2c6530aca1952082ce33020907462e0802b01de2232082c10503a10c6620383e6820b0c647b581051c6a412a082c3ff000e38440828e490056195c040906901ea023c3d390d11cc639ec80e4e638b36) (q (ReplayFast.packedGroup 6 0x16847f2488986f62222719c3851c65055e02b8e568203055408040a782ae029a15bc17d056d1f0e1de87c288c30ef423047ad877a1eb235dc39d0d7547961c191e4a0d307a48345219883a486284bc377212d490e3df91389ff73fec38f87231fcd09462d482508f6f013c3db48ab80f222aa8b1c04f22c548fe399838f0ea618e431385390972161291dc5d10e313ae675c822ca19b14f41bd85190a9643347b041c18382019c1035239824a059a70fc3830a7e1f4c841815d1c3e423a8c4c1bb23111aee2a286baa46315141cc86f51e3a0d0a911c3a50ed9488624e8480a4370dcc1d65215874e03b40b7520f88fa14e4906c5d709ee0ff2904c5430a954816906846c837f06fc3308604a3fb1e1486e51f78a8214f42a551f1827e221a8f7c49d0ab547b6840875f0eb614cc18080849ce7152c739875c85170e8414551eb87561db28f3c6631d11479629f815ea3bb127423751d382be47463ed88b90e81472e252855aa39314742ad51c58c7a434a8dfc49f08dd469e08e916ca33b0eac0b74251809209440d4430f8b7200c42c68513244a450a186c30f069a0c32199c0570665465688080baa31b01a488251838a3614642898c44a2eb13c438b51658aa61dea8afc2cd032545360328828a26f4344416512f807a462a888d15f0369442e24d847ea1ff07f492050fb8836463202fc59b00bd43be033847ea14b0194852405f807a017a872d1d3059a20ba852c5c72149438608c815aa1b743843a041a58092069282cc59d20b1431e3a2877c9deb013c77a50c58e1e0cd2834c6a10b9e41a20d2c5a904a206922b1c5cb0ac538c6350859d1c6141ae033906a9deb091c77a50c187fe450a121c3ff048504162d68104a173422c89e50b780b2209c89f83189cb31aac0fe8e58a14746548a1508d8b12076c2f7508783b201ea839c53f07061d02726c0791c99036e212858f03ba036a837c7fb103d41ae036847e9cdf103473750698b3a17fa831c3c308f9416634e85fca097439431f5037809a135a14ac04d05294076346863e9fe701641f443eb8fde20dc1f54fe5888e18027dfc0450082134a7cdc41f2285073e2e781ce9f2f43fc1e84f8ba37606d27c0d165011d3dde2198431040d21561c488549edf188c31785849ed7169c2d284d09ecf14ec7334f6587623d8e406881c9ec314f4444413d827204f401342ef8966147c269429585de0a527afc3c108d53d7636e86e30b093d6e2a1856b1ce6152a7aac5410a8630da7a4c0c3004d3d1e29e8f388ad70e742b54f45871e1ccc319849f0ea63d0e886846a9e8314f479c90cd0a953cf629e8f39219a15321f9c7c110cd0d1e2f883f308a908d60648166846308d41a382309e530a747944f3b893e120279cc37f0172057a79bc3ab0f053cd68058df9080e408a799c419082e3832797d0111bd2109480d4f2983760a42793c38f0e9d0d8e1b98e90852b16b40d44291852a0d8c1484f258c6611aa791c1bb06613c7e3bb866507521dba78ed0790eb93c6e14981e5052d3c063fe826a9dff14ec4204efd85560db21fbc3f708fd3bee2f48fba8f431e843954ef99f2e1d147cd4ef786f2062416a4ef58b52069270fc1111c3d3bce2ba91dc9dd31cd48804ec78e4e1e9c3ae4ec39e323f040d1c5a903453b06398872f18a93af646088b30bca3aee29387409d730d541684eb58c8e1d6a758cf4f09053a4e2d685a90ea515ae2a1856a9d23083c1194e8f871e434a746c34d05a5229e320875e8f431e844534e8b8df60c2a0e2c1c52311189631886250b0939262a28e489d0f0e643ae4e85862213a2731c38d0eea0e94869876d0ede18a47314d8b871a362a741c19505e139fe323875e9cf70ae417a4e798f7e1cfa733c3af1ccb42543a04e638ba2002a730d0810ebd397e15f8e5d896e043a728c1d71eed393e41188a69b171de46c54e498dea1d7271cc5a9034d38d61c1853f0c261d02719c19505e5388e25985009c3f1b3c17a4e198dee3042708c11105ed223e323888e9b1718d48694549916e205c2a4488f911e1d7a671c50d0a9d2236840875c911304640ae484f85f20d9c12a47dd8dee41ca3dac7270f4f1e6c46046bb8e061d7232ac133061517961ce856b8dee1d722aec2c9010907362e781cc8623213c46242eb8b5a068a0d0c04d03410a2e0dd828c849f168c0d140bb887e47ba040c06f210d001e7df80071c66093a003c00701023daa050c071051502067df8e63049d001e0038e1120c60bac81b84130b7201642c7802f01760284040847922b60f9c825883301ea1f7c4468e4885d7028423d8080849f0284040847b049d09ee13887ff06ad093e0038e11049e3dac0178081014202ec175827b0fba44f41118fbf05060a8213dc27b206d0bae04080a1049e3dac2c790631f7e0a0c34a82a684f709ec0508081000e384423d90370826418c04085c9000e3844206831105d509ee04080a1017a388a127cff301420d0413d8e608177028404080071c22075405e8f8b03ae02ec7b540bd80e202f205dc1d50102001c70881db20c63efc2d1927c8143001c70880a11f1602ec12781d70caa01347b5424f9fe6093c0038e111cf2014c2b5901d00621aec04787a5211202847c5855d036e0bf43da90630b1a0cec7f9824f000e384473c80530ad6407401886bb011e1e9c3ef80bb058a) (ReplayFast.packedGroup 6 0xeac95092a7259a302438586c7186201f40998513029e1f2c3fc82332577049c96541bd837a0a74332817325760cfa908c0d101ed06f63328b7313a2275494786130c4618bc8e88afb25424a9c90881bd067d47461c0853f23a249fa908c3a90e6a0e1c9084f49800e07042f085b125823d2434792c89e93184c1bb84a30c4618bc33192cf0d3a0d0c40d90830e7a1b3c0b983870e6a0eac95090a921764b3495386c7067e024c04883d3024e135c0b384b71e914b3e35b85f925654b361c390bb22a342a48a88584a59702c40b352c98d463a22963c6cf05f14a9e38692a6a4234b1c0b380c301924842963c38721760b64091811d06da4b1610e8026837b06f40738290a583001c0e085e10b62128c33192c108fa4b14150833705db11f41f783ed0e6a14e41d582ed0ee14b16359843108d54b0e37592a0a583198c88ec0ed1e751b1e2eb83d308b113de39a911d0a72175c36384f70e314afe10e8296a5770ae41d48735070e0db413b816f249a4472957c04b08bd037e85d80df06d94a563d9846e9937012464d51a7872e469a935d0af068549063db82f88b6318dc2d8523b8576047472e51a7872a2e8a845c12705f1411615e836c8b63411433185b09c6f15b42b487188b63128c831829f0756479c3b886a9249a05bc07487351c6e0e1485d833f02e60ae48fc87070e1a0db410d8585211616c41748166a117086c1c2886d07b6469c17c5065a4d60be2822c663208a4a542f985f90be21a9c8319064a10f0db485d821b0b0941961c28735075642ec832877104361614383833ea0cb0e14957504589461ad27c6d0a922d93e160cd9103012a11627b6cf85210e411271bc38505ae38da010c0210281178695d8c39257e2dcc30d927b15f617843c290dd054a3db419b8e890c1618fc2d2923a9edb30e459792410b3a3bea2f0cc390f0a3f0415482a503f607940fe81f103aa097c7098f8d20ca3db404183330bc2422c0c952bfa57627444ea873510e21e14315863b23d63a2429c85d10d8e1612920cbad18722cbc15385e91f7603642fe92410b9e44547bd81ad18114af6033919c839701ac0e552bb86ee4ad43098785251a0d0c40d90830e7a1b3c959833702e648ee1e9812705de135c25a91eb24763a2295cc0f11c854ade1f08454a56b126c16e52b3a1ba1cd419f817305720e941c391eb1d120db4926860f02de4ac60568220a55f0954956c2d706d94a861d58770a533049c0b345658ce216120e0c00717f62f840e092a10c264a6431b8b61095215945ca910710361fe41b192ab816244aa2b2cbe124ee199412f86790c262f841bb83ff0e7a1b541e98e890d463e3c7cc83c9104e220c2b252a9a4ee1d0294cc61325314a9e3838584a543001c0e0928f25414a960968513029d4a865fd8bf90f0a4a845b0861b1f824a8e86e82a4a5432fe41e992a30bbe4a840b98487019a11ca951cbf91fea3fc4340849b1fc54a865f08343103e1e7474486410d0d4a7e25a84d0a4d3126c23941c197f62f8400392690c264a640e08b95220e206c3fc84a90c6e0f4c5b08363253b02c423641c18c262f841bb899b133e19941d4834310361fe484187410a7e2b9c31b8b6106820cec2fc829d03763ca4147820d06ba0874119822f0162061c0b381c121cd4a6e1ca87bea5332f845fd83770f0a0d0c40d87f921061d0429f83d315ce126c86e846d172a02c40668e9116c149a65fd928f17f21e1486e887116c20a9493452978cc61dc294ac4a90d654a4e24d912aa50f126c2374e8b8716033412c487182e6126c330c0cd08dd001e0038bfc83930e8c1b6400798ce30f43bf80070c2621c463281c910360d0a0e4c613187a0ddc5188a2d0ff2420c39e87410d9e14fc588863707a60e1c09381671716135c05880c3019212dc25a823306c6009c7b7820d1796039c33081c9074e0a5a438cc3d06ee21c41a1881b0ff2420c39e87410d9e14fc5888387024e4a2c0b382f7171602c492b4871987a0ddc5188a2d0686206440d88090ff2420c94387410a7e0f4c5888387024e4a2c0b382ef09ae2e2c05880c30192316c25b823110e23a440138187069e0d545e580e705f20e9c15c816f184604b47455291830e0be2003c007251f12a416ec3d308d5001e00392910d9e0b749475291987a4a3c9458b1124ee423a947cc651716186c7fa5277917241b64118342800f319461e83770686206c3e99083250e0f4c003906d1622049c26c844d08d541b61e9853f02ba11ac088844d09b1001e61e83770686206c8418c6507a64a1c93b8337251a2e2c30d927b20ca41b4588871f024e001c1778716a51b05cc945c385024e4a260668166a4ef31945a485e91b0e3eec1549277054d4a1e36782e905c6423c39e8b110c36059c0668b8aa50b02c42375281843a0a2a93fc53f1e7149f61e984d8a4f7211c29f90bd1e710b761c28d411f3e05cc066816705ba0a9c719819524d70d9c12d42dd870a0e9c10b909d05ba096a934c61b1f81498e12b825b042e0a9a92fc087029d495e0c38230a49f04cc0a7524984e21ff440c52458cb6197c2c2515f89461ada8a6c3ed0a09223e1cf888e9ceb1cc473a430f880a0c3a872c40b229916662cc90e4a18f1a8c863508d8b7642327b3c3771ecd20a620588289cff0e7c73f41bf853606fa7f2c59922bd0c6602c83189caf))))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c39f85270bca2e8c15c83a3263d4bce3fc92f30f214ec6179836d030e083411753af8b1243929d6cba3057238ca9d5ce7102954ea60438b46a5770e1c95d53a78c661d4a9d2c73322014e8e3098752a74316a485f537fa6fe1d028f6c39f0ffa47b29cfc0b126454e7630991bea7370e641d95399a34e0ec29cbc08702a14e4e724939286130e6c840880906120212979c2ab25e608b29cad325272744045bf53918dd61d6a9c7c06701294c7e724875d177e1bac98f538d88de4e2e235804b23214e261ce8e491a824cda84ad095211d4e1e15c931ea70b0e7c3238270a707123407e538181e21a128a5d14b03254dfe293875ea6fb04fc0b7537b8bae1c529bcc39b073e308a363c6c724fd1d0e3ed8742a6ef2c4405c8b8aa6eb127c240865f0b0a3dbc2d5846aa6e714dc26945b1a15216c29a4c5c926914da610b829904a94d8e33493629ca34da47878e511b8d4da69b481db03ba3bc27c6c13b026e3e3244cc3ed0a011f063e088990d114bd639991eb1d12174497a5371870a18d49b7c6e50ea54db637b87269f8b191c7e2531987363ad252cca59263202529b5cdcd1ef6075c78c423f870a0b5c11f53699b5a07646da5367825a48529b2c5d50ced4d8e3378f5ca6c30304057535f987a1dfc37b8fcaa1370e0c84d46258c4a18442c24f599eb24a829aec675052d4d6e0768296a6b31bd460d5357880a37aa66fc38319bd4d560438ddaa4a349448ed8166a6a71c3c9505321a64230a295ec06925794d4604b803f25314c361c1930ca69f3a8c0a18ed2a3a70e0c29f91d28e8722e43a1423f847e0db29a6c8ad21021aea9a5d26102dd372685480269b3b36741348dc8a693172c3b85347a2021c5a988d3111b7545c615c917106694d161c2824505ca059a9a1c64109054d062e58714a67f12342f38686a67b47941db80f6a6770e7c7245339810e325a99bd101177d4cd624680faa667043c29b836c9b6f06b46db5331811230a2997c5d11de61c52996c80d061945e60349178a65738f46e280ef1cd54b265148a250222048c08e92c902954ca618588090f9145c68b89298a64f1bdc3ad53258a8a39fa991c61308dd4c860448dcca13b0e9c84e50e9874e43a298fc13f065d4b963208dcd03d608047bd86b704d24b9298ec07d0112081c2fc8c4ca637460c0a7531980ce05ba98bc3a50e1e4a5a908c51b103e20743de8e71029e049c0968167233a02c4908531585560bc259bc08701122cda989cdbb0d2a4c466d981d91c194c3e1ca83b0a61b426c84792c782224b1a439c3ab10e54c2e15d810305e14c260038089189d4c1e1bb873ea60b14cc3ae50e98cce43a2981ce4301de39b2980cf5102b53ad637b8eb486130c243ad487190e208b297fc195053e095a97ec66f0b094bee1b68187041a08b2176c49b05d941be90d906f06c54be61f68456a5ef0db48ce860f8c1e4ac297ad0a90015065e0cb82f0a5e7061c17952c18162096a439c87325824a82978c7350e66319a977c6630edd4bb631990d2a50b127c94252eb8a4e1d7227bc665093e13da88ec66722394ba60c285e099bf420c3e9853f23ca1d04058861319bd4b9e3c28f9e8c4719d431152e5890e03ea970c73904360db28f6d1ed04d94b4e9308f3aa59b1dfc7cf52c9825a4674930c0e92591483e24f917f9e7603a49074f998a7e1d02184c35504c60c222f8c53f07061b1c0ae456d81ce49820e0c5f1000e07044e889d50cc64a8438687071ede4a3a0e0c0070ada07027c2c123046915b61d587350952198c950847d07de0fb438c856d0af64b340b94871830e0bc2363d0bd211d17ce068919c8be345fc00381c1037a21c496981730cc64a8425185f30be211f42eb83ed25c21c622f8c3ab0e6a0e1c85d91a706ee0ec440c88090cc64a8443986eb0946418c39782ab057a0aec971871925be17c41f78f9909060a8407480e30d8e009c04982088be7469c1bb83b110320eac33192a10946418c3978f850be60fbc23e45f38e6a0e1c1b690bb0be608dc09382f08be7086c33184a325c218942f985849f0b0eac39a83872176479c33192a10946418c1b382bb25ce0a7c35186a925ca0fbc24180e901c6009c7c280c704b54b9e15583ab1012198c95088730dd6469c972870b1f324b7a972c2bd09461c64971c3ed08f94b863608e328d8f07cc36352df977e19545d152dd8d9e1cfa7cccf991a123dd41318084a5b7049c96cc3d305dd4b5e57d8585041e25ea780c397220e083c7808818a5a7198c1d2873525421c3438381730946418c1c390bb1ede0b72968c11d0246009a27bc4f708f945fe4388007094619948714f4987a611ca2f9c5f30d6538ce1c3917e90e306f40e080071e921e1474487851c664b547cf82a7032a21c436792d090e30ddc8d383b31036420c39e861310e138ce96987670f0a1cd438392d5057217441c290bb06da086c7cf82a71c6642a43738584a5ab0a947cf52d38f0a47aa968c2f7259f049c0b952c981c6009a439d17d10e601c48ce52c1814221cc03a816ea1db04cc0a64f49a3fa001a366c2bd0d992bee4a989570b09188e1d492a1042e03b490a90ed1eb20a5a2f0c2bb004d16c61c2909d21760af42c241bd8382001c2f085b11e9206f48f3866316e612a494786130c4618bc34e91d115f60e1c5b98bad041e0e044e889d50e6a) (ReplayFast.packedGroup 6 0xdcc5e4820f03624c743c2411ba51a2e2461d8373075a2074738881f0f7a4aec08d80fd01ee0a9424380d123ce467434c812d0906053c1f6851318b10ace1c3818705ca4b2c11641b18ffa0eac39a8e891a463494320808504e20aac068836d0f664c0a08dd28d18762e241b983ad10322074738881f0f7a206c3fc8bc902361e142fc92bb01fa0d8c24386130cc61aca08dc7fd17924a345c4820f144e288c0ea80dd058a3a246e68d231ef6349432081f7040202140d7827125923c647dd82b301a63a8c2c780392295020e06e81730b321d5494682c5037a26e490883811946469c1d6881910361fe408d808282ab1b443c4411ba51a0ad2041cc95041e469c1c0872f067e0754439838702b20b1417f80890106304c4f989ef2532049c0588363045a185c30e81930fc21e5c3e281b102360554159808485ff469c39788730e6a36d46e68c7d010a0bfc60985390a3612cc9008dc485ff0c0417f8dcb1b521d840b48d9c992b0e1c64a4ca3a51a16643aa80dd058a06f465182b5854a0ad48f34ca382e616643aa80dd058a06f46149331197a397428d87351946371488092009cbb4af404b4cbd870e3e12651c3871b9a325695e9350856b1ab434c92a10e6a45fa0d8ce95197a06c404282b50acd26e639a8b57175a2e8c5db8381234e0eb4044851b103a39c40a78133266d1666946817301ba0cfc3bf8f9526f216645c48c6718763084107873106e60eb49188819103e316484091ed0f7a4c643208c63137207940fd8c950112328c62649b98c824b940448c4d0bf2457a2ccc173070e0b142cc8a2d146230f4611800726120d0c627881d0a3639c40a8814f022204b4099816718b612cc88080c91cb916660b983870b3230244da89b924623be460d459982e63e54969820f251a0e04397937901ba0cfc0ea877f070e4b5c15281fb03e216641a188191036420484185e50a4e14cc39f80850d9e0aac8454c959b76325413480851b420bfc0b48daa8b331bdc24f8127263e4cc4044808307a60bbc235871725e6184c7598f73203e166439e531f992e4d1c70b52d78e5e4de43bf80dd067e349c69192d70686206440d908123da021484186bb0c82191c155931f26bf440462b531f870e1794293873f0e821b3c30986b103f2422a96bc77f1a4e4d1c9af52d38e5e3e549bc877f01ba0cfc946838717162dcc9c48b6d0dee0ddc1a19231103220745bf9299024e12cc840879b08d2135498c85e50eb614245c385330c821ca418485df05561ac40f882f89f2b0e1c4bb897b17962eb49188bbf1df34a6409384b30192030c09e91011cbb0da41b2810f26951e8e04f849b1f6639b423f80f107e2476c72140dd81ba05cc96987a290e3144c5df47f78a2630c23d1c173070e0374399931f075642ec94688710ee60a949dd93ad0ea6184c3d18373234e486c40c881b1a12342c77c88090ff24ec415582bd0f22083c31c862725ae4d247ca871f1f3a1c2c96f47a3870e1d4c3098bad18120e6c94c81271cba02c417b84690556061c61882310df604cc3d187f6a7770e1c5ab8b7316da0e5c1a1881910121b943a99299024e3974155846916fe195637d865488d312cc23484d686230c4427253b9874642ec9be9261097614e20cbc3870246065a9dbc11102a14eb637280dca63f05cc438878301ba1b941c393a6a5a70ae472ec6e51c65214e738814c81bb03743c2887081bb3974438931f275a214c1cb928d17120dcc1d9881d0f36206c107817310a60dcc5148a25070e198c95093b701ba4b2c091811d25a54ede37586630d9e1c9c28d8513189a3164651c4a325c503763fc822d030e037417b816119454eb672e8755058a0704907c7350cc6483c9505211870e4a345b98b772422441a98fce5d0eaa05cc1c382c517922eb40e08bb7068648460449210a62b01dc23f52f391724bcc411939b18114bce45688b92102208c35d939b18614b5644081d105e139763bf8871a51a21c496a488185e216b417a4871a3ce21549468173263e39744408c67187a4b549468b8b041e0e5c1bb872f251a2e2c1c383ad10361fe406e80b102ce127c438846d06d2464a650c647275a461c7e3488182e64c7c72e928d262a4edc1b9820f073e1cc49cd88191c660aac69e808481bb1fe41c392f3045a32840c380dc90e30e1c1798871030e22048df53b782e6397471983690572302437b93471ffd4ed603b8140a62b0e7c5b98b8906ee4e6c40c90811a824e4a72ed31f251a05cc9c4820f070e0b1472e8c67187a001c9848381072e313c3978c3d0686146c40c8f9f1a7a37747f582a1010a07cc26693149cbb4a340b9931f2712397461d8373073e1cc41078387068634f440c881b010a1fe415593b390e24a6272ed28d02e64c7c9c492d50d9e083c1c0839f0e6239749cd881910361fe4841873f0e7a14bc3098085055646fc438c387016205844384e5d870e27544e8913326ea4a640b481610192498415d8e5ca6eb127c240865b26e94eb630d86471f8242fc7e353898d9e0e1c5b98b8912ae254c5c5839706ee441c40c881b2102420c39f873d0a4e184c3af8e7f0c822e1c24f9299024e120423580c902d24984261926ca63f2f2c98f8173175a4a345ab83732736206484093892759072615c81c8a63f2f2c9468b57175a0dcc5e4939b1036420c40c90810732)) (q (ReplayFast.packedGroup 6 0xb140c782d90f0a0bbc0e0930910e202249188c131836126c1f6827981da11fa0e0ccbd074e0e1c39a91eb1d1242ec85481c104f219c48ce84f703be04f438c487182e6063c177839501060d0c40c9081197a0b1498486bb011203b490a84f710de31144fa89f1027921be24d84810c824c9a177d28d05b21e140418b731872186c86e928d16e60e049988c09058a4c2437b8ebd024e0f4c86482ef0fee4bcc6188741026615143d1c52909d1063e001808302e621bc14e878503aa097c16288710f4607940fe81fb03e236846dd8e0d1b6601742dd858f036a1fa43ef818f032602dc01c8d9b02c2369a438c003010621bc14e878502e60e9c1c38ddd1a8207cc85d8cbd070e03b490a84f700d24c2c6e4486f8006020c946911d055107061d3838704ee0702400c0ed242a19d490b87f58902121424d8f4e838307041b647a3997a0e9c1c38277038221bc64b836c89ef087406180ae82471b3c7084003858a048c001833702e613dc06e80ad07320d0c40c90811c922cdc04392db167d13de946812300060cdc04184f725661e1433292a1063e0a4227bc12300060cdc041877f1b9a03b43d1400389ee020c86e80028fc3184c320937e800705cc0018083074e0e1c3e290bb01da4854736930301e605847d990a91d4632f424d80c3027a14940a48fb88007000c27bc77f010613dc3c2400382460cfc0ea8083058a37340f581f704023dec78c8fbb0b76163c12f80ed1cda01740da87e90fd61f7c3dc819300060382148c0ed052115ee7d9857389362cda148c66705210ad62bd85730e310a1e1e984d28247020c9468173070e048c15c83a1259a1cd41b68f9f0f0a0a1c15a85f28f8b1dfc69341c582760712091c12325cd1b8e3c08f9e8dbb169431f412382460d9c874808283830aec1b48185197a42a42b641238dba05cc1c3928d02462e246108c3b072a0dcc686921b06da206c10687f92765048e36e8173070e020c96687350cca42ec1b6821d03820bd4091811d215215b4013919d00ea0a420e0c0830cca4a841c3873506da087485d82c50eaa070494686c10dc615bc2b488810e32048c08e813d0ada05ba371c6c10e6a0e1c2f98c9521521b8c9a485d904151e5e83d875e8dc7343406f46dd874e020a143c761050d17ce1c39299024e4b522ccc5a90c7d13ee39c9226850f0a1c19642ff8cda19cc2c242d9a23a020a16bc13b01390af607690de856b46240b48f2883bf1cdc82241bd8baa466206ed3a9037a2cda056c087165d020e041838902e64a640418733056a0eac1c480ad05720db4946880126dd02b604182b5071205cc39983ab2176046c3b981df251a037417f83970686206440f87fd0f3a0af40b3811105d20b643a9836d0c2608343068221003202b48ce8539025a441427d87710c8209c416b80ef01e641bc3428b8685af0d0c9d5881c857b0374041838902e60ad439983ab2176046c94682ff03be0e5c19f88730ee60a9405885f300fa16643a98613100241bc1b682bd05ae02241038b770bee4d243138afa8b3317cc03e80b101ba020c1c48173056a1ccc1d590bb02364a3417f8343103e1ef419f88730ee60a9417386dd0dc60b6c2cc820706da46749a485fb0f6603443b880f90e32121c97145f381620374041838902e60ad439983ab2176046c94682ff06862074738881f0f3a1ef440c880903be0e5c3b980f701a2467409685990ea6184c400906f06da2db45c382ab029e0c2c183872304d21a0a2ccc3890e661b7416d836d01561ecc11087710ae6442438c42ff81ba020c0b982b5067e21cc94683890e660eac85d811b0ee60a9485486e50ea60bfc03e859902ce0b9416c820706da4d243068221003202b48ce923f2209166617f933100fa020c1c48173251a037415a83ab0e6642ec08d8773054a21cc3728753067e42a4400836d057a0b5c10385f72692189c2c242ff81060e240b9929901060e240b9928d056a0eac39990bb03be30241cd86e50ea642a40b0880106da0aac15e82ff0ee21bac2348c310fee04cc994814e85ff182c31c92fc85db03449be41df810605cc1c480dd12ee2eb415a811b0ee62f1c176834305720cdc40f8b1b0fea021c2f481df0dca049c94842ed81060ad41c4817312ee046c3b98bc7251a0a945ab8bad06e603745d191a7273221cc40c881b103e20243fc879d067e0bb417f86e52532049c3a993a308d208cc5df83550df64b7a17fc07d071202c407a816705d20b949d182070bbe1a22176d28d16ae2eb41b99399103a39c45d1808302e60e243729299024e1d4c2348bbf10e2493a08dc11b1d1d0ad604181b182e60e243728f270ea618cc3c1411b8c4e4bd2041c0dd251a05cc04183370746046c5c48bc918762d1c1cb8373010e0eb440f881d0f7a39c495d80f701a24df462c92a502dd046e94680dd01060cdc15082c502361d5495981bd0f0a027c59b93172402460c6e2411ba51a05cc06e8083066e0a841d182c50efe349c0d8811b1b9a4c2404392310567440459f411b87460cdc08d41b185422cbc0438dcd023732f452c4083a51a05cc2cc8083171230ec1b991a7075a207c40e87bd1ce2046c62680890a364aec0a780f7025a17ca08dc0dd251a2e245e4820f18760dcc8d383ad10361fe41598c2110320cfc4398387023606c415291e70d320bb20d8cb891876) (q (ReplayFast.packedGroup 6 0x27444ea8fc9093e4a5435b862f20e14b1696492c49c97392c964c38f25d9392e14f8b7301062f841bc8c3d18761b5c96281fd053e2dcc5d6820f093e27444ea92950c261a3c39e847d116622d43cd87fb247e08cc1fa80b11ede44cc72552958746127c23786af0192030c94a82d726960afc0b2816126654b160418be118761b5c4e889d51c230e8c6a08ffd259214e406480c3096e3842838d1332489413e24f846a9943146c0a84b37841e0de43c8489b8dae1cf23e7c6371d150d5e08882d285172014169427b85164b5c13d434f818e059a13dc173051627444ea808317c230f474786131e4e16945b98379069e30241ce82ad04f64854076878b067630c437b8fff0d8213f444d848484f72dcc3988c39175a0a9410786471a461a4c1ab827b0f3a4e021a7cb73187a3a3c3098f270d9e0e3c3998b3701062f841bc9215025a04fc61887f7247e227444f88a521021fe43e78e49029a0d3c08892cb046508761d1921501da0bfc09d8137052e08748738235004d2cde61c8c3d175a0a943238fc70c1619dc88085d118621bd47e5428b851605ca164c6d71f9108be3fc8791059208ba183c52f0e810b4685f860b166d0a2e0418c3d187632848278be10dae0e9c14c821707160df439880ed0516302419d839d055a34f418382d0a09f30ec5f08c39187a2eb432380cd0dae41c47798e4b0dd216ac9624e4b9f92392c7fe81fb1c2a4cc407a849b209d41c66c992c920e13c6e23c937c994330ec0418be106fa30e461e8b730c36328436b873d115a22cc45c88090f36208c90a812d247e04fc604839d0dee3c6a650cb73187630e461e8bad054a328296bc38d23894b569358888a59b0e341b652bb874a4b34334877090070eac39a90bb25aa434a168c37d100622b416892bb22714b5631492f484af184c12b50ed8a2643b2969c36d1d2a14e2966c585254e19bc3b852c98a7244cc26186e9258b16942384605853206ec1d086048f2f0e643cb52bf8872025a95dc613030e4da27cac12d1f294ace39b81c0a54b03b4145529186e24e6a874c2ad21d1493e2938840a4830fb422e523f8fee30c4913c6f50e4d484635c84790d6146663df90b2a2ff3d44444517b8da621aa8b8c17f030208128a5c47902dd437e5fe8bd50dee2e545fc864721bd44263998539215242d431e84b7098611c406580c51c230b5c9a54b378ad219da3c5c1331c211a1e1aa82af04e209b406a80f10f161a1c3f485bb036d29666338b3714b143ae631932518b143a639886f70611437e7e3932f1f9542566338bc918424c646315091a42a44040968b7f0e0642c2825c3950732308a3cfc79f06854116857815aa03f1b0438a4f958112052a0e3c1c7052d3e1624f86ae9ee717342c24f658c6646fa794c77323cd3c6e1d6909118113be61cb839f18790bb632390810ffa4c9413882ed17e1214e163822c844f089c16847d590a61f5275ec0b127393ace14182a49d2b12dc25a82c29c370e5490d460f8512183a183c809010a083490a80ed025a0a340d583069c230e74381917b0d750d862d2904a834f168c0d3427584ea0d826e5ce43233e3c626e4c61b1d8529668598bfc84e7010452c426f84e60d3c13744a989523d222a8c53f0aa242ca6d9cf652161368629f88888d2b1a547444d9d808204aa6cdc5690dd1016e027805a9947167c3744c9586ee31f684a83ac967f08340424b378a7e154645b85511111006e009801b01291d0e29f83830e86479258dc25904aa2bee0248e1a94470f141e084d0937320c49ac8c2290631bdc37d8c5a8cd70dcc11742d9874e43aa041c2d90006020c332c8010f051596335856485df4204743427786e608ca132c6130461071617a804d05e5070625a8538831f1c5c7ff400390aa000a06ec38926dd001e1ff84c48007020c9468003031e0ae41d0800702e60e1c0e083370552037497881c518cd0376003818f1876020c1d0923118b203b49be40078106063c1d082b900064a340e0833702e60aa41c380dd000e1cd40e2c66506da4a8413b832102dd03761d0831d04c9001e3bf818f038205cc19b808307420ae4001928d000e03741bb834310361fe40e2813f10de0e1c94c812705de02c417c853725f507160b9838701060e8415c928d02de09dc1b6853705dd037619b8083074220c4190813f1371001e3bf818f03820cdc04183a110620c8409f89b9000e28b49188a08800f4a340c781c1106204fc43783810d9e020c1d083370efe0c844dc83431036420c39f852702e620747388819210204dc0b4812d038a0b1451180dd000e4c6a511c3990ebe190414b836b043a42a465e8026937305cc1c380ad187a30c48b888718dea385a418d21501050bbe1c381272482135a0e2c18f010604ec90a41c19062020c0c782b9038a0e84001817305de06ec8c4829d032e0cb40b4813f026e1e140e088710b0615e4389487190e21c4c2c092c503bd21c62bb85d1257e009a437cb73171648c45bf42ef831e4a3415c85f302e5099613e816e83831cd41328e88831f000c041928d02e6063c5c48c2118760e541b983ad1032420417793a901120a7462687850382319c076886e8ce308343208f1a85df30ec9468b8906e630841ca83ad103e1ef440c908101064aec07e80f701a244743c28c63091a31340e0886f18cd063e0b980030106) (ReplayFast.packedGroup 6 0x68c3a640a5810605cc08780a505323e7c14c8d2705a102960528bcb02e6043c1c5827b010602941a1881b100a070c8e28c6683873be41c58bfd06e21b5c84b8613019a4a2408882d5030e07a412d410f82e609ec04180a517fa31941b883431036420c5c5821118ce3c9c747838f25e2070c40c83a7021e308c19d904b055a34f469f8085041a4b4a087c08317fa31941b883431036420c5c5821118ce0e3c5168a310376169408742118c36226a0e1c0a51716075413d808317fa31941a1881f0f3a206c3fc88190ffa0dc45168a31145628bc0b98bcb054a083c77c8d271a4634943c882ab055a308c1d1861d18ce0e3c7938e8f06da169430986db0c1a19ac05a8e910b0a4ac40c58687038639b409ac2691ef502960ea80a4816f0cec7cf40a5814a4b5c05b40ff86e20b4a05bc29104223e7c041817306760294399838f1e4e3a3c07f80b7037604d205bcf9f01060cec17e8d2306862064840861307323924880886f17e20d0c40f879d10361fe440c87fd06e202d41cc8731177e281c5058647166e41bc05b8686843b3924176421185220e64052834310324204399808304220cec88087171ffe20c47248c1a84230a940b980a51d1e3c9c1c7873303760a9409ac173074e42ec2d290a9021f44cc10e40b5842202d411940ff85220d0c40d8805103242040b980a51d1e3c9c367838f0e660e640418bf906e2392462b810f0562097c7cf833b05fa06ec09f8f7b1da63ff40d980610fda1f1c09a82af01fe0b4a158cd2307320d0c40c90811c92315c0418bf906e22e1c5108613178e41bc87480b1183e48e49dc410f854a020c5fc8343103220240878671183d043e1cc834310324204724827518ad029614881730106029408783430f8a1b8c40c90810ffa0ac4168c21707160e9c1b6833b06264852158c17305a21f14041833b05fa0e8c1588bc90c8e43ac7e3937d08f211ec0688fb31f5a09bc1abc48d21a90ac61588b95264a0bb68808bf085630ac4309822685a3020c5fc8c6306e24e6c36b881b21061cf43098e8b03d30dac113410f8732020c14c83431032420408782d105da42540f4861305610bb65ca8eb517a90b461a188192102043c14c838b01060b444cf899b172a4c945f891f12512038c07490e685a30e641a188192102043c40f879d103620143fe829907160dc40f4861305622f2432390eb0d061d6c8f8871f01a209c4944835506ad0ac61cc909683d30e2c0669289056207c412d836b03d10ac66a081e8844f0e2c066928903d3464c238410f8686206484082990732020c50e8bf91442318c5e38e49212e1b5c35c8c570c26307c70881f10e110296148817301060d0c40c881b210202943e286e303d2043c19d839923420ac47249215027e2fc2087c3990106043c5ca90df16c2083c1d182ec821f1f1484082271f82043c4598bc90c362d5a113c36105a23f247e386d70c8e2f22087c613021e186c3fb8b56821f0e8c5128a291792191c875810f1e363f1a0f4c343103242041cc8e4926bd029614883431036420c40c9081010646841cc82a504be089c0f480a5133a2fec5b0861b1c921cf43a08bf10da21b5429391010bca3a1c3af8d070de6190c72540a585220a941138083014a0e641a1881910121b6484b83431032202436c861b16da424419d8d408db33084338c6f7242a04b485840a585220a9411383431032420440d808323420ac4052461d8c36425a158c3a10732420c39882b10ce209d443742b19c920ac2113c2a504be0d0c40d9083100a2064840808323420e643988bf91436287c6318b87212e210430e86170a4e14bc2f28e87044e307c37980a5037641c472581fb03fa21dc7c48dbb011217ba369c527114d19c630d80ed0e821cf4293852f045e19c43af41e984fe09f40f281e903ce3fe473b8ff11bba19fc077867b1fc639142338ff481c30dc41b98b60814b020c3698f9f06860a6440c881b2342420484180a517f62d8430d8ebb01c102961a1881b210620648408f9f053206ec7bf82fd073203842938545014a0ac662c8275827e4852052c0a50e8103861d081bb07323a1c3af86eb0c823c8c13a8169052d029612f90811ffa06cc3f587b91a7a1cc430c86150c3625540768e4b1cee0ac402e80e1014a0212369c1bb1efe0bf41cc873101062fe463183710762206440d90811ffa097c0d987e92106201450f81791a7a3e7c14c8b8720e244e436c86d3045e084c72550718c3a185c113886a9ffb17042e2875a9c9705e48d781b2844f0ac4369822701092e2612682a49167191c7e390811a4e46841688fc10fee1cc46108b89041e47b23fbc61b27290c268408731260a0c22384c38b019a44041b5825a8d830dc41d946b186ee1d02148c173010609ec14892c9181230f437b8be118761b5c19d86b08d730df484090e90a661792358cfff1ffa407c3608d9a87ef12e429c410f88de0324061813d021e0d9429c84bb24c20fdc013410fa696058425d810f06d214e2318c5d722a50a460b9827b0c6206ec14e82908c634b249628e4b187a30ec31885f904024c82318c3a301062f8436b89d113aa41c435886130c6244e4459879b247e04fc9be86b90d6e491423d84b90e12141a35cc4a308ee30a4903851b0dd61c9a358c3a30d621ae490884a3229647c4292832118621fdc37a9060a0e3)))) (q (q (ReplayFast.packedGroup 6 0x86c2e683ef07ea292c5268489149e18cc3578b110ee60dbc524825714a5086e5a2853d090e232c467874d1642292c2448a4f0c6611ac1ee8b47216a1b6c10d4b47a71a1202590c7331196233c5904b458a7a121c3a687331196233c2e9835b149e12245258b2187a611ac31c8627038216121adc7330c66196c235912707ba4e9c922835b22a244a2588c63301ba291c976877314b3294c5248a3186e2095a308c6270c2128ae3a88ce2944318e43708752839f1504286854a80e301c40e74a1d873e15ea187c059061d00e601c8fe494370dec7b0409d86f23ae2037c06f0139281e29d90da90630dd441847c58a861f142a548b389e61f8244dcde3082e3802437c3810e7d213e1bf815e90633d440af47f7899611aa3f6c4c905e91f9e70f91e506ce41fa3f0c07707f9006600c800f019d1f1e2ed85848c4b145c2878aa08437161410d86248d73378c35c8e008f8b398442d47a78a863a1a3d1c543073244923a8d121068509560bf825485bf394416f8d1718fe076c678474d8a7614f452847098a7614f458246f3870e4a6215dc4b705751b8e044814e8db3107c80446d58512151c3bf863301b91b2e28a8b3c8d930dd40af46878d0e404c203902a84ab060c12a46c58d0e378c35cc4051bd91a1e209841f20051a0e1bb939a8ce3051c667466b86e64e6a321c1330df63b8a30ec6f715e517861c48f5d0ea515ee2a18e728ae70e1c97482f505e605fc968447982fe0604104420382fe080a15dc2bb238510a61c2908684070604101435da04240f42098df686af0e14427433986ea0dcc1bb8ace864b4a9c3b842df85be4ab218ac735057249e2189c36706ba0be2144c28905db151c0b942eb86e60ddc4ad42d58a764c1a168c387217617841b642c38c6e127c33042bf86ee39e2159cecf1b8a050c74f42b1902e153a141c66305064a82148c5170112122c214428385064672144c3870e6a0eac33190bb197a3cec854816924764982141c4850902128c7a742738a821392010c019004109862408539096a0bfa12bc399047741ec72442298ea21d2c869912706b219bc3b742278f4621020f4d1270e9d071e1c187d3210647947cc80b104ad068613087908237167485f40c78c26198205bc5ad0dd102961d2876e8007031c00182110006031c05b811b03aa0bf40b9838b014a04340638e890c820eac8f587351f3e068418f8321062a3dec8ce836d01a2083423c847b047606267d983571f59046e0b98003014a031c74483ab23d63e7c19d8189063e0bf479f832102ca058c7bd8e431d4600cc08d8fbb0402373407a914b1f65046e7698ea303aa46cc3f490d1269e05146e68fb903ee149478c83ff0892163c8a18fa6821b0eac39a838f2176046a063c0a507563a248f581730e6a031c15382a9042e0a0c1c5836d02de000c0f440c782e6029439a83ab04e60a641118e8923d6000c063833b10e63dfc113919d021a39140ea847908f63f8c7ed80f51bba07cc0ff8f2d038e3fc2063c173014a1cd41d58273071642ec08d800305320754744864123d60bf4113919d01a2031c0f281fd03f647e418a836d041a3d3423c847b047608a414480f5091a38ec86a8e4685133e1c82490290826435211dcc3918c62f1c88383972491031e052873502e647ac74483ab04e6000c113919d1e7e031c72282fd03aa08ec7bf847908f63f8c7ed90d507fe10242928fea8477079c6ee847901ea3f8a063c0a50e6a0eac0b9838b2176031c8d690a9057e4982113c38b03d20db411d8226838f00d420587e710b104368d68539021a071a13dc321067507a619281e884e74a8c052424f872a36ca114ce0d1bfe1a04709421d88f611e422a41e98212071a0c4c1a10311071e36482c283431cd418a832106da0a248ce41898e6a0c5419092f682970624597410f8f4e1ca2056c38b2511029608781a1071602b40528b49187a0d0c40e8e71010e4a24088814b025a485411441a1821e4b5c0568b11010629645fe410f815a02945a4808317fa2e2c0c481a10552071c1c7810f1e31071e5fe8b49171606246328dc918cd068604180ad17fa02945a48b8b03124ddc1548dca815b020c05680a5164206840b98087043a0a9c0f483a3049d02b60d081730716020c05687331e4e3a3c2d286290452085c1d3836d21761b141d3921501da42a4084858505fe071c1614229814a08a2127c3391f3d08a6153808304230d047cf40ad842205cc05281a1045202b49d4839906e20ecc40c881b2102420c07685730cc21f84240422982e6068410880a5010608761c59289074e085c90a80ed04e6040c64b836d2176089c85485390d9618ec16182ff06460a5a108c173014a068404182a704220e8c19c86e284230a9c0f4c38b019a4a2472182731b9a03d42bd41c38716031c91c41a1814a020c0e18399055206845b08d2724362064840821c834302940e182a90732020c1b88d270766206484081a102e60e3c0878f1903d206249c941e99c920aca0d0c37107320ecc40d881921020aa46938731010605cc0f493931a4608445a381891e323b0c6e582eb034208a47e48ea305961e42108d0831a46186c761873d059a08bc751822502c2390a0f4c2a901062d145c381891e32068e0d1919f22c611c20e1c08317c202940418b2f055230e45b981891df6093c78c410f85d6) (q (ReplayFast.packedGroup 6 0x1c7c68141f38e6e1cd49bd40b783e607d40f880b718fd32ce6438421191106662eb84f10e2502de7fc8199016e104c02b91cc816f066484488750fd243447fc85bb03ea07c40ea87370e66333c6598e4b016e3a7c2d783c10e7205fc75a858b1ac635e431887231b29392e8438cb39ffa42147258cb31a9e1c946a34ffd8e6e1ccc05b846306d60d7c29b846509aa09647fe4ccf9ff207d40f8817f210a333c1e085af2121428e2c58d1e9d6b428c2128eb50bdd428e39c8d591ade18c48ab4ccf83ea06643f490d11ff207c46679087a10e109484ac41f1a89421e3b18d0e999f07d484281990fd243447fc8e4b19661ccc39a8d570aa61dfa0cccff903ea07c46678425083e104c84290870332343c1e0817f2121364638f8d90a1231ce46888d1f0c624562843cd0f1a26458c7fac36b06be3fd2667c1d503ea07c47fc8ccf20ff16ec02b81b705fa1cdc39a8d0f210a347c843871f0e4a348468a871522ea41fc68850878b1a43e2842c7370e6602da667cff903ea07c40ea87390e6e1ccc0bf83c10b5e33043188d210e3e02dc68f4cc1999e3a7c2dd80571a2241fc6608d1ea0ff1ccc39a858b0e3e1c942f78d211a2a19e42e88d271a361dec41485531a25330626784c91982052468a4ccf9d3e015c43a913f199e346c2e992671a21333e0ab8cb110ea44fc2d783c10b76015c0db873902fe05a466791c1026634847f986311a2141c63d2913f221e307a7ffc7370e66359438f8d63016f0b9c05b4ffd85ca458a7fcc1f503f207c468b4ff588ca118c12c4cc9829233227f2d0d11b913e6e39b87350e261c5426d82fd11153e6637a8d989ee715646b44f239e9a359a445c88b183d39e639c873707863dca69dc41300b2487a2ccc6a50b3133462c68cb3883e48a264cc7391aa2350c458c3c30c610a5667d81491975091e015802d193107d612381f3190233cc4588d291d3e07d469582950b9a174c69d820b1a6234d46688e9f0ba634d42e68d31196639e273bc71f1cee3aea73cce9f0b9a34c473c8f9883eb3c8c0fa8d309e4722c46948e9f03e6320467980570bbe104c1058f23243e3e668468f879a6616643518d409e4719e42cc8d330cf61a0469a8d411a5a174469d8db18e661cd48b28eba916333cc0f988b11a5607d41058d310b1a07cc64084070b8e015c0ea8db103e632041878d2f0e661cd433c85991a661a046a091651a5907d60fa8d0c91631ce439b817f078622c469885a31ee522c6679824703e6320414a8d3b0b8a0f0c0ea85df083e082c45885d31a6a32cc8b78cd18cf219ec2cc8d32996721d48448157196522c639c873702fe16140cc8f86852b1cdc39a84fd0bae1c4a123c1f303aa1cdc1b2873506d20cac68681f5190233cc6988cd10b76091c69d82951e4634a47cc88b11a56175c0a3871d09e234ba7ccc7370e6a45bc33c859911763e6469948b18b76015c43a9089227e22c48b54f2383e632040fa8d31052a015c39c817f078216bc3188d2b243e3a7c2e88d3502fe0f0439c85af0c6234ac0f98c8103ea34c414a81d51f363c8c69b4f9b8b76162c87285ef1a5a19ec2318d329e47051c2648d2e852b107c2098d291a56175c74f424783e632046688d0d03ea34c4123871f1a6e0a540a18cc2848f34340fa8d3119e6075466891c1211221d42dd81f31902091c7918d33084a49ba7c3c7370e661c7c05b8d369e4734340fa8d3119e6075466891c10fd243440f98c81048e09146998ca51f0e34a47918e79884e39e2791c58919e633448e0908910ea1bac2dd8f230bde3b3c7ccc67b1a693e1e01585891f35166639c87330b313b3e2e98e9f1d9d3d8639c87330cf219ec6468599848e16627aec475191d2e9e6ba841319112e865d086f5174d3d366ab8407192d3c8e6798cd11a56219469d4f1d9e3a32246ad84071a8d3c7678e8c830822350a78ec403083a321278dc7370e6a4d02771cee31a8e105c6b44ef99a5e103c6954ee3883610846a24ecf88ea3512761cec30816105c6a14ec39ab210146a24cb382d232ca75dc7231a5d07ce0fb81f31a193ae668d867f1a253ad633f8d110ba6346a74fc7390e6e05fc1e085af0b0939e638f8d2f1cef132469b4e738ab21dea732c7231a7539866ae8d49080e322a725c58d0b16353a24cc59321461262723c2e5233d39162dd911096af0e6429d8b569c77191c73a4e1f8702186c503432587420c926e4c0310b26450a57dc2e715f536ce6d98dc91be93846020913a9b9712242458a809b93401c20e90309b6736cc7048407202d36ce20184111bd134fe17e908922d534f60fa8c6298cb09143db4c63848a326a60fc5c722d12f2e1cc85451e3a1a0a5e4c7d321352f1e83d8e86972b14642a74b8b86e2186c9214b878a3a42125b0c385032a41923c5c2ad0f152d5e1bb912324112c86450930694570ddc30d8e6524351d36342879d10c1086e29e8a4904361d34399910114562932114c73304523a248f586390c4e19bc8a84b1187ea0ec2467c4bd0a710fd6158882086b7153c890939a84370fd410d84870a7a232c467874d1642292c2448a4f06b611f21fac21b090e14f43a683f50c6618f452784891622292a5a3c66f08f92c465888b458b9211f2588d12b07a6116401f919108fd0fd610d84870a7a11ac1e98a4b0912293c32f847c8437121c29e874d168a) (ReplayFast.packedGroup 6 0x6e40cc4ca7992236548468cc71a05326684285df1ab61c8c3568e6090af35ec34f8d9885cb20b42cc867b0b120cf40828d431a22321469582e521a221dc8468cf7198e3ffa172c105016e0f34653824515f6467c6b182e524e23312416c33d0fd616a469547eb808601b421c87ea8373322421a81b88f633f9443b465188ee32ba2d4c0b70a6e447c42b84d08b330cf42d48d5f0b3234422d4c7e50b5235fc2cc8d168b5311d42d485990ca2166434f8d8c8ca335dc39287b11b1116a605b836b06ca16a46ac80b719e2076c7198439236116a6416833d02fe352c2d48651193120b641683c3020a1ce40bf8d1b1a3216d42d4916f0c6219e46908db11a4e1c8c730482d820a02dc43b90d11a32069464f80371059361605b836b06ca356687a8e4c90570cf46ac87e51ad620ac6bccd6f0e3e1c946b88eb51ad10cf619e81a6905742146964553a2ce11f219ec33d0aa614243d84553867a1424631433d867a34bc39a87331056154c19e8f230ef520ae19e8d408d3f1ab464d433d9056361419e869f1b31351e33c8c9b1b310cf619e882a998f1cdc39a85d9063e1c5219ec33d0d3f154c38d433da10a14dc26b869f020a02dc39b87350ca60b942c38569067a1c4c18f84db10ae331c6a48c8b19fa00c460f918b1065331e64b8d0703b63e6a415cd8507c2041405b87370e6a14dc6a38d7b210a35e44158cc70ca615a438991730e2920ae1f087370a6e1cd444b882b19f536166c28f31016e0b941a04f319b0a421429b84d68dff1bfc4354d859b0a3504791c6ad1a19398638f8c9b1e4509fe39c873504fe4d92719cc8d0b3231fa6c2ce611e3a35f47198d848ca701343294f23a10a35e278ec7330e6a39ca730c69f1aea326c6c34e33a10a36c66d88d409b0b1a7c64d8d5b9b0e353e38f8d9699371ccc39a91648d3f1a7c22687b118c714dc26847b1816e0a8c9b9469f8d3e02dc3d88602974f2cf459c864716311ec63538d268d3f069c05b859918c611c20d3c0b7034d041605b869f020a069e23681a508d504166a781050d3e3c7464d8ba7016e01340d383690fc60a8c71987b08d3f326c5d380b71a9e04141ff84cb1ab6119434f86029ab739846428d590846356a64dcba70b460ffc05b87330e6a14dc30186010b921a7c0d28c9b048a361423286b51e4613542ab877e9e47353c08284c91a2239867308c8708123222730c40d082235a26c2cba7016e0ffc301869f034a353c082846b0d4e3c8a34fc0b71b0a1edc236869f08e136161b5835f0c6e11bc3558258974f36146a78105016e39846458d5d0f6e016c208840d25162e9c73bc7b11ad536160828d4f1b06361473b8c85081e15546444e778826109c2aa8d5a9b0b04146a780b71cee32142028d85190539de08280b7083e104c6a18d858f6e4a3402d4d83a2aa321c2098d589a9f0ffc05b809e999302dc7fa87b6995335746a484011ad522ce21084091ab916b62d688b31ab610046b448b3882a100c6ac45ad9a8635142048d46820b0ffc2d688b3020916b62d687e5195235246698cc918c9334e3f28d1698cb02dc77a8c6508dd332665487e50b5a35241e1817f0e7216bc3188d8519a635d466487211b05332605b82a31991334e65487e50b5a35242328463016e1edc1b5835f04b2250639989411b0d32a62d68425084e2c5e05b873303321edc58b871f1cee42146b78d791b2e25047fa4b17878605fc39c85af0c6202dc3db87331af635c47fa8d991283154c356878483331cdc39a8d470ca206646a846518e3e34a48428d4e8c3f181c33d861e820b1f9464585e30b5a320c1e1817f0e7216bc3188c930fca322c0828b17190d041608285ad19063a7c1e1817f0e7216bc3188c930f8e31ec2d980b70fca322c39a865110fe42242f68009036e1bdc4a0410582fe16b464185af0f8e31ec0bc8e9f0ba6323c1e187390c62324c2d980b70f6e013c3f28c8b06d60d7c58b8c8708c611943288259191a201c30388110d7a32440828c80962f108464484c90f731c7c64846519d3e174c64780b70f6e088c3f28c8b06d60d7c231846504b232347b0922a8b5b05fc39b8739078616b42c285d30b6618c43e387b9082e107c2c683b907fe22cc6438c7b1926323c23b8c7304d231fc0bc8f610b3232343038651110a21ac35e8c91210a3202459c0b7236116b63dc84170836107c1ff80b7037246c464341b98b5a16a42c683b908ee22cc028807700f201b463b8c7b191232346488c730b7611d4647860704d206e475a8c92837305e435e83050ace48b40dc48b38b5a0f1c29b90370ad211dc1b287eb191222cc0b747eb816e026a3dcc0b70fca1ee464583ff23611f960bf85a31cf11ee620e841907fe02dc6b58d751a621ee43f28cd31d6a361492d8cfd060a0dac1b2847508ee360414b8cb504d2023458b47e59d6a02dc1b28369066a485472647b99d6a36148428d830d7a165c1dc83c7016e01dc3f284f30f5644c42d9847719fa360465a817900ae09a484382fd03721fa43f5886b0f72181c6bf81a5195203bc79850878a6e441426b46978d2e359a7fecd371ff31c9469747c78e721cdc1e187c68fdb132c3f641e18cfe346a05bc0b703c6078468641f58e6e1cd42ec8712816f07d40f880b719e13ad639b87350331392e43b90d119a1333e1e0817f0b5e1ce43188d05210a))) (q (ReplayFast.packedGroup 6 0x164e6ab90a88aa70f041e284d108d611b4367861301621d0a1fdc3c30782108c2089000867b00fc9574317884a1634018914322c20b9a17ac31723f50b9e02980f3084a023a0abc58f0bdd04161c0861b0a761d0205bc5a50e8a463a027c5d710d9010e0278043020a35a40ab8e9f016e016c69682e71ade1c943908d710b9635aa0d2c4df19ad04160d280b702ae016c08282e70546330c17a80b702ae111404f42f5829232020d2c0b7020a013c0ab805b05ce34ba082c0b702ae013c08285af0ca6055629b84d4820b02dc0ab835f0f6e0dac231846504b21ccc39a8d4101371ab4739404f809e02dc0ab805b06be0da43f6404f892a010c6b9815719921a7c74f804f0bb236640ab8cc91932055c74f804f0b9e010c05b87b701363fd46b5404f8086055c74f80b70f6e04147fa804f1ad6172422386030c6e125435a404f809e010c05b81570f6e04147fa8d7100b60b9c38f8d6e820b013c05b815700b60b9c0d2809b05ea110434f815502ae013c0d2809b0a12010c74f83c7020a2c5c2ee4105816e055c02d82e7009e069404d82f50d3e341c0d2809b0d3602dc0ab8441020a076c59c8c991a8d0bd602191571add06960ab8e5918c9026e05b815700b61edc9a280431ced013e0ab80431d3e172c027809b128235aa04dc0b702ae013c77a8e9f0ba2175c2c9869f1a0e364c0bc8157016e016c1738e9f0b661edc111809b02ae110405b81050e662cec0ed8155813e325a04dcd671b2e36341dd858b0c0e187c0aa887e809f055c02180b70f6e3fd4689404382ae02dc0278487034a010c224906b0135010e0ab8e9f0086175c24385d108f90b7e75d8e651af506e61c187bf20e5010e02181b91cca34bc0dcc1a502ae16bc05b85370371091e6888d2109ba34520dcd11f0679010e0d281570086112c05b82f51afe3bd468b4043890e055c0d28043016e013c877809a834b0bd40ab80b7034a06e412387e519a63bd46bf424782ae02dc12341b9816e055c0d282f50372091e6af8ef51a2106e6243815718ca05fc0ab85af0f8e0fec66781571d3e174c0f080b700b606e40bf85af0f8e177c16f85d507f60b9c17a85b3020a015c123808f237221ec85185ee837302dc0ab805b07f60b9c0d28c8519221f940dc8c8a87f7343417a8f86834b0fec1f084870e72055c1e087370b5e154c0d244958aae1c6a0d2cc7f0baa06940828cf10cf21ccc39a8d272506151c3bd41a582ae3a7c08281a50b32175467890f1106a20fc24a459987c2121c5a28c8a834b166463f85df07c2055c74f85dd05ea02dc02d81050e6a016416f85a30b521754047802b0349175617a80b701ea069668c81a5193d16a63d28d3f20e1168e17a80b719fe34040d28e6f193916662cc8cf1016e055c02d85df05be01641f082f5020a091c68c81a5193e03d47c08cc0848f055c2d780b7005a091c0d28ccb0ca634ca123c1570b5e02dc01582470ca632922ccc1571d3e174405b805b1926320417387b885eb0bd41fd8c7f090e010c0ab80b7009e4e3c23f459398ca055a1fdc157090e319217ac2f50c26121c0ab85af016e14dc632846f1a1a2bec19ec65309a90bd6243815718ca055c74f833d0baa0bd421784470b6602dc02d810507f61a042c482df0bde21d489f8d1121e233c21fdc15705ea111c68b42df80fa0dac1b282df1a190cf60ab82f5085e0f3217ac07d0c26121c0ab8e9f016e016c2d7810506d60d7c1b2836902fe31943fb84c905ea0cf43f28cd30f8e174c359868105be2ce219ec1570992121c632833d1d3e0f342e485d12402356c69043cd890e11f219ec613090e055c74f80b70f6e013c1e0817f08de03141e6833d0ba20fea19ec157016e1edc309848708de03141e6835f0992016c1b487f705ea319403e8e9f06d60d942c985cb198e0cf22c9c157009e0f040bf83fb827a481a1e6c1571d3e02dc02d83fb09e60aec881433d9a2e34446788d1b05be4eba0d3c51916ad055e0ab8487034d09f613e848085cb01b421e809a848b32440dcc71f0e4a324c75a8c88808702dc0218f4a82af055c4158599067a041405b81b91a8635741dc85930b460b943f19085198a358c9388827048a359c35385fc848b16cc2e485cb0b9e35846b28cf70c0e1af40bc8788837306e40ab87e510560914842894118c509163f28d3083731f9468b8157867a055c0dc8d431d9e35320dcc157105606e419e8245079a34aa122c245079b1fac7ae4245867a16a464241b982ae20ac19e81b91ac20b94842824518c50b9619e8d2a848b1a5c64d8d668373055c4158599020a02dc0dc908508ea363c12286791e3a364a122c2451a021ec48464245a4b60c7c6c841b982ae20ac23a8d3483331c9469b41579056055c172882d0b3232040cc90d1020a1d8c69441998b6a19ec3038105016e21dc442908d0c6233ca0abc2e5105a16d42cc867b0c0e162408280b7033221dc43a90d12112220c0dc90850ca2055c6418c91079a49c4638824518e9194605b8631a46a39320abd08521a216642c48105016e18c40ab8cf51a060f349388c9d197609161228e468c6316d432881db00ae06dc17e90d10b32041464c81f31b9235420dcc10518fe361467881db20fd06662cc8105033231fc6c2908d19e1066684283c30b32041439c817f1932329c39288570c623ad46638cfb211a) (q (ReplayFast.packedGroup 6 0x16842c291ef0c620ed4925849f040235cc2118c968c6314644f846059a823ad42eb8f4f1afa335c3028d870c62231492546319afa350431888c58402051c64b46318a6e18c23dfd24b0c6346d426846059e9e335c6a08eb51afa010c6778605192e48f468381d90b7601843188421083635cc6ab847508c611dc6c98d8d196e181c33d82691f1518c60218cef1a82181464b923d1a0e07642c78f4f19ae3ad46be872503e6365c17e91b3028a1fa466690d1099e0f946ab46059e9e335c75a81471af916b601f913a8b03005c0c087390e6e103c2018d871aae173c2d0858488cb010c6778409080635cc6ab846508c632ac0c88d8c87f7132c66643cd8ba23e6a1e2cd41002e07540218cef0e721cdc29b8d27013e325c0ee81d71b0e341c0c085cf20d216148da85a108d6396426843c382e21e121e0c4b30a3a1342187c48f224909e62d3846c82fb0dd4987401f8dea3a1a00bc017061e05f200bc519118a0f0c1e280170b0227a42d689e10a760f347ad885f13621e6c00f86cf0e4e1bac37a83fb139d007e4628885121616b44f0853b079a2174841884113220f041e28630802f005c2a387be802f231447089db091e153c42e908310b642042a38279003e005c4f487830a8639fc2b5896d136216b44f0853b020a21044a689910c0a428404a9339125d23163a883cc87eb0d0c24783f4879b09e41e183cd0a9d22d629e9209224220b2442c54721e521b6247854e90af335c2718d98905b0dd49cd47bf84f216043df8e889057150c73f47f7891e0e7c71d41359cda04d47e347ed893e11f23f5c11102b915f6082857d116d1f8e98881d703ba3e223ccc08901f917562868f4085eb15240824285850a0bd22a9c7990e810d8e20584251bbd0c3e13c87e320c509e61b1817d02e209e41b1817d095617542a9830e8fc71554187474d873220c22ecc8c50afb205c5ca43fb827e141a1b1c36304f20f041fd846b0d1a1a3c7d945778c2611aa1fdc49f04f10d8e1e0848708d6121c1e082790baa184c31b846d016216041b183fb147e2574333898313c20e6483743fb8a760fec3a04363890e0f0413c86130c6e11b40588581115a22d484087fb0aee258c4f48363223a26222bbc2790c82150c3af8399073e199c4b643fb86ee0e044a642798bb215f42bb867707f609e234dc74d0a9d19467998f2e87f70fec2aa90a902fa190439987810fc60f0c6b383c107fe1a6a1fdc30f02fa19442ec864107f61f8e2d68487093627f4502853b1cea0e644e44253819a094a13cc3c304f11dee287912c8ca7104c6f04631824e135a2c0c49f078618c20bec5ad02f915be2ef872a82fb05f449b8653058a23b4514856f003e005c2c08095010e1ba41a086d71bb11a1e0a88e71103a0ec20bec7e314521dec1e0817d123618dc34347e392ae1f8c4ea8a290ef60a744bd910713aa1dec1e0881b0ff21fac05884710d4a11b23f5c20f0ef60f0413b8613209d1f9640d921a8fc71f8c38d90a88fc7349c854477b8b5a23b400185d90ef51efe2d687848f73393c39547b7871e059a3d8c78300051e960d68f7c8d8b42bc0ae459386ee4c3a2a9c5930a46154a35cc3990af51a6e00f8017012e3d3234bc69b1d111a1e06684708bab0f04792430f8baa12ac2ea830f20c61a442ad45d58baa12848318651878611fc2be85770bb203b433b45d58ca20c3a2d6c733215116663ba855a861f0f0c1e0830f09421152187c3fb13920f0c00f80170b5a121c2ac90a90b32359c6be8d87012e0c3c64b45ad82e20fec1e1847f12220dd41e08169242a25c42ea85ad0a7e11ac51191ef0e8a27f22eac3971ea116b60ae81110b59154e4fe8553122116b61e083c509a50fee00b83ff003e025c1fd83c1078616b42ea86870d2d0ac615888b68d2f0f041e185ad0f4a1752343c6a71b6517563438411084e107480245ad87f61a5c2ea86a70b5a1ae22eac3c1078636ca2d6c3c307821754201840f1bc90fee1fd85ac8d730f0c1e086b88d2f15bc2bb83ff0d2e0f041e186c50bf6380234bc56f0aee0ffc1e186970806106c2fd8dee8d2f15bc2bb83ff0782378c1e18ddf081e17ec6f245d59bbe106c6f745ad87860f042d68de31bda10046fb45ad87860f042d6840d0832400a2d6c3c30782402420390208aa7154c0be85938b260f0c1e285ad0d2e155c2008d670a7116b6854859307860f042d684870ab217542018d668b270f0c1e083c50b32121c2c985ad0a71164e1e085570b251e961ff86518aee15bc2fd43fb87f60f0c1e086508d3f0bf438a45a9883e4d5a0bec17d0b5119463288ddf08123782328c415080637aa1fdc41d07f505f60be869e8be3194484d45af85720e14741417d890e0f042d7854f0a1217c20bdc17b02fa1e4234bc5550aae35cc85445d59ee635f22a9c5d50d2e154c34fc5510ca5154e34f85d50f4a153c284849b0aa51e962ea83c110ba1f4c84191e520e602c430992688ec7128c31847438fa621745ca45998e8615642cc47438782351485446b58aae404234fc4870b511a5e29185f08ca723b4041899e8ca342f483946318cc611f22eac5d50be30f041e28a2309a6177636781110be1175628485d48bb31cd485445d58b52121c2aa89f50782153c2d7c85d0fa6420c8f290730162184c23845a987823d7c23686130b4702c48e945998782) (ReplayFast.packedGroup 6 0x345a031c03900be018c035c24d08f9018e23e804319b605dc68d8d170b6a163c03581810e661f1c03181d503d6055c63f88770fbe01e401781931a1e16ac2d38d1f1a321acc3038c5113ee45ea03cc04319b6392c0ab406380f222ac29b9237079e018a035c06b03da093468b8d13082e343a126c1e503e907b67618ca880d707b40f281f500d6360c6b58c8b081a35720fac27d1c9907b668b8d13034a10942108c7f1a2a01140f582e480d7011403591e0834b345c689840b1a21018e24a850280bf005c01c87390e6e017c0c085cf03da331c2c2860320b246d42c385a10d221aa40218cdb1a3634646878d1f1a4205dc01e8607077216f435e8f971079017e01c87330e6a06940fa80630b9a14dc24a87bf092a1ccc39a805f03fa08040ea80430e6a34546788d1319b6346c63f8d190b82015c21186070b2a09347a78d21062e0d8439086f71a3e28042cf8e7886c305e40db89b318321fa4376886a862f07f439b8733066e328c3908d1e849b19c468a41a580721ccc39a81a503eb1a443be41a5807211f4031c6a71e39017e34e877c80730f14031805f1b0e09346b38d410e6a14dc01c81a503ea35f42088409192e35cc10085630c061b2c25584ff0a22316a0facd4100be361c462805f1b0e35041268d6700c606942d087350a6e22f46cc81f519ae141c2718b42834b355c20084031ae618c46be403980c6017c6c3824d1ace350429b80390b963c6c1b083210a0206941e6403980c6017c6c3824d1ace350429b803909fe141c0d2831703eb475c64b840d11c100e66cc81f500c6017c6c3824d1ace350401c8cd7076a35f42328201192e3d340a183fa88cb35041268d6700be361c03181f51b3200e41da8d7d06ca0da437b8b27066a173c1e6ce57062d0ed666b8d9906ca0da42088581192e341c19a8201060a2c9a01cc06300be361c1268d671a823d5c68386f722d61fa43ef803908ca35f201cc06300be361c1268d671a8200e418bd1ab1e9900e6021803919dd07d6031805f1b0e09346b38d41008633bc26d81f51a0e0d846cc84dd0e060c5c6be916b04021fa47a687df007313242658d97007233321b0c7370e6a172c389431780be361c301824d1ace018c26d84dd1afa14942528d7308fa10042e48e571aad07d626d8f5703ea215a031c05f1b0e350439a806309b60c5c68381ed03ea3e6459e43179a82017c6c388c5002e017c6c383171b26172403184db049a359c0218cef0e721cdc39a8931167a16142c385a11aae44bc3f4916b05fa1c0c38e8d98862f017c6c3824d1ace19040d28d27076a42920d2c05f1b0e23146a0406380be361c1268d671a8206941b08d930b7e018c41c922d062e341c03281b51a4e07f41dac25f0e6a2e9c355847c862f14dc18b4063983e0fa468380631eae335a1b0c017034a017c6c3824d1ace35040218cef0e721cdc29b85c9118a24c42c285870b42355c8978833183e341c18bcf57198e141a0d2c05f1b0e35044628b3480bf017c6be83b51a82010c67781a503b20774683923d192d06961268d6700be35f42078d410e6a331c6838f9b0ad20c5c38b82fd064206944454317849a359c18b8d9300be35f4207804319de349c2dc8d410a6e136c2808c1f0f1a0d840178c96862f09346b3805f1afa1cdc39a8537062e341c44b805f076a35f218bc317076b1c8c6cc4317808633bc0ec840f0799017e02f88ed192d017e6a0805f198e341c18b824d1ace16e40218cef0b1e00bc2098f9b0ad217446c990e51ae60d847158ff286c3010c67787390e6620cc41b87df10f621640ab82230cf219ec31f8d8c80bf0c5c1268d671a8214dc6cc88ed192e104c02f8cd70a0e138c4328b3509ae341a02fc24d1ace23b464b8413008633bc0178d99062e16e42c785df077605dc3998735076a341c69d81571ab60d8433c82fd00be45ac4458d8d0fd248b437a86ef0fbe159c62a861710b10d861268d670826010c677802f0b72163c39a84f30b8a1bec1b08ff3228244f22e2c88b0dea30621b0c2230bbe356c209804319de00bc2dc858f077605dc39986fb0de23fcc41988370fbe21ac43d81930c2e055c1628d8d0cf20d82279c7330e6a315437b8c1680bf010c67787390e661b7411184c900be355a1dac24d1ace350439a831d076a135e0f28d26876b104c59e86f716490c5e6a0804319de0774485424d878a35041da8d7d049a0c5c6c385cd2236132c72b8cd7199a08040a18c96899b01b48a34317876a35f412686051b3213246a7424d876a35f43028d991a8223b464b824d0c62361c18b8cd709e638a218bc143199a13346a7424d9a4e35cc26b929d19560c5c0218cef1aae166c01e86051b321ce4399846b049a38c46c385b71c4e1c7c33c86dd1b2d0c5e4768c9709ae010c6778d570b3600f43028d991a8207940fe8d071b0e171418b8e27196e19fc23d8d9291db23b46a044d79aae350426b8d87083e242e64b88eda29e349a26bcd57076a35f46a084d7192e1064470cd730c63396469344d78b9a350429b806d040247548da84d6876b0ed46ab86051b3235043918d870c62107492a8c968c63005c3028d99076a1c8c6c385cd1a821ce439b86310b0a24c4462c1fd1a4d18c628485370b3e13421dac605076a17343188d98876b18146cc83b50c631c8c6c343b5802e14246a087390e6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc96372846901b90c5e9358f3880171744869860b00150c5608c926b02b50c1e30585d300d50c0e07b83b702bd0bfe3e888ad05ad0b9629f883105a206e216fc3d7019211b216bd1e520e60b4605882958c26477213fc641244109f6353860281031c6418a8712802f005c0404279802e0c92114c0170451098e00b857284c3005c214424d802e1782123c01705a107a600b81e8842b005c1304209802e0b5a0fac017257507ce00b82fe83db005c2b241e7802e4d8a0f0c01726e9077600b92448367005c9a541af802e49820d2c0170ad9037e00b80de8333005c953413d802e04f20c9c0171edd064600b90e682ef005c73140d7802e45b204dc01722cd01e600b91268017005c005406b802e1612013c017004d018e88083fc80bf03cc8ad404f92d225cc9188984807314ec2a18552806b011c32b40098072125402f80090e7201ac0c0803505be3ff4027806280df040c9324035801234bc035805f001200d4031c7370e6a14dc44b82de806b00240218cdd00d601bc02f80090072018c0c087c7006a161c6948c81007a077403c80d70d32026a06bc03d00f2161c13f809b9a6a16d471340798cf209fc69a867b0e4a34cc2d28d3680df002402f806b1ff206046978ef91a6e106c3e385ab1a5100d63998735013600d2035c05f0012035c0358d2f084e3202035c06300be002402180d7007201bc03586790d4634cc6978cdd190233cc0cc908d099e21dc69490d1098901be02f85df0012010c06b820900de0d7c1b482f100f22c7a06bc03900d6035c35186ad02ee157c237407980f201820bbc03900d6035c06dc6ad0d321202037c04300de337206bc0090086017c2ef925280f31cdc39985370dd216ac269406b80d600e2037c1d919e5017e02f806300721aa4035c7330e6a1df2031c0091a1901860218cdd1a6e0b34661405f801234c201ac1e7243a07d2004c0090072156438d40098072010c39a80790012163c2c481ed19b6431c6734009806a00e4031805f048e01ac03c819100de002417e804301b6018443b88750fbe44fc0bb80d719d905de021873503e61c5c26d8c1f19c2035e01780d680c316ec399873500c1036e03c803900c6017c123806b006a064403780090b761ccc39a80db10ee018603085ee81b7064c0bb80790072018c02f824700d600d40c8806f001216ec0bc80db10d5064e031806b00f200d40c8806f0e6a1bdc501417780c601e401a81910de201ba0abd149075d036e01c806300be091c0358079006a0644037800906020c0c0d280430e5a1ccc39a86f718aa2cf41038c2f06ee0ebc40c881b2106036c5be8299053e2ef462982150c8a31bc04240db8426185c183808480130bf40c880430e661cd466c8cf91a0233c40bb858f0cfe036c2da81570012016443b887919ee20fc0f98d050de221ac3038cff0d461e042a384908323010c0ed81dd19b101be01a807900d600e402f8063048e010c399873500de33a468085bb00ae06dc844877d10ea19e40ab406f806a01e4035803900861ccc39a85b50322015c0db806f2112336c03d88750cfe42343be86a319cd064603c85b5006a01ac031803900861ce43998cd919f233c42c7802f0cfe055c43b87df032621641628223035e32740c881e119fd06be0318039035e00d206dc04319b200bc2da867f02ae21dc3ef88590446163c0c982c501b632740d7c4950f9a0a52037c5b5036e422443a87330e6a055c030c6790ef900d600b81a500f201ac01c805f00c6091c021872d18fe321c63d8c8f18f231ac0bc85bb0cfe163c0ec815721ca21dc43a8c8521a21f7c8448883048a31cc0398035016202a41268009000201840c9885918ee0de47a78c93035e06cc1318279027e0ff42bc84c500de012c64142798e5a1cd460c8c050eae19241d7886b10321afc04241af86f200240bc81af06060ab413c86ff0c9d09e630486070d2509360218c7903b216ec0ab8875211206dc17e81f3192647040b48c76806b010c63c87390e6631c401a819110b2323411181e18d4609e431f41a580f201ac01c805f00c6091c0d2914f008633c46898cdb1a3632c40f0858f03b20916134805d1c8906968a78067008633c46898cdb0b7607840ec8157012e21dc022803f21a2343c88c8c9e80f3017c68b8079229e322a03cc0390e661cd43be805f1a2e35ac01c8063048e36040218ce519fa075c035802f1c5e32d4351871b00f20a7c2378171271501e63998735165a2cec59e8a570d0603d440d87d302e2479455f406b8072017c03c8d17092a35ac6ba806b116501e602f81a500f2344c2108d14834b06948a782450992093421284171905093684a8c86848b360c12284251af1069668981a5082e3ad46878d2109921c7c68f4079a29e01e2123c24d1a2e344c123842105c9091e1268d170086336c67881d90e6e09f468883171116136c8de8495048d0c5e1268d170e6e1cd417e88bb1a421c8c172c4951a2909f60218cdb19e207642dd873906d61cdc1b2873508f6174c1468cb10cee017433c849502ae345443a87232112348434f81b6849b1ccc39a86990ef907b6021858f0b1633aa035c1ed1ad635d420a84231a9201ac64541ed9dc601ac03cccb3084a109c6b4406b80da32e2031c05f0072018c035869904fd01ae68b84951a2a1c8c6638d2080c7017c031806b1d72) (ReplayFast.packedGroup 6 0x22dc3758817066a073c09f88e48d5714ec2a5468d9412265c509853b0dae4c1a33fd09b0caf04445c3464f8a4e1faa321c15511b90bbe0c2817f21150a3e1b883731289062629e860a82c7286c47e4155840605540b1818905de0a3a1b2c7751e4d0bbe96782e1022215e400a85830046099c0b88715019e0bbc1b9836512060d0c05c904486cb0dcc0b882e104ce044470d881b0fa60d9449285e18172056a1b2c37302e2060c37b82571c82348405c922f06ca244a177c94711f625841ca83750dee0ec421488190a4e0bba147c163030a05fc14783890dca0be21f2c7271c9e0d0a147c28f02aa15e400a858300460f944ad89bd0bc205cc0678921017238f428e871914261bec72045e1831205541f289bd12b6386c40e879b02c60a3c0c2817f070e0be436787270dee099c51d43e58312058c0aa818502fe0f944a3834310361f4c841927f0bc2240a1f2c18906ee4c3c40d908302c606140bf83e50bc30e1c17c86cf260e14ec0b8808287cb06241bb930f103a39c440d87d3072a0a3c0c08015003a05fc0118173019e178493f8563012e243410380890dc6177c1f28db48bc3005401180cf11f60a5614a81b88b7b1de48e5458788ae080422a43c3870e059a147c163051e1464041428f851e0f0c268c00922010f0e289851b13d50b262898a12851f0054011856302e2033a133c735075642ea0c4c20302c605540c485090a26146c4e589c509660a1c25985790302060c2c1818502fe0ba417084d11eee08e4280871502d645da0c4c9ad051e27444a480150306008c0c48171019e241c05c8267059106264d6828f13a2252400a802302e2033c48380b905921cd40c442c9935a15e42c1871513ca1bdc72041898af2060c00e80250b0606141d5836d05c62e1c38c81410eda155c0c4428f802a060c00e818502fe008c2a3851902e60e1c14782f90dca277429d8f5b13ca1cd41d58246851f151c96742678e6a0eac9174189935a15e42c187190c86272a0b1c1550676080a0aac2030ae206040c18583066e05544a4898d03120b241d1860513ba1ba436b816312d20a3c1338183030a05fc68f86ab0bc1099e2bf85712039058e397860506f215fc2b88181030606140bf820f1ef23c5468e8d1f06da05940b1867f0bc23a8489c863f0d1a0b1c4568fc304ce0212164c3a3131a15c42c1860513ba1ba41644189931a252400a80250046033c483812b0172046470e415584060cdc0ea8181002a060c0c2802307461b2c1e18343103a20843cd881702aa1cd41b6858702e6033c1c8919b0eea47ac8f38e430172062448e458783060e8c0c2873506da05c4302816502c6161c2de87848bc319fc7de45bd8ae2160c374866325421bac19085bd1da21c9c0a28ea08b7b193c28c854f090e122c89585e08b0f15c42c186e9030247ac74491e71f92062432b415584060cdc0ea83a30d960f0c1a1881b0afe15c40c1818502fe05542c38d271e320db42de860502ca18fc721822b1f8116f6692817f1e32348c00a80250046033c0958e431d4602e449288ff11fa0e641638b368b0f1b2c0ea8203066e0f0c0aa83a3002a060c0c280230f061df40b885590e66033c1b6874908dd05561d18571002a00942c185870b7a05c43bc855702561ba41c88155217516f60b986050efd161e1d185710306160c0c2817f1a4e3c641b6858702e618140b186e91d463f24166864f1346069c4d44587802a008c0b880cf1c8602e42c3851d23950f0e4a283710746250c1cb83ad103a1e6c738881b210620648408181030a0f0c4b09231129e04fc19a86eb0f4e3a1c4a9852702e2182c47d43c3928a0f0c8f387730eee256c77f895287870e8c0c0895907861bac387894f0a260624393876f0b7a1dd42d5c60502e50f0e1d18181030a0cd48f5812d027e253c289814d0b5618141e1418987460bf41908761233a452c7bd847b03111b2e0c192a48d7f0dcc35ec0b906291aae0b2836c87cb0c1435542038d7a080c8b88181002a00740bf809708a6112c21f8f8f1f223c147ba8f930b36171c0328513244a0f9235ec203002a00748f146ab8762393c394469fa03e3e721b2c36522010f3e29183ce8d3b1bdc4de46938ebe19f42a6467f9c7e08ac78a46718dae248232bc9a10dae28ca327c99b0dae2892322c63d071a0952318c81b05af1f4c84182d68c43002429c4617802a008c96b80ce8c230e9c4bf460b86f645fa304c8b910461b02302c733071e42ea2f0c9930dae27e22e2c089194116f64a286d712b516ae4a2811911f5169e35192ee8b0f16144898925066e241c51888fe84df43541374585925202e447c45818c421dbc1ac90d28ae7066488a456d956a1bdc546456781062a8a2b2c3ed2215158e1e990d88abf18f4745421f843e18422a9c48b0a9d14de30982dc89ff1d445ca44f38aae215207dc3f301f5135e385870500d5134e28791f6892b0e64234ce4920f220b2232c3771ccd039651087330a7212d4240847f01ca0c1c2618752846b0e3c092823481cb120423f830708d5030610b80c101ca02ba214c3750d8a20b21fdc11117910f5e1b89198879f12842ad43cd8fa6420c84d90a70e7d002e3b6800b0edd0f1636b8b20876f19bc334806a805f00bc0eb8057217206da1dac00311d10ebe205849122ba499a00bc0a9008e005a1b0c1652175)) (q (ReplayFast.packedGroup 6 0x3cdc869409985021ccc2d58f6505ee11b424d863f0afe15e400a8183003a0614133836d074e05b4152867702aa026423c42f78e6614e42d582f708c6130c3a542f78e66440439985391eca16ac2bc801d2256130c1fe8f2708fe11f475982f68b573d941408f37050216aa31fc38f02e5182629e907688570f8421545858a42453223cc18102fe04d49b5892a87270ba419d428182e20a021c8c5fb012e11e217bc181002a00740bf815505ee0cb604a936a85ef161472142f381724382170c399072e2612140c2810c2e1ccc8f788cf21ed0a0617087330afe15e400a8183030a008c067838d0c8a0db4140816d24410b863ba87790e6615fc2bc8183030a47743a4836d074e05b433b922085a30dd418a42c993ae25a432389e484ff123c71d423b824628920b1c163131905f63e9885d09a5058e091899b02ea14f40b1898b02fa206440d88212102420c40b856b039e26a4774868c82c708ec0ba81231336268c1ba817f0a320d045ab89a90dba099c4cb839123ee21740b18299038d08ee0ba812313360e8c0c08185065604fc28c89970ea247da091c23b0a3a08ec0ba827f05c20bcc3828181030a05fc091863f05920d64196870f05a10b260bf812305ee251c4e082c90dc626ea17bc375072a4c3c17b8c7c85e708ec2b88015004a160c33882e104fe11a40ba42e184fe08ec0ba818502fe1c7437882e105e60bc4267811106ea0ec440d87d302b602c487b42e186be440411d427f847615c400a80250b0619c40ba823b04fe1bac0c1839305c21cd41d58267245e1c4a1c9c3930dd61a7409f91c685c3060c0bf8a3b11ea14fc18b8961070a471c3a381b90c1220c213fc23b0ae2005401285830ce205d411d827f0cfe0b8425985030e321d1e1ca8399027e2702396c77723d519fe1ba83b118fa206c36787d30cfd09fe170823b02ea09fc38ec399072a28ec36e89bc8caf1b3c32b427f8966140c1ba83b11032420413f871d0e171cd429c427f8dc628ec0b4827f0eb5182630992c085c308ec00a80250e161cb409582e104ce15e42c1871506421822396c5710b062e1c37482e304ce1c763be849d23911c6638c826687270e4c38cc2e10e270b8c5c3470b847615e42c186e30e2a0c84382870b05c6182671181830c120722385c23b02ea2e1c088870b14760e6441684291032149c446470ba4d6426a382c23b0de315c400a80250b0619c6374812b170d11a61c2863e847705d411d83fb8c620d0a164d277108d08ee11d89a30ae2160c3748175002a009409581190592148c93e42c9859227e400a801d11e2025c0448da50aae369a11dc23b07f60e1413343fb847609840ba895b059211a411d8801002a008c06782a50ac6390c9008e3c85ef1b3c40d83fb05ed18fe0c2817f0bbb0bcc2ee82f085a30b444b04469817223c2091c39906ea14fc091439387320dd40c2817f0a7e31f49638428824731f40918428847705d411d8393073218fc2348a128c7f0e4c1cc8375030a05fc29f849518fa10a436786d70222265c17c8385129e0c5c47243938b0615e43898a3b142e14fc0c1817f05a225841c987d32106479483988410162184c38289a887270dd40c081850f96206c1d88393065a0cd409685510a26053c47a89a9010e0cdc49f42d18a7e0c5c47a423b82ea0dd40c2817f047628ec4e0839502fa31f440d86cf0dae1f4c4d4909b02220be41c2896124fe23d211dc399105a206440d90810fa6392450981b905a2479211cc6f5179505d6490837702ea24941cc82390476244a11cc70b0a3a12cc11c813f0a0214e4304c3ed001108e63858175124a248428e837707320ec440c88cb103a39c484085790b06240c38a85e50472149c1f686f1121a04442e2417582ea3ba448941758e1605d4130c77723cd05d61d587350e1615fc2bc8571002a160c0c2802302ea098431f80cf23b905d638c870b124215c42c186e911fe19c4304891d06ee1cf430c86150a2623240ba83b107ca207437586ef0df21e6c8f587890e56209c2f38681079224342ac83d3201d1c661cb880111f91c2e49089170a761c2c4898751039d1c2e49089170a322d5c77489248e0b0e1412d46ff86ee4a6c39f46f192420ddc987881b170e420c96e46e38eee472a321d0cb039d0bbe2b88583066e1ba214ac5191eb50a3e28986fb0e4d080e14781550406005401188dd05de0cdc46d8643019e232c0b982950dca23c2321c15504060bbc19b88db11a6237414786cf0c8623c42c9881b210621bc29d86ca8c870bbc372828e8abb15ac47a42ef851e080c2b8858305de1ba419d83a30c090bbe0aa828f0406232c00a88d90ae2060c0128583030a04ac08c86e906761ccc1d1836d0e8e3a8a147c155002a060c01280230c860bbc36586e3051e033c46588d9023204ac2ae8399072e23d416c88d48abb054c469817f075a38747408cbf1d422064112855c8dc7055417786cb0c86080c19b857f0af200542c1802302e6033c46588db052a23c4399838910aa099c85d87790e2a23d41d388ef0cee1bdc7e288d4852b0e5414a46cb82e223a2177c6cb0dc60e2417782ec8dc7080c19d86cb0a8e0e8c2d5416390ba219c3e9882307620e5c0b189648dbb0e8c0c08185027e4312365c64302aa080c0c0818505da23c428c853b16ae23d413383ab070e0cec46c8841078a) (q (ReplayFast.packedGroup 6 0x8e12580cf0592036c3c083b504c60b840118343103242041778f670c2605540b94263819e092c4f2826313ae23744b4839f0a7609fa177c97f147620ac51942c981b6033c125857f0af219dc02785830aba0b244f287150efa1f72125c24b0046036c133838505a9055606681548497008c1338061871605ca027c04f049605ca027c023074609242bf8579019e0e2c184867704960bf411180db0ae2060400a801d030a0a9c3c08d071b26013c0b48335065643fc8f082ef06c1013e8f8806104d2013a125c0cf01b6092c153833705a90d8664b8d070e26361c6cb858b0b7600ba184c735074a42ea16ac55d02e227744c68551120d092e01180db0aba05c448389dd08d2118a124c38b2175033e067802304ce092c12491be819f008c06d82d513ca261451d910710361f4c06781750c6e4a148f242d580460b54067829f0c6e241c49680db13ba23740c08015003a05fc17689d123ba02540588087267a0344910869926250b5606d802305c20b542ae8a25019e05d41ba853d0766206c31b87d3250a1b2216ac6831036420c3e980db05aa05d48f28ebd20e50b5601180cf819a18dc0aa4085895a148c2ad4061996e42ea011c015004601841318085054a23744a489d102e2241c06784ab26464742042c06104c602144b4426381b62772042c06111ba0214442853b00c20a944a489070702098c16a816d25de46fc24f89e50c2600e428b8301a256271216ad1bf0d1e3cea131c16102ca099c4f2839f04c63cec3208e7509162714347928e84c7005400e816d02d242ec66b8ccd028608ee64b91e11a8102164428061054a241c34c86a30d5a0e440b284c30901018606d855d010a01840b940858476140c15280db05d625fc8f382e104c62612030c23b0a060a9406d82eb072e01844ad91e704c62582030c0db05d60e5c1d9881f107608ec28182a500c2021416a853b08ca184c8f388f5093e11ac23f83c707c20a449478a0085ab479c51d4085872e0ecc40c90810a861d7c3208f3a80c3083c06d82eb072e0ecc40c87fd210208ec2818181030a03440b6816904d609c432080610e621e9c375833504c626f4180830519aa0212131c3b3103242043d3881b21060b543908b5680c30a9497783970542036c51d80610a7607f423286131f0908ee06d855d054a0bac11d88e912ee254c883820f1032206c3e9908324fe05d41b080d102da05a4780830904c628b2184c0831336420410783970e5e169c4da86bb055a2824042830922020c1463645a78302061419a86eb249e1d721b0c49f05063cec51686410d1e1c14947846f136a00241d183608abb05c4091423b847605c45124503854a1a8c34c801500460e440678f3b02ca130e0b690bb251e0022216c6a308dd0e4615286a30d5a11ba030c17100c2098e13381650b4e46fa030c015003a008c1708a2d0a760afc23286cf0c26098c4d491bf02ca058403090ba86db123c70f41ada51e483a0aac18302fe0e2c12d40db8132036c46e8343103242040aa88e90af2160c36583a302d60eac46588f50e2a0dd412b88e509661474281415587460eac2ae88da81b718140b98099035a055447780db03fa181439990bb0132232c00a802500460e341c480cf11b204ac08c856311c6146c2f38ead0aae3aba0d6c1550c0a036c00a8023035a0e3406781730af215c400a801d0ac60e420d6c7332175055630280db02aa3d9206dc36d01b602644688733035a42ea1b6c01500460e341c7842d055106b61d382670746235446d81ad11b623d42bc81810b061c5437b8f7c81b7036c8ff860481b7026446e801500460db406d842d819e3d9206dc09911960a6c06d8d8b11aa02c44748397043620c21b6c73305520a9c1c683a721750c9e1d384c2821f1bd47248513021d022e2f5808b08590c8e193832306d9017e206805e8edf14ec36b88a11081004e1c78752801f004c00781408eaf0e0495447478a861e5a0bec17d14351c7610492148c3f0dd489643d19d4a050c6ea401f8a86007a01dc03b07a116262c4861e8b53105c2d445818ee6160208dc68b023501be023806e8e33010c66d4713808633ba117c379045d0c261cd83088e0b1cc48f646f18746442236ec39720dd093e1b8824e847f010c11f469d871a200a346c4b30cff147c44c42a3871e42d431e80cd015a0a8c93146718ee64bb231fc53b14b614ec59887510a7618fc5a5848f172918fe29d8b310a7618fc5a6853d15820e6433883b324360dc458a928b164519c629d863f169a0e6440c88212102205c3d386eb1c9215ac5a08b2b027e471c5ca851f09162cea31fc53b12761cd459883431042205c5ca848709162cec1e9866308fa14e423583ef096a064a30bc2170f9d002e3ba800a8b57146401c44c38e664b3223cc0b1019a474c48344638aa2263217bc5790ae217f2140c2ad01fd055600a8023019e0a7c32240db830605fc1c6863504b502663998099071a42ec04c838d030605fc06d863d04b504d62a1888e81b70e9c1d1816b02da036c0aa857f0af219dc14085830f061c5417b8b8903023dec7698fcb026a0c144b340db81320e340c1817f0c6a096c12a80db05ef3a3c30b415581320e3413340998132005401180cf1e8a00540118099019e18141d3801500460264067860502ca0a042bf857904ce05b433b848108ce) (ReplayFast.packedGroup 6 0x42043e992d90c9e3a1a1dbc5130efa3ba450a43a985c21ddc51e8495142a04fc10e439187320c42183c52306560b8418388f30e66166447b83990622440447343078a460cac1dc855b07520c1c51e877707210ea617083990656148c18883a9142a0ed61e9855b060311b4180846a87530b841cc852306ea0ee41e992d92012044498080f50d0d0c461df83bb0a8a1bd41888e488657148c1d48361065605c4774892687530cac1dc817106c2249c48a855b0eee144c1c8c3d31f4a20042358b8908d90d8616e86130b4644aa10ec3ed0a0211f423f84b909761a4410e817707b604f2195c32b04720b82195c2e107320cac0b88915037214fc3a6861301623d22195c2e107320ddc1b085270a7e0ec440c90810bca3a1c37591c702e20caa1b0c2e107320ddc18483b11032206c84090830e7e1b3c42083c107b22e1c170839902e22404090813d23e2241437b875b05d64d0a184c39906ee10a432b8c7c85c3128417081711212148c2cc89df0a7e0e0c18487db11720cb629b8740865704fc4824309a3ca02c42b142e193ce0c244ef832b139a15140b889090e5e0efc1de815305c10cae250852107da480c7114309879e1284291830787a60b7489583018e8a1d2431e84d9006a039217fc17112110bde1c7800a85df0f4c16e80270c724a7c0f942eb87da2452170c53f0a6a0bfa16ac12b02dd08f63798127070e17cc11e82f0859332f413c42bf81062aca13fc6f3074632f413c80c3034909e615d816484cf1bac1f241d1857239ec17c833703a1055e1cc8731041e0dcc0ab421f871e288411a87330a7207040c8821f096e009409584f7090a0fe40114263a20203b490a8539038213dc25b8191002a4ed424242558c6a1dcc74742538a52149c37a84e4849b04f4240847f233a19bc3f0424b8706281a01ec0731151007601e801c84931ccc29c838f10024474076878321a63c9c31c91330322120423384c70f6d08ee24e847e8453003c8db42158ace2fa2104c821102e206484083990a8614ec3498f668407127423e4015802a1c7200bc015002d039600a80e483eb00542b941f3802a0c1a0f6c015076d07a600a84d68017005400541e7802a09e20f0c0150451077600a8e7883b7005412641d7802a45420e3c01503d106ce00a8214835f005445841a5802a08220ccc01503e9064e00a86f0832300540f94183802a07b20c0c01503cd05fe00a81e082ef00540ee4165802a06ca09ec015035d04ae00a81a4824700540cc40cf802a04f204cc015032501e600a819080d700540bb4027802a01e2012c01500d5008e00a8026803b13142cd882e802b00940ea809902fe06040118015003a025472885790ae2180482c928f05ed026601281d50046060400a801d02fe0cb2027c145029236a2012c04f004a05ca027c02302fe060c0b282030716094a012c02302ca080c32285710b06013c374855d13ba263404c81710046005401280cf02560464750404f809e008c0b28203030605fc31b907c809f008c0b282030246033402781648247008c0b28203030642b416a404f8246013a04cc6d71319013e46e8099120e071c46e809913ba008c0c1817f009e42b483e861308f1071e23189dc82cb24b40eb855d02e624b40e3893f04ce075c2ae89350c7e24ec1c5816512520d0c40d90830d62041430991bf1271071e0eb892d0aba24d431f893b0732150c0e3892924362d5c15f881921021c843ae41d7813223420e3c377004605fc23283b30c26206c12a81c7071623e20c2c519225905d6354869482c71aa43508e8e82ab083c9c240db9e5e1944824841f1bfd033e0ba890680c31f8c9888f0303b63da2011c02300c2199c0c08183074e4d6a030c02304be036c067854700c2061414c893b02aa28ec3c081d70c22058a0ebc181002a00740eb416393ba42ec1b7816282ab0554011418593ba097c175861102c628ec0aac0ed02a9058e0c081830a860e641d9881901da4204453829682ab06040c183a926b901860aa88dd13ae033c0b18155030a008c1d380db019e058c0aa85470302005400e8781125a018485d81d78e2608ec68340618552033c2a38060830b008c14c894913ca150c1b6415582aa0ddc067853b0a8e008c06d8181002a00741d381630f02061414c8249012a1c4c6838c9703ae234449f824b127106161a183770a76206c84186b1030a186c46989610497123c3d14185903242041bb853b146e150c1cc87a30ebe121c32090e282c7008c067854701b647f20aac2ed019f055406780db0f09033e0aa80db0efa008c06d857f0af215c439a83a9019e0a6412485fd0246275c2d880db0492048c4ee88dd00460a6449685590ae206042c1818502fe1ba40b186d71eda46b4246830082ab036c1da8023019e0a64125815504c609fc0bf857f0af215c42c182490b62048c374816313ba1b5c7b8427f80460e840bf833f1e590556011829901b60552131c3b5019e060413f8f7f00460a642bc85710302005400e817f23c2098a13fc1d90046033c14c85790ae2005400e827f23c217f47f8427f8af215c40c0817f04c717f43f1424b81b6060400a801d0e26341c0aa823b83ae08ea0aac55d1259033e06d8171009f048c483894913ae237493d89dc8047092c02780cf01b6008c4d689c1137a259c4dd91070aba20644da90811055)))) (q (q (ReplayFast.packedGroup 6 0x1dfc17d435b813a0dbc50a8151027203bc47383b9077612b45078633139a03741cc89990d820dc440f835b1076121c14882dd13d912b61c78a21046a1ccc2a184ad10b6420473f826312e912b643688e686df04e40a880ef274a277c1cc836f0222049c4d286c11032207441090811ce2205c3d3814d0a9e1bac09688f3238e122c28f89fa8943184c3c18e8e82a304e404e82e102a2282a1b7d2d909a10d1e880849f0e6e002494780990a3e0f4c1a341518eaa0b849d2877f220235f428f8008827303bc04e82e10272054450592f122010d2628f91a8864b049c19287b6861711ec283415182a20274077813907720eec1a48a3d13be23cc1d583f5146a4c5c8f38289252e26fc4d286eb072a0dc41d882ad1032207c41088091076205c18582910a9e04b44fd84870a3e08721a4c7332202054604e80ef0272286450a89cd11ce0fd4507810d8ee6043209cc139139a239c50c82e1141605441b78a0f0512266209cc3491dd2279c1b78139135511e61d5870f270d118e33192a087b71db43b886630f090dbe29d927710810d2617083079dd228ba0a8c86d10ba219c8418823020a441c4a8862312e904e665e811d02a223da08ec4bb02720474936415185c228bc1dc83bb02a2207c410883b102e0a442a78a03090e0fb409e847e82a3441c2c98987138604ac8f8409d813a03be1708172813b02740778133025a05444d7827f131e0c1c4ef83118a76190c42043078e6608d4183834913cd0c1e1708311073e09244b54151860e14ec099812d05c205441b788f307ea28d438d877f233a0e46907849f05be0b2a1b7c12d07221ccc11a836f069223da1b7c2350e660fd47a28a3906934674165c2cb0a7105461a4839102a10d4e40b886c82a304340a892c914720d2e24784fe86930d241df83bb134a0e4451e91eb0dd609cc42888230d820e5c4008980860f1504183434984fe21544df43078a96219c41183bf077a0c1c3f9835106920ec2183c35306960ec217dc3b9077e0ef46aa8d530fe5054608688f681df02740a883bb077e150427390c910be152c29d80ef13be0eec1df854109ce432442f854f0a9614ec17d838f0e6615041dd83bf09ce4324424889d1182279c11a8a21060e27649d386cf244d0c1e415826312d50bee4ef810d0ee6237c24789d8859712dc09e40ef813a15041dd83bf01de139a0a8c54107760efc273890901df41b4428409d85c2246417d8a2f05c20bcc4e988eb133a0c1c1a1881910361ff4424908306de149c04e87731082289a04ec2e10756274c179899d11d60d0c40e8e7110321ff4424836f076a14cc2988527103e1ef440d88050ff20efc1dd8a1f07b625540a8846309d6053c37592a1242e19044bc8397041e2cdc13882c7059603bc04e446385c204b40a1919d242a03444bc80f7072e02c451587b7144d054617088eb07720eec0a8814d00fa022409689f3242a0a9474d82b3085e3a621dac111024a0ed21edc1c3015a04441dac11f029a04b40b2436f8e6a0b841df83bb09ce139409686eb233a4a840688641242e25e429c8397096e09c409e820f03862552183c2e123ce000a17fc78100050bee170839113a50bce170808311d50b8617d88df05e6279c17089c705fe123490789d885ff0bec17089c7060e237c04482f313ce1cd41dc849d0a720ed425b84bd049a43dc01f8de085e70bcc17d82fe85e7054c17d82e1077e0eec23185450dea271c1ed85110a7e13944ef884b21921f4c46082f313b239fc1db896a85e70bec3bc92ed1b16215446f836f12960bcc4c74463860e0bec4e643db860e0bec17089c7139a144439883bf07760ef42a286f510990ed617d82e1138e0f6c46f430785c21342180d3490bf50bee18082e102e2243c17d80090686206440d9081093a0edc88082d712de27b44fd933b060d0cae84187d32136195c84743078b32280a17dc5570a120c1c18082e1077e0eec28e89ed0722280c0b883ab23d6243c375834307ca206440e86cf10921e6c27284eb0e52149c09681330bd24b544d98933132a0cdc17d8278860f0b8418089f7060e142428e89ed0722483c501430785c20c0418389f686131de442a430786020b843718a03060e27b48e5877913f60c2419543018602155c2aa83b5060205c42ab855505c20ee41dd80090a72070425e90f708d6401c31b8099003217348a380da876b0b841db82e10772002429c84bd21ee11ac5c48fa6860347bc18082e1001205c41db88cd11ae0e5c28d82e5220223cc4738775072223da180c2e10012440423183b50ef205642ac83b7060214e428d83df221a12dc09e90b5244208ec152913124ea0064995446382e2245428d839108c6249c24686e3123d0ed617080090ab2146c04483b5076e1234880847905ca28d450a86e3060e28f223cc3970732261c371897c88d31b9485a4463893a0b841edc0890a360ed61dc83bb07690ede90a80ed244208ec33987e109f21882184c53f06110ed66fb902124ea40221d4c3970c150cae0b8890e860f144c1c8424f8266093a175d27721650b86250832b060e0b840b8892285c30c1c29182e10b3205c44938399068648c440c82eb122a420488583a904050c1e29183b5060d0ea60b4864127221612183c5230ab60c1c291832b076e0b841ba8777075228f44df882d092a1bdc40c881b142a) (ReplayFast.packedGroup 6 0x32c1b0824c8afb1cd429c84b7093a43dc89583df049915e6044848d0bce1f0407e457387be43da2b1c3f1047514be24084b702550bfe2ac8555202d05b60b880f9818e03e40b6911d10020bfa0b6c0f91862031c0418bf118b20ddc5df8397075a206c3e9816d1b422c220b6c0f918b2031c5df852f02d912a631b80cd095114be6188377072e020c5f883ad10360b0c5bf820f093e14bc30991bf05ba11ac064800907ba07041658177090114be841872f0d6214bc8a2416d98b230c41bb839701062fc41d6881d1ce2315c17f83ab0a9a2dfc056811f02d915361bb8397075a206c3978a2b0c36083c5c5852f8a5e08ba0b6c0ad0386157c08881651f2a311207cc16d02e603e42a684ff223a158a2b8c29b0c2d158e063848b090e14ec1c8856f1036420c35886130ac60b745da45638a761ac43098377072e158c16e8c4a8adf441c3418bc48ac7150c0c2436b874605bc2b181a506d64d822a6c16d01f20ddc063854d090e123c2458c470ade2f0407688010902317c32087468adf0e5c29b8f668a9b13fc07c4533872e2f1207cc0c702da05cc07c911d186614cc5b8836d10023d52299cc33091e188c7aa928b17be0df450386130abe03340568471020f00248c940f982da031c07c8c33091e041c2be8b70820f031c0b6853b01f214cc1d58735175630cc2478173019a02b429c81070386157c16584c1232605946138e5d08e2158c04485171b3e184c4398db904d21a6a07cc16d01f20eac94b82890a321bac3b78bde81f32eac0b68173018e3d5461b839f0ade0e0407c848b184e4a3c30985aa81f314ec2a68e7510ba218432090830f7a3cec3a080d10c264a1407c456f85862dc20b6c0c702e630d40b6834b18b9159e06880e901c603e403c92ca8ac706947c693608abf0334949416d986a05b463083918cc61cd41c88f3a85930e5c1079249243505b60b6911d178505b61618b830732150c39883732436083c40c881b21021ff4743875f0dd6190479d80d102da03a40b480e304d601e40d582c917ea157c297879105560ab419a8c1c8abf0e642a19125225a122c2848287189115761ef82ca8a6730dc5d587f7186512b62a184288103077c04044298a323d0214bc537184d0a462f487a11ded031e0638527152e0a5c1d58429052205c40058a4d07124b5453e4291852e2a5c2148aad0a66293414884ad14c10a465568297152e10a40638527052114ce0b8842889af42d431e910d08e110a60b9829708522a5c5548f2915560e3c39a84ff090e122455082df01cb0b2c072442995520a5c54b8aad0a66135c2148a6e89af47f414b4429818e2a5c14b85331556149c1cb910714563d9c4108a610c26205c0668661250e121c312854e852f0a5c5568a97155e0e6406385270a862aa40b88a4d0c1629f426b86e5085204442ac855709aa12dc29ac6e507122254290c13d01c9135e0638aaf0a862aa414b8aad02e2293454b83990a4e182c42a8a7c852f2abc14b8a4d018e150c55484c5152d0ef61c281950572177214bc0c7155e150c0b88aa8818f031c55484d7052e2abc191c77503c10a5e0638aa9077a031c5548a9707320dd42908aab0a6229bc14b8a61243620640769081114e488214bc4d7152e0dd42908aab0a6229bc1d38217071a1ccc41688190f2e42043208e870dee03b490a8a8b06460a5a298c39920f639fa290c4d7018e2aa43bc8a9706ea20b440e87970f361904255863323961d2c35785090d9e15ba26bc0c715520ef455680c715522a5c2908a6109ae2abc256c62305ae12b2290c53f018e2aa426b8aaf052309841488aaa89af031c55484c585ae135a063c2ed018e13141df8a608a0f1e0c96b41098212141a262ca970a422abc1a18821102e0bb4063838f0e6608d451082cb0989148654b85211556031c176839924362064840882b043e29ba290c2ed1e8a031e2988aaf155a14ec1768a9706ee14cc555880114de0e5c2908a2b1ece121c0638a608a670eac29d8289252e29f437586d70a322c82298caad034e2a5a290c3972249145695586c88a0f01d40a045038c6a1ccc85a849f1e8513ae3e9908323ca4e7c83944d790361a0a263c5190f89131639a81c103da1204243849b0a9e145455044c390320ec225dd13100324812256ca6f1036441a1dfc63d216a033405684cf08e10a8e10b82a30532157a104c2090d050ef60b88a4c82b302c441840ef896e4ed204ec09d02b203ba013c0270e950eee0588f64877312e4366436f8cb21602185d2a109660c2c8ce42f387ba0f7c0f682cb02ca0b863fa92a082731c8439f409d82720b8404e82f306dd0c1e3c2800285e704e4170830702720b8404e82f30e66144c8808a0a85e704e4170809d05e60dbe2898a0a85e704e41708a2706de274c1cc837705e60ec44ce881910361b5c840908325d64c1a1b7c13905c2027428486eb0dee471c09f89b686b704443db43518936159429c82df097604f2143c28707a6126c25b846d05be030c09e83f108fd0d26067816e850342ac14040c38186032401142fb8b3e167400942918c361d5a0a8c3ef013104e628c809d813a04e40a8835b0e6214ec17d8543077e0ef43f983510af61bac5ab853b11be152c430883b09660ee41dd82910692271a17dc7550a8614ec39d83b90776239c2a5886110760a444f682e107a6)) (q (ReplayFast.packedGroup 6 0x76c0608733018e0c8c62f839904e22e041b98171161602e490d87d91032206c40f852b0a4e42043fe87d30f7a1d7c743815b0c821bdc075922117820344165820f0b4600a40898087014d055625383d30a46115a09ac04b093a030414b81db018e030402581350646145413883431032206c84087fd0fa61fe4298837302aa02e479c831502b6149c0888e7f1d0e2e4c0ab838910aa037415c842a82ab127456c815526320344579823b24420e8c2e9816f0cee1f8431382dc8a631ccc29c84b7073212745648b5506ea14c429386c90c1602c45af90f7097a14d228ac271093a1ccc5878b850382145407583b70322159e31c82dc8a2b02e41ba81530a2a2f143ec921b0dba14b440d86130fa603740ad84a117ed09c6399849d04e110ae309874508550bbe1f78b4683b7012c06080c7026a2be461982ef03b62eaa177c49d052f03ac07683b70ce619b411d852305dd076e24e846516e20dfc05c81db17be04640ad87d70f7a1fec2c182971d21076e3998539096e127429a80dd0a46076a232c73304e342d431e8f4284d706ec19a410982120a320edc6130af2309a09ac171009704d406081db018e30c4794911d0a06316c5df8b7f1e8a2c2483b85270095029e3fe80f704e209ac053807f0c9606de0db85a70fdd05fe899817e83b715f42bb81350ace15fc2a1804b87320304319849f237e11ac02591911e76190432f865b0ebe076c463846510d115fe2be85770ace04d406080c7223a3ca45e28b0f0c122e122b7c5191169159e06385671eaa15bc5b8857d08522be22bec0c11e8a04d22b7c5671eaa04d4060856f15f243349b88bde8acf05cc060810d026912863fc8371072e083c4298b3688cb0dd41b88ae4831b062c0c68464826b031c2bb81351862020c5f88b7f06f2128435e8b08894304d406387b1018209261c78733046a28840e082cb03da0b848ce413582e604d406380c109fe121c247848b188e0b7c072c38f0e66039209ac0c70182159c2bb8b711eaa30cc2478f3d15f209246198c37091e2eac25081348acf159c0b982490181159e6198577054a05cc5b88bab041e031c24780c1172a218443387bd0afa2f7c1bc857f07560e3c3998567038228840b781ed0fea06622bfcbdf180e0cec1cd82ad1a12342c40a457d8182031c2478b9510c2217c3cd879d0a3215f400986130c72189c34486850bce190461392a1093606bc23e457d8d9e060496187268aef05cc2b7c3bf018113162c884c48a6f4cb4460453387ba1362241d24b090514561cc8532898b15bc91542f38e6a14e425b81c107560bca232c5a70b6109363e987e6845b1874587405b80b611c20abcbc50dee2e82060c0c1186a03e40ab849d076e2004075817118c21904586839906ea0ecc40c881b21021f4c3af85270a29055e0ab80f901822f0c26280c7045a472c0b88b0d010a002425584650b0a14e45c184bd0aee1b72116c15701822f0c26280f9018e31741cb8171161a0dd41d9881f0f7a1e741e7824d189216046304157898a03045e180f9018e284429b877718c205c41a18b0d1032206c0a9837508ca42043e987f9062a1d340ad85850a4e044c5c187971d0e083c36e81570c96192437b86ed045a0adc2ca85aa8a6f12741cb8c5d02e22c341ba83b31036207c3e987bd0f3a093463086470a62149c36480b123ba44ac3098c49091a1a12126c49d049a15f45c180b10dba160c30982dd189113160608c3488cb02c405c91bf0c6e2e0a215d25705f1030607c80c1085605b4063880108ca05c41a18819103642043e9927f223a2c3c1cc8b0b14561b4c0754465970a05c42628ac8818303e40b6842b100203ac32080c1093a0edc1fd8377161e0e643cb85270a6e1192075c0ed24410306066849d018248149598190818302b4060922101d601e225dccdf103510ae0b680c701f210ac2bf84bb16aa05c456c85f38a7e0c5a25dc3970956441c2b18819103e1ff43de8171159212ec89582dd0162184c36e44bb9592083c25580c700122bfc0e080890b460344910847f097605da2d1c27101ee190405892210aba43da2bfc42b018e03e42bf8bc116aa49ec2d1457f885605b407c857f0ac605c41cb837715922c2c5878a2b0a4e14c22bfc56302e22b24585861b15921b74058857c885703e42c2842a8adf201c2ee442b81f205b4215817115b20b5c40d824d0add10ae0b680f90856158e3189106885703e40b8816d018e2c2c883881f107609343be91ef079e14242bf8aff0476022424685e70855093624e87350afa14e406580c5096e0b2c12685630045027604e878e801b027400645eb813a1e522eec09d102116c604e883c8b57027440945a7813a1e4a2d1c17115b1166e2f387288b27022499a45818c8e4cfa2bfc0090a720b2c25e80cb21ed05b60b680f90afe031c57c84ab0b0a2dc48e88613237e11ac16e804b0b0116162558637237e11ac16e80cb0b030f7400482cb038205dc910457f9866031c07c816d15f215fc24e83b701da4854910823b07e249ec5b885810162032c06291d30046184c085846b0a720f5439b81908b03488432085808aff031c57c8c330afe30dc5d58647093a0b5c3dd85810162474c309858305ba309a2c1c0892705160624e83830a7e47743098891091a44ac613457f9866031c93d8b710e6a127429c84b70afa) (q (ReplayFast.packedGroup 6 0x48408584d4830b197c959817701320f742354139826e0aea07cc3ab23e24d4c23c870f027e0a8c19b80bc803f03e40c28a670272007c5cd819d169e169c28681a715a609541fa8b96834f03e40c2819d169e169c28681390e6614f48fb885d0fa61b2405884d6833b03e40c2801f173604e4533819d15a604341a58b96833b03e40c28a670a7a0c5a00fc13901f206141cc801f24362d3c2d3850d0dea1ae429e83bf15a5007e07c818514ce20644109081102e007c3d3856b00521bac5c6813f238e15e42848553172104e607c8185173214ec5338139169e169c0e7885f1ce214342a383f5172e05cc05684a9022217145c8413981f206145cc818501f2299c29d813917361cd42fe84ff062e15042458ad300520d445c841858a2a03e40c28a75077614ac06081a714ee14ec29681cf14d2217413f819d14890eee0c280f914ea069c53b837714be29d429d854705121e1453982a51d12186c7e0864102364e848c288911df63c647d384890039061628a80f9030a08be94582ec830b06142a382890f0a3a2433783ab07b60bb41c3853501021ecc3794185830a169c308928b045d06160c2822f0c5a14d45e78617018108be56e81a715bd061629e831716b204e45ad40f9877603e40c28733072e151c28c8539045e3d141df84be845f086c52383750ade20c42b88a850162121c11743bb81f206141dd83bf01f206141dd93a50052143439985471e8a14e425fc2a5097e3cdc3c182e18e6614e41c7823514424acc25b8165027a07b417044bf9e4e12fc7dc43bb872e0eec2d385410a1a15fc28183f515d10eee28c84ff07ea122c1dd8ae315d218cc947418581f2134c54183970a7604e4542873506ee06142a0859a89a703e42d387510a82143467186ab090e134a321c2f309b118fe37a857a8c630e2436a92ec8c3f00fc8c840f981f214561768cbd01ba1bcc23380e4831f1dfc0c740f985da4a2c31683970a6a151c07c85410a2a151c07c83870a8e09fc379861f07560a241ed8785056a38dc74487a903be07b230fc61f184918b62a38535246203e229ac11d197a04f429a43bb8a7a0dd483b88af16c6206c3e983bb0d9118160568e712131134e1cd84d317da2bac94982dd0abe02c430986dd16c9166e88080288a5b15041ca851586ee14ec3bd439b8a2e154a18dc2ad07362cdc18d42278dae1c9c44e889f1092420c11344a18e1a1c1c04c846e85670acc1b7c36f0a2a18921b7c4150842108c6f243599bf20d742078dea8567226c6fb404f8566013c73e81471b4502763e1809c804f18cc3b9836f0ce2009c1ac865d0ed6172c35742cf82320534167860e83eb1dcc0fa43b98bd2043a1b9c51307710b3e30287c8844b0e541b983ad1036054c11242c187be11b2112c119055a08920f3c5110b35060e31386390246079c8f581830e8a0b02117c2f308d908ae3e9884f02b614b42504225900a1f4c0ae815b059e0b4c296822b044a08ba0e0ca210e6607040c141238c4e18e4091404d871e3a4c02643b98dea1ed499d41818cd206040f681e90771002e1c4800a8c5700f424043cd87060f32312d00b207a10746fc46219cbe008a0face8f0c5a0dbc1c781f48c1f183c444461f8df604cc287854120ea17f440c86058a52424a123c2470c0a088230ec2ad072a18061a186011031185e2a0853b0bf9067615c819b070a06722fec5190bf918463a884d28b631d44355439d8a1e150c1ce87030b6214a42bd45b18d7604cc2d8460f82321f520fac1f50cba071a305c385039118261cb86c08c0b183c15a92a0862b0ab432a419da1061f4c986419b832a1cd41c281c904320e9415c92e1033a066c09181a525420c548ce4601901219522fec7510a95065e15c8337032e06948c445d983860dac0b480e901c604f403c8e5e8b631c0c74245ab8d1e1a6474744c78a26130e37a8a1c82730ddc1cc8b570d06130c40d9081210604e43d342b1891e0ac4082448d8c8e131a045c48d011507ce77981f282db1cec0b6423d86ce08f22d3c52b0051168e21992748b2b019c8ed403b8b2e00ea2c8c38d0c6a1d4a2c2c397073229da2c0c53b06ee44b22bfc53d0c3d03ee04480fa8afb1e0c42a424d870a09322b8c5191621082e1b988ae8353076c939404d8352013402487b683b700fc0ed4205a69215c20f9d18703e507be10281ef041515e628f91c6861704fc387830a87db0fb4901424da10609322bbc3d925f102560348fbf0129093671a824c89a31a34268457185f617ea2b2ce6b01e63712295c52b0a6b159426844b989721412298ceab1dc2050c6ff427184e239b2295c4b302d219fc26844b989721c52034c06900da388a14bc49b052e0b7228ac42708363782278c6cf01fd11ce88b866309e21fb2215c3df019611ca1f9c6ad0d2d0c9e10b8326866b3ecc73680f31b99033e25183ed01d6033c071847e818b3a241d5914a815f02bc0628022862b02f415142d5a6ce0532151c2b906690a5e31d862b004902be057802280b738e402d4271a5723eca07dc0fb0a9d087679a85a90ca6400207ec3a705a9035e2a783f301f902be06b80ae83b701043db417f8ae20a8a0abc06d257d04d62b586f70f6903ae251821c814f14f43a18f38809720ac24785d88053030402580291b161de431992c90e9612ac8df938b02fd00a60258135141a) (ReplayFast.packedGroup 6 0xa946938fb90a4a126c95a82df0596067a11ec52b0052007c2ec82870146151c283421b80120b2a0a8c01f02a21cec295826282a3169c0a882930436028c00f817d16262bf43198751073608f20a8c5a70526028c10d801f1e8a310c3048821102e0e6c6718c55090e0f4c0a8846a8527151c0b985a70436028c287829318860fd463442938a1e028c00f80e5090e126c2a7886110be219c3de8e71104618246208c2f0112160c05893b70f6d086e00f829704360a4a14bc0a315762a7c146801f0c12208440b8ce3052b121c07242938146294c1d48a9e851b14ac06340a38a8e05cc1248ee907560bb42a3802907b61bac38584af07561cd409582f30146338c243846d0192030c165931502c9028e2a085190a8e216c42f88491ce21e6c27483b50e4e04b4367816509b2032405140c5825a0312141c2cb05050a267b1930e850f0c445484281a566126c177829684e714ac060426386220302125c551149d091e333915e845b08b437a86fb15e908f695a8b0683271c0c0c94185893e0612019c513006508be284836e82131b9c08440e5846a03920efc73309ad00862a08020838f0a0498741b1803a46845b18b650a760c3a0d3c38f1d1e189c0e3419f890207cc23f40fd89aa136425b83df01f90546959818502a211f20cecedf2082137c81340218a1600820cbc48f05e9041661a81051865064e29b86ba825712dc38541278d4a1ab4747411d8a1e169a084c129033e0c4a06fc40d205502be2b28fae814f1b9c16d80de81373b742719020803b0074162911d003d0076162801f01da0b1400f9215015e0b1400f85a701360bb426d80a709ee065c0ea8547024e32f4162801d0a4a0422053d28b0551028e949852481370b1400f80ed058a007c90a82c5003e0bb42d384db0136028c0078127014e0a1c084c00904c61b9c29940a7858a007c057809b05da028c0ea85a709b6151c292801d87fe0f4c00e853901de442a00ec713003a355a051d281032d026e05182c5003e48542d384db0a8e0b1400f82ed070e0e9c967827f067e029c11e888109f60a3404d8292815f0b1400f85470cc9029e1b381088137077c04d40a3858a03b400f409d89721402028c3a7023a32f409584f70691008629d81050912152200fc09d0042007c2a38b8f02e614ac014854114d62ebc2478b9510b62124051854702e62ecc5358baf091e2e5442d90810ad6014204ec09d0042007c1448b8e8147146439a819d00a10276010801f14d62e3c5d9809d045e2d4204ec5190a863d0456a809d1e8a2ec204ec53b052a014613f8b9c809715d46cd402180a2008400f804b05da29e406680ad0a5600a4287838b07561cd429c81c30bb2157c26091930596397474a8471226a4caa028c2ed0042007c53c8021003e012c1c883ab16ba2f8c28c82b105c22f92025c021003e027405385a700962a1410d84c68097029c2d380a3009630042478b9510be1e6c02890b50d9e0a3c0c98bda80a32e5442e87d315da300c8f280b125260142025c39f009602bc57440a38b4e028c5f340fb893e13aa057c53d015d029e295802917ce0b0c2a3850f09861e0c29d92d717c90276010809d01f6069c5428c0116ce2bb424780a6834f0e7c0d3821b091a2a020d3c54300962d8c2148ae881f7027407d87330a8e0a943c185191f7221f479340fb8042027400f8a79004203ec6008b671806146415840fb8042007c5ae91a317ca2f8c28c861b00710276010801f013a29e45f38b5d095a2b8204ecf450042007c5f38be5073e14ec057834717bd01462a08009034e372c285854f10b6217484087d30362014441589a718062bb4397853b2136092c30a81531b96153c42d9081036221843de8539095e03ec1238117022602cc06a809d0fe501466008ae900a22ffa123cdcb0f3103ee28b8dcb0a9e216c84080fb0361069e38481a683632a144158a80834f2fbc53d87f717d500ce09986fb09d10086019822f0a8e05cc774827f004103c671e8e6b265603c4708849b1f5d008639a8539197a0e1c1d5802101c603a4123402187564674010810b276a1214334866f044202040ef83db144207b20cec6fb026613a42578538805f00bc7c140bf8df62a4a057c50d0c7d01461cf853d0af61f1437e87010c920142019c033003e02bc2a381b0815f02bc05f82ec82f704f479d40bf8a6a030428c839d098614ec13f8c0c815f2bf42a3877f0a3214d462180af188214ec06081cf10ba420c29d82c3093e2dd41c087410c260614357928f1e7600f43f640af953e0ac49458b748147143c37a933b143a230429490c904e6022e1f0849f030a1fb2028c5431e82150c29e854b10ba420c3e2873102a60e0c01c873f02f61312019c01f033a14ac15d852b069600cc01491f710ba1f4c0288f47153d014637290b516e900ce29e852b069603048fb885d0fa6420c0d38c4110c220ec3de854102a6310c397838323ca426c39f8741016200cc08881130d9e184c30a929308e200241e383df119e14e41658121095e1fcc05187ad08c21ebc05f835116c202bc02885eb13fe022c49e435192be2df42f580d50b25069e0d38f47020a2ae21a5c50f00510aee29e84c700510676318853d003e0d1c060819d18860e0c28791f710ba1f4c84191e51d7a1d020d3c5410baa2aea0cec0c10a1e14f426141218576))))) (q (q (q (ReplayFast.packedGroup 6 0x86c19c8775159e129c1788523065a14a429383d3103a1e6c40c88490a562b24289872909ca177c95b434d8a562b2219cc333159a2b145218343103e1e747448641267e2b1c1e7821a8667098410d42f184361dd419c8ac4858317a43dc834283e7127411d81f309010a2e24e938b23b9006600c9131047508fe289922684430da402182f083a306c413a82ef030607ba0e2cec7113e0d3414541838dae0dca094d29d02b5042620c833280230044399838903920e8c15c80dd10aa1b94094860d038a0be411f82210212060c3c14109871221543728129021215640e882c086a72f8c135c26b02e22ba41b383531802125428e8bf286a70d4c5ff835b03c10d9e13591ef06b709ac0b88ae906a62ffc3998775180212548808bf286a709ac1a98be307f609aa1a9c17115d10856195881a802b005410a4351802a0eba1a5c0150ad90d2600a87b08667005424c4003802a000a188c01520950c3e00a91a6860f005460d42f5802a2a32177c01514e10bb600a849285c3005455842db802a2a62169c015092d0b0e00a8ba2857f00545ea42bd802a304a15dc01518110ace00a8c20856300546114299802a311214bc01518610a5600a8c588527005461d4291802a30a2143c015187109d600a8a7e84e700545f0426b802a2fe2131c01517f5096e00a8bfc84b30054531424b802a2db211ec01516e508be00a8b28843f0054597421b802a2b2a109c0151601082600a8ae683f300545a441f7802a12420f7c0151565079e00a8bac839f005462641c7802a30f20e1c01518cd06c600a8ab4834f005462741a3802a27ba0cbc0151545063600a8be8831300545db417f802a2dda0bec37f0bc105b629184d882a3092c540414b8e6e1ce4012413580da0ff208ec11d1ff63fb208ec6cf10c63fec7f74105856608bc08286250832404a082c4250db103c600a8b7302962f82070c01501c1035e1b881c6817f005418340398f0a00e205ad34d0e7d028e00a82be81070054041407f8dea02fa02dc015137100e600a80031531007e00a8d8b04aa30f200ed227113a227c84088051d1a1d7200ac2ed003e447408e807f0072016c00f80a3043e0e642a18015003a06c490d8b5710420d4c5ff40a38072016c00a801d003e169c0bf839d0bb22f5c1048bd880ff005400e8a8100b600e400f8209043e2a0a02dc015003a028c5428c01091e13fc01cc5a700b60e7401c8543002a007400f8be317a217645ae836d043e2f9202dc015003a028c5f34039802a007453c4015803e44742958015005228c42878541002a028c06b80390b6231a201cc50f002a028c1fa86171575008635381ee802b03c405a873b002a143c1394015816a1cec1be807f0a76150c00e801f0a9600e442e86132106016c00a852b0209005603f8543016a007c00e837d0072184c29d854b00b6216c424878b256a0024076921509ee14e4959812d095e139c1f0848503220f7423880c9002a3014605802116d1016e1c58217019a070c12d82590532016a082c10516e102d605a80f1a23a007a05ac5a7016a01fc00f850f01ae30fc247854f10b6217c840879b0dea1d640f38641057a30b206bc21f003d02d603f80b50146151c54e8a870f063c9c28c86cf026902d605a801f04ea031a05aca9d0a1e01fc05185470f063c9c37a86cf0e4e229440b8295172901fe03f80b501ae0d1c0b640d7862201fa05ac07f0146310405a8c0f153e035c29d80a30a82143c0e78133032e217c3028b74816b01fc05a80d78a5605b205ac0a318822a7c29d85410a1e065c2ec8b7480ff028c03f8f45188501fe0a880a3003e3104621817f16ea123c1bc807f0146303c156801d0a8e1e0c19d8b951e4e3a3c7f1885d0d9e119c402835b05a501fe00f807f04ea00a203fc0a31882123c287854f10be1e6c42e87f9003e05fc5ba837913c6151c3c180f11e4e3a3c08881150d9e184c0d387b70e4e02d42d980b10dde08cc06b8231042601fc0c6415181462a7a078c3790146310400f83a10a8e14645ca878310ba217c79388051ce21e6c367814d0e4e0b4c148812d0dd60aac1358b32803f007c176403b830a086c240401f803e127c0c292b3050d007e01d823d02a2007c295818902fa143c0788adb07ea2b520c4cbab15b20e640c440f1803e05f4522403b814608f40a8801f058a151c29580290f16143c078878104c60a946938fb9119e130443e8fa71d463f2401d82cd104e3e7c78c90890346078c0fc81f71ef63eec1998dcc84c714ac01481510bb22e7430b8ba481e314ac014850f047a007c3c5826302a2151c39983bf01ca08d4152848709360b2c2a7886110ce1ef44119291175e2ea45ce8583074602c40b787b70a4a03c2131c0a3047a150c0a8801f14d616149488821102e14ac063850f19c6160424380e514e908f60a880a3179a028c53b8bb307ea143c2958bc482a3151c0b98263256614ac014850f0a9e121c0a88185050d0546131823d0a5600a4287854f090e039424781cf0a76054400f8a31187d098e0a8885b2102098a143cf3b0fda086c04c83ef00120b2c06482c0843711ac95a83df0435098e295933b005108f617685a7047a3d140a8801f04c614ec5188a9c84c7131c0a8423d82a2150c00f90cd0a5600a411e80a314b2007a11ec0a30a56151c3c18151003e00a428c878b047a) (ReplayFast.packedGroup 6 0x45143958abf0dd61be4309861b0c321a043b68ac70ab210ac7d78fdd1cba07c40f28df7005e01ea057c2131496144c36786d715c6225472e873510020bcc24e82cb08d643dc5c480ae822b43b414781110d9e190a060cc05057a03041db8b9e8183045460b837701822bc409783b10a26206c0938c10825f045460b837707622074738881b0fa62a2415e853f07ae0c5c64a8831037205745e98b6b0d9e02c4309811116c22c9404f833f24be021c1e885571bb9049e08a8c17057a0cac0974115857a049c3ba8c19014e04541a14127824e4b5c5b5412f82e22bc2093ca89024e030457880b910aa0b445e94127857a1dd460c80a70cd6045640c90811c924e9460840c182e20af2053c3950732306203ac52b063a03043d590cf1cb6029c90b8f0b242e01d418e910505b20c4c13d40a781820c7472d87ab0bb601d408a873302820cec0e98389014e228a08ac0c1115604541e780c10efa0c7488e8e5a822b030418e8e5b022a447406241158182433c18e8e5b1156045433c8782822b3d5c18e81ab048e000c063812d0362064c17a40c19eae0c740d5812d022a049c22e812f02a23d5c093845d022a01d418e9105025a06a40d6859903ca078c0d5887302e203040de8c05182e2bc4544853f062e0bac1a18b6b09762f4a0dec6fb061a202c84181bd15ee30b41c1853f0e7e211c85987410d9e2dbc5ee861306ad06f6406881d213e4c3a0d6c299063a0af409681ab0df60c34406881d06860a420d4c31d00ea06f47ac415182a23d5c093845d022a0c740d5812d0352311c60a86fb061a203440e80c50b32314460a8171160630ac1c1930e835305447ab812708ba045418e81ab025a06a478f8299057a007c37d8291061a0ddc14441a982a20c7443941519eae049c22e8115063a06ac096812f82021c5c0a881a9025d05460a8829883533d5c093845d022a0c740d5812d02e2144c0808c4b18222bfc186880d103a20b46134151857a064c0d3412fa4263eda093c31d03d645e208acf57063a0ffc06f81eb045104060808e191895040637a86fb183103e609782af022a12c408040f783624cec14640a78dbe029a078c513242a04b416740e18ef2156a051c08305b60ddc17a8395075a206c3fc8819101205cc39d80e10de602c494682590e1612cc0d680c10c2619541aa827681274474150401f818a028c00f809302e5038616d81b10696035c07c409385b60bd41ca810d0362035c1a580931d0e1b3c46385911046486c12c40d78a8a0a32049ce871d8e231c2898823018e0c943608274803f028c062809302e6038412a85910d9e007c1a18083103e207419d87bd0f36076406b81110f6e02c407b808702860524073829f03f24db411740e79cd205a4765401f8b22095431a838f0576007c37b80e70536085c1d3808316360cec0df869e81cf007c2c886cf03ce0dcc2d340e1818a038417882c5009a043411e838f0676049c0f380e7053a03b473440e781e2087c72a808701ce49446d741278576071c37b82c506761cc429580290e2e04cc0a840e1818a049c062810d0352020c07082b104ae0892093c10d03b1024e05180c5024e05cc12a809303b3020c139825b02c748c42d3409382e609540b18111012606a41588a31044906a6295802900b6093a049c32d01a2024c00f41638c6a004c367825501ae0aec1a9801e81af0c4436080d7103a0ac43cd823f0449049e0518173044e03142d58127010601340868163067614ac02d87171e563fbc7f0858f01e6376c0ed91f31efa01740ec8ff7048a20a41ff81a91fb108ae2898fe8844f0314113810d02e5089e295808300b61c5c19d8f9c81470acc14980a304c618742958294844b14ac183421d82a60dc410e40c5844a0d240624225818a000c1728784843b02e411540938a560dac14b878b0575024601c828680f302440498079034a188206fc21d044a037c1138dec86b3012c92e43538f16169a1a7c5c11c590d3657786f715f90ce67698fb9028a3a8a199cea7028a3b52196c38b069d073e0c686d7039d0c6e36288ae85e3020c13940398cf200e416d867906920b96124817285c30cdc2d742dd9dce38340a18eae844f08942058e00844b087406f8421081237ba06fc4250846037a10ec35906ba109c208902283c3078410e85a906c5078610e81e1083210046f741e19bca103480241519a720c6a07cc399178d031607c8ab70e66031488080c6818b0b8454d80c5157212540a840c585c203e455b877507561a740058a9b02e229941a98a4f018a089454740c585c203e455b81e10756002c1a98171149e1dd43b686eb0b323cfc0638513018a089a0f0c2e101f22adc28e80c7153605c45278557092a078455c4227859e149c307415182e2293a07cca9b05c205c45278151044e2a3c16e80c701f20cac55c881b10590b761708171149e2a6c24a8ab915360b840b88a4f10020b941cb8a72844f0b8454d8171149e0e54172419b8e6a066c189860a843711dc8ce8f4f08ea4a820b2c5450dea144c113411b958a046c56892310699046e5628333159a290c1a1881f103a1e743cd811b158e179c99f851b0c824b0c394411b84362b141a183390eea20747388523094e0bc437592a1069a144c0b2811b05b905961e983ab08be01f40a7846d025a04ac19e816485e32b141a1881b2106)) (q (ReplayFast.packedGroup 6 0x30b41c486e505221de40308c270dea1d5482e85590e2e04e4008852080c3002c61382910aae002c2848015185a1bd42a2800d005e21545ee837b0232071439340158016002400a9101184d0056006802f211e22b484080090a7e0e0c0058a95016a4cec0608ba90d8e154400a8b6e804f48545d4400d82e2003200ad0a117b90036148800b81a6002c295800c801703fc00a873500c20e5c00580cb005e427c1d98819103621243e980270a5600a424e853905e611ac23684af0252184c058824102321b743648bed16f6149c305810c804f01841cb800b0196427c1d9881b005e0b5c00a400b802a1dd434e8015004e03fc3ba806b0cf20a940408061072e00bc1ba83b3103a1e6c28483ab23d63a2400586eb0e523e7c2f4833b04f60bf418f919d1ef611ec86a8fac8103009c07f8679054a00543ba82f700d6142404087671f960e940608e8f06ca169437d8f9f0052060419d4081802a0d94367877504ce1da2035c0150eea009c07f86790b32121c03582f706ca3a3c1d286cf0b4a184c1a1881f103a1e743cd86850c821da4375872701020a947cf833b0726119c1e140818c5207a4289802880d700543ba802701fe19e403592d7054901ae00a80ff004e01841cb802f06ea0ecc40f879d00d6166424387751f3e020430986850c823a22040c7750e96434c171833a80d7166424387750cf23cfc91180a500d61c340148641054a1a147dc86130e963e7c75f8ed309be11d47d64061802a02cc07f8a6d004e01845dd83431036420c3e98679108e479484d8da1211e41cc5a980b102222e44367861303362d84153833f049901861d580ff002a1dd40b8869d001600bc5a986bf1721009e00a8171020200540138061010202bc62840818102018426d8027005e005407c80a7220d03e60308101015e0052040c061020203fc00a80af17710186013802f01fe044c5dd8015020203fc5dc86e30a1214fc3bb84ab14da0dd41d5872d1d121bac2e883c517220c5c5a9863708560e1472e808100c2034407c8b19010e0c0c6ee80b109420cfa07cc53f01fe03e497f8b9f02b101868ce833522fa05d414f823700c22c62089c101002a0984013802f002a158c6284027805e040400a877525ae009c1cb8113154a2de408a87e4804f040407f8015004e2ee208ac01502021dd496b8b79043a21541354113802a0404013c4ab004d04060698c53068e003207fc015016603fc069811318aa04042f98aa6822703fc39980d32202003207fc0ff0029043601980c08203032c0808623005e034c0868c55064e0aac0898bef02320d0c40d90b5100a13c2089c0d3005e04342348c54821b034c006800906ea005429f92d517de42840608215261d040600a80d316fa03fe86e921501da19d490b85591d6103e619b83bc814f029c40d40d5a142030200cc49d051611bc00c922081a70e64065802f105a20648408e490b4d032e0b880158196069c07c80148197005406580c1055a0e541b8930f1032202432a80d48197032c98b819702e6020c06581f5039e0e9408040cb832e02fc0cb81730106005400480cb01a60c2c29291830a7212d407f83e51fce1bac370819881ff04443db86cf059a004c1288f2081a705cc0658343103a39c440d8805074a0054069870f0a4a460c1da8ea481a70e9406982ab01fe0c2c36782050a4a0472069c3a5065e04b40a68ee92305032e065818d01a6069c07cca3101ab14ac14c40d381960cec18580cb02260d0c40e879b06760d040ea9183022a17649508641032e04341a1881b031a00a407c91830a4a20643fe83a5040a0bf40d1817f009a485c0c482a5072e083c1648fb51f6e3c3413680d501a616dc0c581b6822b1bac39386cf0246004a089c33b074a073c1858101a306099c1ed40cb8106065a059c171005d02be371877708e5029e623832b18a10036057802f185e02cc62a800d0aa22cf45f78aa70a7e0c5c5be8195070a032c08882e10182029c37f81b910621b3c30980b120c9032e29f83750be20c6c3099369177902ce62580af005e30bc0598bef154e0b4405880b903be2df2059c0b306ea2a9c1a1881b01ba1f4c0ad80b921ad02ce399837502322fbc1c480dd0c262a9c1a18819103621243e987f90c7a2df405c8f390466149c294820d0066072406040af82e2069a006c0af034e05c4057800d03aa1c5c0808aa7013e0cfc9aa400d815e3154017853f001215445f7800d072e2ef48508aa7062e2df2006c0af18aa312c01785510a2614fc1bb8ec10762325441888191036207436887d31ce2426c0898117001a497c553400d97de0bf40a989ff001204c455387d901662df4006860b056e2cfa057d231005100be0578b07005e2bfc9188af6805f00bc9d28b04815f00bc582821315ee1dd48f586eb068620743cd80af01823cfc57f85130e4e1b3c091874a815f00bc582821315ee1dd41d5800b15c647ac375824f274a2bfa017caf70a5600bc583823915fd00be0178261042500be581873b213e0d0c40d87f9005e046c30d821310020bcc24e846d15ae02c4748402f95fe00bc10980af0dae2b8c08a80cb0ae504561c283ab0e6a155c2aa8e8923d61744040821904f20b2c095847f034a4ed2057c51304260eac1f286eb0aae1db2017cb030686206c841881d0f3639c428982130756045405782c107ca) (q (ReplayFast.packedGroup 6 0x10f46d6803101ae3c3c2c6807b1ca6090c17340a1a1a2430202fc18b00023c2421e8dad00f6035c787871903aa3944782805f030e394a02fd25b063e39341d0807b017a0a143c380c50d6e1acc3a483db0efd00060168f0700f6035c1f0802f00be001405080010b2a3892000c0a101ae3c3c0a980bd0f0e00020a9c0d71e1e4464413913f0b72062c7788065026d028606b8f0f0316028406b8f0f0b72062c09b80651de207ac78240a18b1a20cc868815280bf147c0c5402d9e0a062c2248dad085e3c2403d80d71e1e132c2648e811e2a00b40a1858b1d6e05fc6d680591e1e16e40ea820700be20a418e8e5301423c4a0bfc0d71e1e49340bf418b81ae3c3c38c818b1b5a04a44678f06831714ac71480d71e1e01ec08d81051e0e3c2426484f51e2a05fe38f8f1681af05fc78480d71b5a114c0c5818f00f603e478380450a3a4764002418f8aaa062e06b8dad08a60626295852481af035c03d844d0312022400641898312035e78c855702fe3c2408480d7088e3c1c0188059031604dc0c6c83321a205420c5cf190b8616fc78b8f130ec21e0a0add15d02b505662ab8f1881e700541a08f0481af05fc7848109088e3c1c33c85f901ae394c0798319025e20d2079c5bf0b8e3c4c05e8ef081af19e4084805901e6035c0ac8f1110861a2c89f8f130b7e04da0c4c55500f5061e079800c83031a9c78c417f88763c6438c84ed240105f605c8dd481b7048c06d8dc50d5238020bac0db0e51059e2e987e082bf168412e412f907e04ba047c3ff011d05761ff85ee82b70ffc176415987fe0b4a0a9c3ff079105461ff83ca82830ffc1f4413787fe0f9a098c3ff07c504be1ff81f6801710740054129883e002a093c41b0015048e28d800a82431064005411b882e002a08cc4230015045e288800a822b104c00541138822002a086c40f00150426206800a820b102c00541018812002a07fc407001503f6202800a81f7100c00540f98802002a07bc427001503c6212800a81bf108400540dd8bc6002a06dc5ed00150006205800081af00c4084408d88a2023202ec05d069d035621b821a81a70d7c11040cb8a7e0f32060c14b03ad02e620a800a816b000c00640898112002a059c4ed07f902be03283ea814f1b6c94f40a5820a117c00540a3833e0644240409981b6002a046c20104f900060fb8351108a000489b407f80fe031a030c62f0132052c1fb405b80b6063a028c08d001500ce22e80df001500be22c81e10015009e319873b0cf2007c013813b026e030c8df40278e7619e400f83a302de08d439982ca802b020c006c173001a09fc00a81ef001a009c051802e804f0b6c17a8395002a07bc1bb8173001a0ec440d90831032212437980b10d62149c294928b04b21b74177800d02e600cc013402f818a07bc00681730c364a2c12c402780a200a200ac73b003e005433c857d00190056006817305ea0054379817305b605840b9800d070e059c05883950e660c9406e86e5018e184c3008173001a0e1c1558345213a0be49878259030e206c3fc8230802b05cc17a800d07560b6c1ca8733070e0d0c40c8809002a04440b3832501ba031c1208efd0ca9005616d8343103a39c487685a6801b00340b982db04ea14ac2ec80c70c3a0bd2008c5450dea144c763400d85b609d41b8800d036214ac12b80c6801b200412c82db04ea0bbc00680c50a9a07bc062817305b6082c40c9081002209240d8401181ae39fa006c67905b605cc177820b10324204006801f03de07d407b400d85b609d417783970e76425c30992b50a56031c90781d08017002c148849d002a30b40088c2f001a00bc01387db117241cc30982f308d5009e0058291001a00bc00a8c2d002230bc29f838302be02c417990f6802b002c1488011064630ba008c00b05221d5400886cf002a2f740138061014a03740908895014e04f40f940a780160edc14840a5814a01843aa877c814b002c01391ef05210186013800b0522472c00582910ab201840058291001200545ee8309185a009c00886cf001a00bc05280b123ca1f448408849220214e42359193184e12bc2a286f50a26392427490c3025a03f2052d1bf00c3002c148801517ba0c246168a95001a00bc30991d10c6e2dba013c00b002a2f74148802700c20c246164061801601845b780270522003454a802f23a2002430984ab010314e4035c4bd08d5018600582910a3a309c2a2801517ba0024035800b0522003401780271b1630b407d88be804f002c148800d005e0184616802705ae22fa013c00b004e2dbc148851d184e00242a2801517ba01ae72485e501aa430a030c00b052200542798bdc804f002c0068291185600545ee8a95005e49ec2798c2c802b0044367800b05222a54006802f06f60054284851d184e1b5c08c85450dea0b3c616812d0aae1d3c3a5838d0c262dbc05c817d0fae1fec7488026802b002c00a8c2d052201842de8c2a80c314ac0058061001a00bc1bd8c270a8a1bd407885130f162ea486182cf01824cec32383b9025a0e8c45f88c1118605bc3e990c90ffe03440ae826f04a501860068119005d005636b80118016005461687332202002c00a8c2d001a00bc613801110aa2f741bd8119003b144c37a8545003900460058c270a261bd42a2800d005e00445ee837b02320072008c00b002a) (ReplayFast.packedGroup 6 0x246738881d0686024205ec015056502de0ad8136803b00743ae40b581ee037c6e140939b8e3ec408c8fb480df046408080b91bbd0176037805c80f31bd452e405f860200143014037872a0c52013c015058500867f88fd301fa3f6a00ec8c10f36017a00ac173003a009c00a919d0276023c23191e706420ca401b84a307e6008201bc0150cc61202013c01d002a05cc23180e90256127c06184a0803b00540b9800d049202fa00ac173001a0d24013801d001a071c00a825b06e20d240e180370686206c841873d0c2600ee24f803a803b05cc0068349004e058c00e812304fe09cc3bf82930dae14ac01485250dea41841ac905e803b007413f8273012602d43bf82930dae02dc03c8e150a560d644388028816f00341a4809301c60e8c8f880290306079c14e81bb112502d600680270691007613f800d0692009c00e409b895e139200ec2730526026c36b852b005205940a1801c812705cc047c171002a02f404980b7019202d404787350505023e0b880b5004e023a05ac171001a02d407280be816f02dc1e980b508d902f62af80b7816a02dc06680ad020e11b205bc0b70127024c15440b782e20034044809f017902d624f8171001a126c044809f016a02dc4009113017b0d046de40b782e202be3c180b481370dc41be8292811f1dfc10840058bee17d4047809b000a16847e98f9f03fe02d46ee800b0179026e0578557013602be006859f0bea02bc85a80be815f02dc2d0859d0b3e11c426c800d01061f3204dc005013616842cf85f70ab23f347ee80d501f602bc7ea40d59f9a3f740058dd2817702ec7d1405d80ba404205ec5551fd502de2fb818880cb01948048de102264002032c065001603fc81040659bd603ec6fb400583fa080404d85a10bee01947d180051f5e370c68980bb22363b340a184c11d3901962fa8065016a1e1417d817280cb15540fe82010b4217d42fb8065024637147d280ff1f5602dc00680d5069102ee6e180ff1f5102de2ac8fb8815f0f0405d40ab8172048470985571c05026e243808f8b421674235408d80ee37747f1810901e23f6c9258ff080f7023403d81210236375a046cfcd1ba604a47ef407b9b9e03c47e840779bba3f4c0908fe280eb380c084902c80df01bc07c81091bd101be6fa8121200d01a6034901501ee4062034c1290016414a032c0051f4a3ebc0908dc480c7045c044814e80bf048c0ba4057a1e60822023c0330ab2011c02b8113022a415a02ecdff01fe40a202bcdf5205240d42aa80f72061015600a82be80a7067404d84e109ba3b62023ce091c1a04346fa403784b61b5c0e1402b822e00a200bd22102be47ba002c005023202e46df40059b86002c7d140038c0e01742e08269237500060008f0d000636b400280f70232044c0058f0f00f63c2478385cd03024692002c0031b5a00047868149028e3a0475b8f05000a3c2400b8f170e461c842b08f0f1e2a20e47ab82e9245a3bc41c9834105fa07548b54017800a000c6d680011e1a052474080171e1e00dc22d4017800636b40008f0d1e0a051c75b81491d02005c78a82e904f5005e02380051e12017c0008f0d000636b40a38eb71e0a3d5c77885c7028220e4916883321a20c840a48e8124323c647838443067e01ec0ea85f9036a097c8ef8f131cde017471280171ca500160008f0d000636b40a38eb702923a040818f05000a3c5c27e8321276900160018dad0e320004786804702923a040a38eb71e0a01dc0028e2500561c8c3908f0f1e2a10c421b82e91e0e01ec1a080f503aa05448b0808e808f000c6d6800100a6015402b80591ca63adc7788f091e0a11dc03a40058206011c0378023015605ac917400380063c14031800508963c3c0008f0d0e4a1c8c78a8f17099e0c8474081451d6d000e031800508663c240008f0d00d23a040a28eb708963c3c2dc8065107248b40018f0500ea3bc478c87250e463c5478b833f23020754789805d02d2394a034c063000a112c78780011e1a00de39284cf1e290016001807b00c600047868f07000a10fc7878f190b1a1c943918f051e2a3c5c785923d1d6e3bc42dd81451d020ba405b8f110d0200dc0ea815d025e21e201bc0011e1a018c002843f1e1e1c9478a87231e2e3c147858eb7028a491c74040059e1200142e185c71e2e3bc491e8f04800b3c240028f071c4a00dc031818d00c900160018001011a476c2ca80690009023600080630006161c782406580be04c4031402d80da476a001cf05005a018c2288f0f088a3c1c21c8f090b720004786800d01e607540f58ef100ca1c8c78b808d0cf2000c09b87250fe220cc78a82fd21a246044128f131d0219ec17480b71e21023603184391e1201942288f0f088a3c1c2c685b900023c340ae90fb10ea3a04844913f22d6050417e813309b6463475b406380023c340318f09020201ec0868f0f1e32023478240a18b8e02ba031c06d0e32018c03680011e1a17347878127101e3c1a02fc0010a263c32016c5591e3100060c58001089e36b421a8f0908823c1c06b8f0f005a062c000844f1b5a035c787844119a23c1a016c5b9216d00060ac802d1e0e062c0008f09087a36b401880d71e1e163402f80a110ed017e05e805f00023c2406b8f0f005a3c1c2c6807b031611ec3c38f130b6a057205ec05f005a3c1c0c580011e12)))) (q (q (ReplayFast.packedGroup 6 0x16748e7802501821b0c7778eed0b86165c18c91f52181001e02c805b0b7e015c18c80f510663b4c71090d11a7a001c764406380b6114c05e405b890e031403d402f9dca031405c40178e6a13d400b8768805b00b4023802d0106031c04180e4805b018c0704023814245aa006c1d5015a0034016802f2496008c1f8805b03aa00f4049405b805a040c006802307f203f403980bf03aa02b402d8ec480470754006802d24960f4c081800903aa003401680ad016a14e429583df096e44c401180bf0a5e02a421682a6816b075401e80ad03aa0034016802f012702d4049402f80da3d4a016c00d015a0754236802d005e040c056804b014900be0ea802b001a040c2e69058801b0754068800d00560364017400d8206012c06681d5195a02b4068810303aa00cc34885a10b9200342ff410383aa03ea017c0cd015a11b42ca802e81fb052c1ea800880cb115c03240fb807a02f205ac0b51b8a03c47d740f78b9a009a063c0c72061039e0918e0681a7031c818810b200d031e07d8107202d02ee25192e324821a4404840aba07641440848e1680d318ac068403f80da44c401f80be80cf019c066406380d2018a046d147007101ee770811b1dcd018e025806280f3047c76d407580ea01e47ea80f11fad01e608a81091fbd01a6025806901f2046c81a406381ce018c824404380f2031a01ec08d067e01ec29580b70086446c01e88868087012c05b80470086027c02e408d816e012c023808c80f7011c02180b7013e01ec05b8009016e011c04f8043021a00bc19f83a30a5622ac05582a302d2059c05f40ab867e0e8c05b924d0bae02cc0b740438096010a028c0510112040a021c047016e010c1a0808c8087132c25e8043067e034c29c4043899612f426482b901560be4021853881570d7c29c408d813e023203acdd31ba204146eb406981ce401c082901a803f007c05d406381fa40a200fc01f01f204846e0401f9b7e04247d0401780da13b4898400b80d2005c0318109022640fc005801e80d3002c00b8063204a046403a801f8096007a031c00b002e37c46fd810101ee01d200bc00b002e011c04190390226416a005c0630016005e0418e128017002c04180628017005c031800b008e416a031c01700c6012c034408183fa221c19f40699c26005c031812100964132031c3c7015604940058dfa805702b4235401780d200ac09780ad08d602040319101007a005a040c0ad010104be6bf8d4b0b420772031c063208500ae6f38c8d0a7212f4880802b1c0501a60348de7191a04bc8868e0e825f03dc3928e0281ef012c709406981e201a409780f101ee40fc041905a825f011c6b688ce80d303c42ef8069008e4032093c127208e03dc6fe412781be0464705406180c211aa092d015015640fa08fced701f23b8203ec07d0a6203c416e410d868201ea081ca4114ba125452a40b380e602ca07fc8ab040d038607f80e080df4764066406580ca01bc03281031bc603e46f6410380ca04240909002813b180c28285cb0162027207fc10301be03fa081c103020202e480241038206402a072c0e501f6042e093903481f703f407d905681cb401c0728107821a406a081c0fb204503fe070810d024e400206ac0d501fe04840be40ff9b9e04647e740e181c24024801810520250386070902101fa40f2070c0f9023640aa000c0e1000102ae0558000802f005c000401980320002079c1f3000103be0b6800081cf1ad400040e585fe0002071c2610001035e1db800081a3080c00040cd84760002042c085000103268e48000818b0f3c00040bfa442000205ed1ef000102de291800081631ddc00040af894a0002056c49d000102462ad80008107156400040638232414a02dc3dd0365015e2df80b6807f00048ec803f0b4643da02ac001093a159a026c1710001012e2ab8000808f15540004039a1ee000201bc0010aae00040198487008d00360aa800180020032013c603000a17ea00fce13209a042481c4015839a396c0e580328003000433c8015003e1cec041833b0a56016c01391830a4a02246ea8e5d257a496402284d9009643f423140278002020c00a833b0cf2007c39d852b00b6118c04180010cf2005400f873b0a5638dc15a833b00b606bc3b14001818a00e405f800100aa00541a18819101214ac01480af006e009c311824a804f009c1a1852b0052206c3fc81730a2602bc04887b701620e3c0e092a10dd60f9436782cd04ca004a013c343103a39c429580290a260b52000c173002a020c295802901220d0c40c8055004e02fc19d830f06e2202440d80ad054a013400080af00ae21cc74b8d0b1a12039c7ba82c70341009e02a80c5012214ac0148133004e018c05e81730a9a0054056824a80c714ac0148133004e04b41cb80c5068620643fe9081012214ac0148015019a46740b980d1015a1edc12580b10dba465c33e879e80af00dc01340558106024402b80ad0106035c295802906862074738801500aa04cc0318819210203241d5873500ae0a9407184870e160b7c07282cb02dd03960858169276a442a071c01501c605a488580ef0e15038e24d8ecc81af020c295802906862064840801510020322048c091015e05cc8ce811f024a04f2066c015018a0ac49929215004d032602a86bb04b50246295812d022200a404885130299) (q (ReplayFast.packedGroup 5 0x4400a801b005248c40068ac2803704fc2684015811e00f4011833f0a5600a438b822d04550046011803d004a023c0578abd15aa021c008833f002a0d345778db70f4a00cc38b4011807a00440918513005200cc05d4011811e2af40128087007a004400d813906823752008c3a3011e2b540118afd073e2af40128087007a00fc01480111c92151437a86cf11820074738939724be044409680ef02de0f6409e403f815e0244019813f01d6036a013c0eb0121009601e8025011e02bc000802714922a74018c0af06c1009e057808f00460004018802714a629441bb8257006600a2013c023015e009400080310066009c014403389660252018c0250046023c01e8031015e00045248a9f14d62a741cf80af017600a42898545021e392437a85df117e230401980cb21920f8404d4031815e023c0118025007a00040188a5314a20ddc12b803f010900c601280af007a0214018803f805215dc067403180460094057803d0002009e24a836115750096011800901f6012c01380af00621a44034809f015e00fc8f8833f004a035201fc09f015e01c401f8041013a492c06a404186621c4491980d4807f027c057833f06820e8c15187112466482c0324031815e027c017c0a50a7212dc1ef818502f5009e04f808f0096009c014808b022e01446f68f4f1c0e00340214027813e012c09f833f015e03540b4802500ea13e429c4025815e1a442414023816203ea010c169006a013a003c0c5000b00940118007000a00848a78027008e0ce2013c04102ae011c0694021804a008c0038005004e01040ab8020804f008c02383331fd500960118047000a027c10081231fd5008e002809f004608040038fe3004a3f6c07c8fd2804b01b40464023800a027c0118fe303f63eca011c007000a027c011811b1fa607ec7d34023800a027c7f881fb1f75001e00280450b4601ba002c0bd008e02f400280071bfe046c0178de8800f177c09480f1004a4042002c0bd000e00fc70680050b9e17342e58dbb1bea02ac2718305007a07540114005807e383405e8009004e022c6fa80c9007a001431580310a7100fe05e803f2092015c265853080af02f402e85cd001201dc05980811f6500fe05e8007007e0484004814309823aa201fc02f017900c625a8176805f00244674025899601f2003c007015a3b82003c0071dae335c06280251db604040174025804a001c76b80c519ae46546d58119005f233c7724025818a001c76b8ee701e204146d592751db5001e003805b078e121c09080791b56173401f8061004d001e02d83c7090e335c0318dab006200bc21d8edb000e3bac2e4846b0a72) (ReplayFast.packedGroup 4 0x402580051f5a446c0b3801c800300040578091001244040018011002a00ba008c0af099a168c2364003815e02441d1800323d2451c0128096800702bc01b869108f9000607180010a561c5a000c009220202bc00d80e300060244000808b005201fc019801100a63f64817802701be08048194011802213342d18038802302bc00881271c0e41040789054805f02bc017403382d200c2013d027205e04646f94003809614ac38b807f0005006e044801b004e451c2668066804f009c018c1851e75009e05791d9004b0114236401b8036012c003852b0052045c6e2401b800e02bc002816904e216b419a4007868e013400d80190d1e1a8c79d8169000d005e21e801680471154070401d815e1ada00dc29f00010056348862a802302bc3488068801f233c04c400d8c7a4ad2005c5f90001000e0239051000a003c89d8e17015603c488d906680034474057803d0002008c008800d0006002c1b08b4c80170054001800d002202bc01e80011662002c58e4015800600c4008400b905a41e400a4003801a00f4012800901f6022404f86790246371415086a30d521a64111800b006e38047028e4d0b6a03742c486071b7221fc40381790006220c2ee8d9f0c9a1bb40748539241a039a00ac0af073e392401483ed015e009a008c023011e))) (q (ReplayFast.packedGroup 3 0x1c26c80a5090205846ce87610cea1d943d9922f023900160008003017a1df4002800b0c720022005c733015a00ac8808465221a004c00c40098002000c05e877d0e6614e40008003017a1df431e87450e6602b425a80a30aba001e01c803509b1001600080bd015a4a4c02a92b507a600343a280a709b200d405140038002000c1d580b700be1cd405682f3005a012c00b800e800702dc00080ad0012035c29c8003007a233c035803901e62e2407482cb228e012400f80f701fd000e004804b000a13bc29c4001800218dc01d4001809a000c0258001001602bc9498031067a4642001c0850003002400391010116) (q (ReplayFast.packedGroup 2 0x4179802a8003000c0568001000e15a47b583dd0b3a12cc05281350045001e00280ad000e120495981ec800f0004002870b256607b495080e9241a0342000c001000e4a4c002812b000602b4959828103da120406883f10186187c0768b890041001e94983d3000a04ac00180bd015a1cd431d85a50b3a) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36072 : (runProg 6 (evenMask 217) (s36072,get4 s36072 0) p36072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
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
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h60 h64 h72 h76 h79 h80 h96 h102 h103 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s36072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3559,Z7733,(R u1 Z3 1)⟩,⟨Z1035,Z4586,Z1035,Z1035⟩,⟨Z1819,Z5649,Z1819,Z1819⟩,⟨(R Z2678 u124 124),Z6863,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u12 Z149 12),Z3813,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1183,(R Z4834 u72 72),Z1183,Z1183⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u111 111),(R Z5988 u28 28),(R (R u103 (R Z2027 u101 101) 103) u111 111),(R (R u103 (R Z2027 u101 101) 103) u111 111)⟩,⟨Z2852,(R Z7203 u24 24),Z2852,Z2852⟩⟩,⟨⟨Z429,Z4139,Z429,Z429⟩,⟨Z1375,Z5152,Z1375,Z1375⟩,⟨(R Z2237 u111 111),Z6436,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3016,Z7499,Z3016,Z3016⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4415,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1509 29),Z5495,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2518 113),Z6660,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3314 u96 96),Z7597,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3618,Z7769,(R u65 Z28 65)⟩,⟨Z1091,Z4696,Z1091,Z1091⟩,⟨Z1835,Z5700,Z1835,Z1835⟩,⟨Z2762,(R Z6931 u64 64),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z195 1),Z3860,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1248 u72 72) u96 96),(R Z4862 u72 72),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R u103 Z2061 103),(R Z6057 u28 28),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2879,(R Z7235 u24 24),Z2879,Z2879⟩⟩,⟨⟨(R u106 Z495 106),Z4182,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1396,Z5347,Z1396,Z1396⟩,⟨Z2273,(R Z6488 u24 24),Z2273,Z2273⟩,⟨(R u60 Z3055 60),(R Z7515 u28 28),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z930,Z4454,Z930,Z930⟩,⟨(R u93 Z1590 93),Z5526,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2551 113),(R Z6747 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3339,(R Z7643 u24 24),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,Z7801,(R u65 Z63 65)⟩,⟨Z1131,(R Z4752 u72 72),Z1131,Z1131⟩,⟨Z1855,(R Z5749 u96 96),Z1855,Z1855⟩,⟨Z2787,(R Z6980 u24 24),Z2787,Z2787⟩⟩,⟨⟨Z281,Z3883,Z281,Z281⟩,⟨(R u93 Z1293 93),Z5086,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2166 106),(R Z6188 u24 24),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u113 Z2921 113),Z7314,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z562 u76 76),Z4311,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),Z5406,(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2383 45),(R (R Z6532 u28 28) u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3182 u64 64),Z7532,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z970,Z4510,Z970,Z970⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5573,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2588 49),(R Z6820 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3399,(R (R Z7681 u24 24) u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3761,(R Z7832 u64 64),(R u1 Z102 1)⟩,⟨Z1160,(R Z4807 u72 72),Z1160,Z1160⟩,⟨(R (R Z1894 u38 38) u39 39),Z5862,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2820,Z7091,Z2820,Z2820⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),(R (R Z4008 u72 72) u96 96),(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨Z1345,(R Z5116 u96 96),Z1345,Z1345⟩,⟨Z2199,Z6368,Z2199,Z2199⟩,⟨(R u106 Z2989 106),(R Z7376 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u80 Z708 80),Z4366,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1489 93),Z5438,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2493 49),Z6588,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3242,Z7550,Z3242,Z3242⟩⟩,⟨⟨Z1016,(R Z4548 u96 96),Z1016,Z1016⟩,⟨Z1765,(R Z5603 u96 96),Z1765,Z1765⟩,⟨(R u60 Z2639 60),Z6840,(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3493,(R Z7710 u28 28),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3572,Z7741,(R u1 Z11 1)⟩,⟨Z1039,Z4674,Z1039,Z1039⟩,⟨Z1823,(R Z5658 u96 96),Z1823,Z1823⟩,⟨(R u49 Z2694 49),(R Z6868 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u12 Z159 12),Z3823,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1190,(R Z4839 u72 72),Z1190,Z1190⟩,⟨Z2047,Z6004,Z2047,Z2047⟩,⟨(R (R Z2866 u24 24) u64 64),Z7207,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4147 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1382 u28 28),Z5178,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2242,(R (R Z6449 u24 24) u28 28),Z2242,Z2242⟩,⟨Z3041,(R Z7503 u24 24),Z3041,Z3041⟩⟩,⟨⟨Z894,Z4420,Z894,Z894⟩,⟨(R u93 Z1533 93),Z5501,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2523 49),Z6680,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3318,(R Z7622 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R Z7775 u64 64),Z35⟩,⟨Z1105,Z4704,Z1105,Z1105⟩,⟨Z1840,(R Z5712 u96 96),Z1840,Z1840⟩,⟨Z2769,Z6949,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1253 u72 72) u96 96),(R Z4889 u72 72),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R u102 Z2068 102),Z6080,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2884,(R Z7256 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u106 Z505 106),Z4254,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1406,Z5358,Z1406,Z1406⟩,⟨(R u45 Z2298 45),(R Z6496 u28 28),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R Z7519 u28 28),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨Z934,Z4466,Z934,Z934⟩,⟨(R u93 Z1594 93),(R Z5532 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2555 113),(R Z6767 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3357,(R Z7652 u24 24),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R Z7807 u64 64),(R u65 Z67 65)⟩,⟨Z1135,(R (R Z4757 u72 72) u96 96),Z1135,Z1135⟩,⟨Z1859,Z5777,Z1859,Z1859⟩,⟨Z2802,Z7029,Z2802,Z2802⟩⟩,⟨⟨(R u102 Z291 102),Z3903,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1316,Z5096,Z1316,Z1316⟩,⟨(R u106 Z2176 106),Z6212,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u113 Z2934 113),(R Z7319 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4326 u96 96),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1471 29),Z5411,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2456 u64 64),Z6548,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3199,Z7537,Z3199,Z3199⟩⟩,⟨⟨Z981,(R Z4516 u96 96),Z981,Z981⟩,⟨(R (R Z1733 u38 38) u42 42),Z5579,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2602 113),(R Z6825 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3432,(R (R Z7686 u24 24) u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,Z7844,(R u65 Z116 65)⟩,⟨Z1167,(R Z4814 u72 72),Z1167,Z1167⟩,⟨(R u102 Z1969 102),Z5871,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u103 Z2827 103),(R (R Z7107 u24 24) u28 28),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R Z4030 u72 72),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1349,Z5123,Z1349,Z1349⟩,⟨Z2212,Z6388,Z2212,Z2212⟩,⟨(R Z2994 u124 124),Z7390,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4378 u96 96),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 Z1495 93),(R Z5443 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2506 113),Z6604,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3258 u111 111),(R Z7556 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z1022,(R Z4552 u96 96),Z1022,Z1022⟩,⟨Z1789,Z5612,Z1789,Z1789⟩,⟨(R u60 Z2646 60),(R Z6847 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3500,(R Z7716 u28 28),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R Z7747 u64 64),(R u65 Z20 65)⟩,⟨(R u29 Z1050 29),Z4685,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1827,Z5666,Z1827,Z1827⟩,⟨(R Z2731 u101 101),Z6876,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z177,Z3827,Z177,Z177⟩,⟨Z1197,(R Z4847 u72 72),Z1197,Z1197⟩,⟨(R (R Z2051 u38 38) u39 39),Z6020,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2871,Z7213,Z2871,Z2871⟩⟩,⟨⟨Z459,Z4152,Z459,Z459⟩,⟨Z1388,Z5186,Z1388,Z1388⟩,⟨(R u60 Z2250 60),(R Z6460 u24 24),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3045,(R Z7507 u24 24),Z3045,Z3045⟩⟩,⟨⟨Z906,(R Z4428 u96 96),Z906,Z906⟩,⟨(R Z1552 u96 96),Z5511,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u49 Z2527 49),Z6696,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3323,(R (R Z7634 u24 24) u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,(R Z7781 u64 64),(R u1 Z39 1)⟩,⟨(R Z1118 u24 24),Z4708,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1847,(R Z5738 u96 96),Z1847,Z1847⟩,⟨Z2773,Z6953,Z2773,Z2773⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨(R u29 Z1261 29),(R Z4894 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2096 45),(R Z6124 u24 24),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2888,Z7285,Z2888,Z2888⟩⟩,⟨⟨(R u12 Z521 12),Z4274,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1410,(R Z5371 u96 96),Z1410,Z1410⟩,⟨(R u45 Z2304 45),(R Z6512 u28 28),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7523,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z954,(R Z4472 u96 96),Z954,Z954⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5540 u96 96),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2574,Z6798,Z2574,Z2574⟩,⟨Z3373,(R Z7661 u24 24),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3724,(R Z7817 u64 64),Z88⟩,⟨Z1140,(R Z4766 u72 72),Z1140,Z1140⟩,⟨Z1863,Z5784,Z1863,Z1863⟩,⟨(R Z2810 u39 39),Z7082,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z300,(R Z3986 u72 72),Z300,Z300⟩,⟨(R Z1329 u28 28),Z5101,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6252 u28 28),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u60 Z2947 60),(R Z7340 u24 24),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4347,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1475 29),(R Z5420 u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6564,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R Z3208 u110 110),Z7541,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z986,(R Z4534 u96 96),Z986,Z986⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5587 u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2612 113),(R Z6830 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3451,(R Z7691 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R Z7850 u64 64),(R u65 Z126 65)⟩,⟨(R Z1172 u24 24),(R Z4821 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z5956,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨Z2831,(R Z7122 u28 28),Z2831,Z2831⟩⟩,⟨⟨Z357,(R Z4042 u72 72),Z357,Z357⟩,⟨Z1354,Z5128,Z1354,Z1354⟩,⟨Z2223,(R Z6404 u24 24),Z2223,Z2223⟩,⟨(R u60 Z3003 60),(R Z7489 u24 24),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z4384,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u29 Z1501 29),(R Z5458 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2510 113),Z6624,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3263 u111 111),(R Z7565 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z1026,Z4570,Z1026,Z1026⟩,⟨(R u103 Z1798 103),Z5638,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2660,Z6851,Z2660,Z2660⟩,⟨Z3506,(R (R Z7722 u28 28) u64 64),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,Z7754,(R u65 Z24 65)⟩,⟨(R u93 Z1076 93),Z4691,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1831,Z5671,Z1831,Z1831⟩,⟨Z2745,Z6887,Z2745,Z2745⟩⟩,⟨⟨(R Z190 u72 72),Z3832,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1228,(R (R Z4854 u72 72) u96 96),Z1228,Z1228⟩,⟨(R Z2056 u38 38),Z6036,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2875,(R Z7228 u24 24),Z2875,Z2875⟩⟩,⟨⟨(R u12 Z471 12),Z4171,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1392,Z5330,Z1392,Z1392⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z6476 u24 24),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R Z3049 u124 124),(R (R Z7511 u24 24) u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z924,Z4447,Z924,Z924⟩,⟨(R u29 Z1557 29),Z5519,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2531 49),(R Z6712 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3331,(R (R Z7639 u24 24) u28 28),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,(R Z7790 u64 64),(R u1 Z43 1)⟩,⟨Z1124,Z4719,Z1124,Z1124⟩,⟨Z1851,(R Z5743 u96 96),Z1851,Z1851⟩,⟨(R u102 Z2777 102),(R Z6958 u64 64),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z261,Z3879,Z261,Z261⟩,⟨(R u93 Z1281 93),(R Z4900 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z6180,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2892,(R Z7309 u28 28),Z2892,Z2892⟩⟩,⟨⟨(R u79 Z551 79),Z4298,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1460 u76 76) u96 96),Z5378,(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R (R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110) u111 111),(R Z6525 u28 28),(R (R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110) u111 111),(R (R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110) u111 111)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7528,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z962,Z4496,Z962,Z962⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5547,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),Z6811,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3385,(R (R Z7672 u24 24) u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,Z7825,(R u1 Z92 1)⟩,⟨Z1145,(R Z4793 u72 72),Z1145,Z1145⟩,⟨Z1867,Z5855,Z1867,Z1867⟩,⟨Z2815,Z7086,Z2815,Z2815⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R Z3998 u72 72),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1336,Z5109,Z1336,Z1336⟩,⟨(R (R u106 Z2188 106) u110 110),Z6352,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨Z2964,Z7362,Z2964,Z2964⟩⟩,⟨⟨Z671,Z4354,Z671,Z671⟩,⟨(R u93 Z1484 93),Z5429,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2481 80),Z6572,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3232 u64 64),(R Z7545 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z993,(R Z4539 u96 96),Z993,Z993⟩,⟨(R u106 Z1753 106),Z5596,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2616 113),(R Z6836 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3456,(R Z7703 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3795,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1178,(R (R Z4827 u72 72) u96 96),Z1178,Z1178⟩,⟨(R u103 Z2013 103),Z5976,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2840,Z7165,Z2840,Z2840⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4126,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1358,(R Z5142 u96 96),Z1358,Z1358⟩,⟨Z2230,Z6420,Z2230,Z2230⟩,⟨(R u60 Z3007 60),Z7493,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4403,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1505 29),Z5469,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2514 113),Z6644,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3304,(R Z7575 u24 24),Z3304,Z3304⟩⟩,⟨⟨Z1030,Z4582,Z1030,Z1030⟩,⟨(R u103 Z1810 103),Z5643,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2673,Z6857,Z2673,Z2673⟩,⟨Z3528,(R (R Z7729 u28 28) u64 64),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3563,Z7734,(R u1 Z4 1)⟩,⟨Z1036,Z4587,Z1036,Z1036⟩,⟨Z1820,Z5652,Z1820,Z1820⟩,⟨(R Z2679 u124 124),Z6864,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u12 Z152 12),Z3818,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1184,(R Z4836 u72 72),Z1184,Z1184⟩,⟨(R (R u103 Z2028 103) u111 111),Z5992,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7204 u28 28),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4142,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1378,Z5153,Z1378,Z1378⟩,⟨(R Z2238 u111 111),Z6440,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3018,(R Z7500 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4416,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1510 29),Z5497,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2519 113),Z6664,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R Z3315 u96 96) u124 124),Z7605,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,Z7770,(R u65 Z29 65)⟩,⟨Z1095,Z4701,Z1095,Z1095⟩,⟨Z1836,Z5701,Z1836,Z1836⟩,⟨(R u102 Z2763 102),Z6946,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3861,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1249 u96 96),(R Z4863 u72 72),(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨(R u103 Z2062 103),(R Z6059 u28 28),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2881,(R (R Z7237 u24 24) u64 64),Z2881,Z2881⟩⟩,⟨⟨Z502,Z4183,Z502,Z502⟩,⟨Z1400,Z5350,Z1400,Z1400⟩,⟨(R u106 Z2279 106),(R (R Z6489 u24 24) u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u60 Z3060 60),(R Z7516 u28 28),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z931,Z4462,Z931,Z931⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5527,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2552 113),(R Z6752 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3341,(R Z7644 u24 24),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,Z7803,(R u65 Z64 65)⟩,⟨Z1132,(R Z4753 u72 72),Z1132,Z1132⟩,⟨Z1856,(R Z5752 u96 96),Z1856,Z1856⟩,⟨Z2789,(R (R Z6981 u24 24) u64 64),Z2789,Z2789⟩⟩,⟨⟨(R u102 Z282 102),Z3884,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1304,Z5087,Z1304,Z1304⟩,⟨(R u106 Z2170 106),(R Z6192 u28 28),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2927 113),Z7316,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z567 12),Z4314,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1468 29),Z5407,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2385 45),Z6536,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3183,Z7533,Z3183,Z3183⟩⟩,⟨⟨Z971,Z4511,Z971,Z971⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5575,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2589 49),(R Z6821 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3403,(R Z7682 u24 24),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,Z7835,(R u1 Z103 1)⟩,⟨Z1161,(R Z4808 u72 72),Z1161,Z1161⟩,⟨(R u102 Z1962 102),Z5864,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u103 Z2821 103),Z7092,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z4010 u72 72),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1346,Z5117,Z1346,Z1346⟩,⟨Z2209,Z6372,Z2209,Z2209⟩,⟨Z2990,Z7381,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z709 80),Z4368,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1490 93),Z5439,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2494 49),Z6592,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3244,(R Z7551 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z1017,(R Z4549 u96 96),Z1017,Z1017⟩,⟨(R Z1786 u39 39),(R Z5604 u96 96),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u60 Z2642 60),Z6841,(R u60 Z2642 60),(R u60 Z2642 60)⟩,⟨Z3495,(R (R Z7711 u28 28) u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3574,Z7742,(R u1 Z12 1)⟩,⟨Z1040,Z4675,Z1040,Z1040⟩,⟨Z1824,(R Z5659 u96 96),Z1824,Z1824⟩,⟨(R u113 Z2708 113),Z6872,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z160,Z3824,Z160,Z160⟩,⟨Z1193,(R Z4843 u72 72),Z1193,Z1193⟩,⟨Z2048,Z6008,Z2048,Z2048⟩,⟨Z2867,Z7208,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z447 65),(R Z4148 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1383 u28 28),Z5179,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2247,(R (R Z6451 u24 24) u28 28),Z2247,Z2247⟩,⟨Z3042,(R Z7504 u24 24),Z3042,Z3042⟩⟩,⟨⟨Z900,Z4422,Z900,Z900⟩,⟨(R u93 Z1534 93),Z5502,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2524 49),Z6684,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,Z7625,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,Z7776,(R u1 Z36 1)⟩,⟨Z1114,Z4705,Z1114,Z1114⟩,⟨Z1843,(R Z5713 u96 96),Z1843,Z1843⟩,⟨(R u102 Z2770 102),Z6950,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,(R Z4890 u72 72),Z1254,Z1254⟩,⟨(R u102 Z2070 102),(R Z6100 u64 64),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2885,(R Z7271 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R Z506 u76 76),Z4258,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1407,Z5361,Z1407,Z1407⟩,⟨(R u45 Z2299 45),(R Z6500 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z7520 u28 28),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨Z936,Z4467,Z936,Z936⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5536 u96 96),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2556 113),(R Z6778 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3359,(R Z7653 u24 24),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,Z7810,(R u65 Z68 65)⟩,⟨Z1136,(R Z4758 u72 72),Z1136,Z1136⟩,⟨Z1860,Z5778,Z1860,Z1860⟩,⟨Z2805,(R Z7035 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R u102 Z292 102),(R Z3978 u72 72),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1317,Z5097,Z1317,Z1317⟩,⟨(R u106 Z2177 106),Z6216,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u113 Z2939 113),(R (R Z7332 u24 24) u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4327 u96 96),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1472 29),Z5413,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6552,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3205 u110 110),(R Z7538 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z983,(R Z4530 u96 96),Z983,Z983⟩,⟨(R (R Z1734 u38 38) u42 42),Z5580,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2603 113),(R Z6827 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3433,(R (R Z7687 u24 24) u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,Z7846,(R u65 Z117 65)⟩,⟨(R Z1169 u24 24),(R (R Z4815 u72 72) u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),Z5874,(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,⟨Z2828,(R Z7111 u24 24),Z2828,Z2828⟩⟩,⟨⟨(R u103 Z345 103),(R Z4031 u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1350,Z5125,Z1350,Z1350⟩,⟨Z2213,Z6392,Z2213,Z2213⟩,⟨Z2999,(R Z7394 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z4379 u96 96),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u93 Z1497 93),Z5444,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2507 113),Z6608,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3259,Z7559,Z3259,Z3259⟩⟩,⟨⟨Z1023,Z4566,Z1023,Z1023⟩,⟨(R Z1791 u39 39),Z5613,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2647,Z6848,Z2647,Z2647⟩,⟨Z3501,(R (R Z7717 u28 28) u64 64),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,Z7748,(R u65 Z21 65)⟩,⟨(R u29 Z1051 29),Z4686,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1828,Z5667,Z1828,Z1828⟩,⟨Z2734,(R Z6877 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z183,Z3828,Z183,Z183⟩,⟨Z1198,(R Z4848 u72 72),Z1198,Z1198⟩,⟨(R (R Z2052 u38 38) u39 39),Z6024,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨Z2872,(R Z7214 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u12 Z460 12),Z4166,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1389,Z5192,Z1389,Z1389⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6464 u24 24),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R Z3046 u124 124),(R Z7508 u24 24),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z907,Z4430,Z907,Z907⟩,⟨Z1553,Z5515,Z1553,Z1553⟩,⟨(R u49 Z2528 49),(R Z6700 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3325,(R (R Z7636 u24 24) u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,Z7785,(R u1 Z40 1)⟩,⟨(R Z1119 u24 24),Z4714,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1848,(R Z5739 u96 96),Z1848,Z1848⟩,⟨(R u102 Z2774 102),Z6955,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z249,Z3876,Z249,Z249⟩,⟨(R u29 Z1266 29),(R Z4896 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6128 u28 28),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2889,(R Z7292 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u12 Z522 12),Z4275,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1411,(R Z5372 u96 96),Z1411,Z1411⟩,⟨(R u45 Z2305 45),(R Z6516 u28 28),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7524,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z958,Z4475,Z958,Z958⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5541 u96 96),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2575,(R Z6805 u64 64),Z2575,Z2575⟩,⟨Z3375,(R (R Z7666 u24 24) u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,Z7818,(R u1 Z89 1)⟩,⟨Z1142,(R Z4767 u72 72),Z1142,Z1142⟩,⟨Z1864,Z5785,Z1864,Z1864⟩,⟨(R Z2811 u39 39),(R Z7083 u24 24),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z303,(R Z3990 u72 72),Z303,Z303⟩,⟨(R Z1330 u28 28),Z5102,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R u106 Z2184 106) u110 110),Z6272,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z2953,(R (R Z7342 u24 24) u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4350,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1476 29),Z5421,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2478,(R Z6565 u64 64),Z2478,Z2478⟩,⟨(R Z3209 u110 110),Z7542,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z988,(R Z4535 u96 96),Z988,Z988⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5588,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u113 Z2613 113),(R Z6831 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3452,(R (R Z7696 u28 28) u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R Z7851 u64 64),(R u65 Z127 65)⟩,⟨(R Z1173 u24 24),(R Z4822 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5960,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u103 Z2832 103),(R Z7125 u28 28),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z360,(R Z4043 u72 72),Z360,Z360⟩,⟨Z1355,Z5132,Z1355,Z1355⟩,⟨Z2224,(R Z6408 u28 28),Z2224,Z2224⟩,⟨(R u60 Z3004 60),(R Z7490 u28 28),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),Z4398,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1502 29),(R Z5459 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2511 113),(R Z6628 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3292,(R Z7566 u64 64),Z3292,Z3292⟩⟩,⟨⟨Z1027,Z4571,Z1027,Z1027⟩,⟨Z1799,Z5639,Z1799,Z1799⟩,⟨Z2666,Z6854,Z2666,Z2666⟩,⟨Z3510,(R Z7725 u28 28),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R Z7758 u64 64),(R u65 Z25 65)⟩,⟨(R u93 Z1077 93),Z4693,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1832,Z5693,Z1832,Z1832⟩,⟨Z2749,Z6903,Z2749,Z2749⟩⟩,⟨⟨(R Z191 u76 76),Z3854,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1231,(R (R Z4855 u72 72) u96 96),Z1231,Z1231⟩,⟨(R u103 (R u102 Z2057 102) 103),Z6048,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨Z2876,(R Z7229 u24 24),Z2876,Z2876⟩⟩,⟨⟨(R Z484 u42 42),Z4172,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1393,Z5335,Z1393,Z1393⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6480 u24 24),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R Z3050 u124 124),(R Z7512 u28 28),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z926,Z4450,Z926,Z926⟩,⟨(R u29 Z1564 29),Z5520,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2532 49),(R Z6730 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3333,(R (R Z7640 u24 24) u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,(R Z7796 u64 64),(R u1 Z44 1)⟩,⟨Z1125,Z4730,Z1125,Z1125⟩,⟨Z1852,(R Z5745 u96 96),Z1852,Z1852⟩,⟨(R u102 Z2779 102),(R Z6970 u64 64),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z268,Z3880,Z268,Z268⟩,⟨(R u93 Z1286 93),(R Z4903 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z6184,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2893,Z7310,Z2893,Z2893⟩⟩,⟨⟨(R u79 Z555 79),Z4306,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),Z5380,(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2332 45),(R Z6528 u28 28),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3158,Z7529,Z3158,Z3158⟩⟩,⟨⟨Z967,Z4498,Z967,Z967⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5549,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6817 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3393,(R (R Z7677 u24 24) u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3758,(R Z7826 u64 64),(R u1 Z99 1)⟩,⟨Z1146,(R Z4797 u72 72),Z1146,Z1146⟩,⟨Z1868,Z5856,Z1868,Z1868⟩,⟨(R u103 Z2816 103),Z7087,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4002 u72 72),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1337,Z5111,Z1337,Z1337⟩,⟨Z2189,(R Z6356 u24 24),Z2189,Z2189⟩,⟨(R u106 Z2978 106),(R Z7369 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z692 u16 16),Z4362,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1485 93),Z5430,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2482 u110 110) u111 111),Z6576,(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩,⟨(R Z3233 u64 64),Z7546,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z999,(R Z4540 u96 96),Z999,Z999⟩,⟨Z1754,Z5597,Z1754,Z1754⟩,⟨(R u113 Z2617 113),(R Z6837 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3458,(R (R Z7704 u28 28) u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z139,Z3799,Z139,Z139⟩,⟨Z1179,(R Z4828 u72 72),Z1179,Z1179⟩,⟨(R u103 Z2022 103),Z5980,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2841,Z7174,Z2841,Z2841⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4130,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1359,(R Z5143 u96 96),Z1359,Z1359⟩,⟨Z2231,Z6424,Z2231,Z2231⟩,⟨(R u60 Z3009 60),Z7494,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4404,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1506 29),Z5471,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2515 113),Z6648,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3311 u124 124),(R (R Z7577 u24 24) u64 64),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨Z1032,Z4583,Z1032,Z1032⟩,⟨Z1811,Z5645,Z1811,Z1811⟩,⟨(R Z2675 u124 124),Z6858,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3531,(R Z7730 u28 28),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,Z7735,(R u1 Z5 1)⟩,⟨Z1037,Z4588,Z1037,Z1037⟩,⟨Z1821,(R Z5653 u96 96),Z1821,Z1821⟩,⟨(R Z2680 u124 124),Z6865,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u12 Z155 12),Z3820,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1186,(R Z4837 u72 72),Z1186,Z1186⟩,⟨(R (R u103 (R Z2029 u101 101) 103) u111 111),Z5996,(R (R u103 (R Z2029 u101 101) 103) u111 111),(R (R u103 (R Z2029 u101 101) 103) u111 111)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7205,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4143,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1380,Z5155,Z1380,Z1380⟩,⟨(R Z2240 u111 111),Z6444,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3037,(R (R Z7501 u24 24) u28 28),Z3037,Z3037⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4418,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1531 93),Z5498,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),Z6668,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3316 u96 96) u124 124),Z7609,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,Z7771,(R u65 Z31 65)⟩,⟨Z1101,Z4702,Z1101,Z1101⟩,⟨Z1837,Z5707,Z1837,Z1837⟩,⟨Z2764,(R Z6947 u24 24),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z206 1),Z3863,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z4864 u72 72),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u103 Z2064 103),(R Z6060 u28 28),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2882,(R Z7241 u28 28),Z2882,Z2882⟩⟩,⟨⟨(R u106 Z503 106),Z4186,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1402,Z5353,Z1402,Z1402⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z6491 u24 24) u64 64),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u60 Z3066 60),(R Z7517 u28 28),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z932,Z4463,Z932,Z932⟩,⟨(R u93 Z1592 93),Z5530,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2553 113),Z6757,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3351,(R Z7645 u24 24),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,Z7805,(R u65 Z65 65)⟩,⟨Z1133,(R Z4754 u72 72),Z1133,Z1133⟩,⟨Z1857,Z5774,Z1857,Z1857⟩,⟨Z2791,(R (R Z6991 u28 28) u64 64),Z2791,Z2791⟩⟩,⟨⟨(R u102 Z283 102),Z3885,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1307,(R Z5091 u96 96),Z1307,Z1307⟩,⟨(R u106 Z2171 106),Z6200,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2928 113),Z7317,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z569 12),Z4318,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1469 29),Z5408,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2394 45),Z6540,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3195,Z7535,Z3195,Z3195⟩⟩,⟨⟨Z979,(R Z4514 u96 96),Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5576,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2590 49),(R Z6822 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3417,(R Z7683 u24 24),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R Z7836 u64 64),(R u1 Z104 1)⟩,⟨Z1165,(R Z4809 u72 72),Z1165,Z1165⟩,⟨(R u102 Z1963 102),Z5865,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2822,Z7093,Z2822,Z2822⟩⟩,⟨⟨(R u103 Z342 103),(R Z4026 u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1347,Z5121,Z1347,Z1347⟩,⟨Z2210,Z6380,Z2210,Z2210⟩,⟨(R u106 Z2991 106),(R Z7382 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u80 Z711 80),Z4370,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1492 93),Z5441,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2495 49),Z6596,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3246,Z7552,Z3246,Z3246⟩⟩,⟨⟨Z1020,(R Z4550 u96 96),Z1020,Z1020⟩,⟨(R Z1787 u39 39),(R Z5606 u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u60 Z2643 60),Z6842,(R u60 Z2643 60),(R u60 Z2643 60)⟩,⟨Z3496,(R Z7712 u28 28),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,Z7743,(R u1 Z18 1)⟩,⟨Z1042,Z4677,Z1042,Z1042⟩,⟨Z1825,(R Z5661 u96 96),Z1825,Z1825⟩,⟨(R u113 Z2714 113),(R Z6873 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3825,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1195,(R Z4844 u72 72),Z1195,Z1195⟩,⟨Z2049,Z6012,Z2049,Z2049⟩,⟨Z2868,Z7209,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z452 65),Z4150,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1384 u28 28),Z5181,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u60 Z2248 60),(R (R Z6452 u24 24) u28 28),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3043,(R Z7505 u24 24),Z3043,Z3043⟩⟩,⟨⟨Z901,(R Z4426 u96 96),Z901,Z901⟩,⟨(R u93 Z1535 93),Z5509,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2525 49),(R Z6688 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3320,(R Z7626 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,Z7777,(R u1 Z37 1)⟩,⟨(R Z1116 u24 24),Z4706,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1844,(R Z5715 u96 96),Z1844,Z1844⟩,⟨Z2771,Z6951,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z232 65),Z3873,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1255 29),(R Z4892 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2073,Z6116,Z2073,Z2073⟩,⟨Z2886,Z7272,Z2886,Z2886⟩⟩,⟨⟨Z512,(R Z4270 u96 96),Z512,Z512⟩,⟨Z1408,(R Z5363 u96 96),Z1408,Z1408⟩,⟨(R u45 Z2300 45),(R Z6504 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3105,(R (R Z7521 u28 28) u64 64),Z3105,Z3105⟩⟩,⟨⟨Z941,(R Z4470 u96 96),Z941,Z941⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z5537 u96 96),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2557 113),(R Z6794 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3361,(R (R Z7659 u24 24) u64 64),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R Z7811 u64 64),(R u65 Z69 65)⟩,⟨Z1137,(R Z4762 u72 72),Z1137,Z1137⟩,⟨Z1861,Z5781,Z1861,Z1861⟩,⟨(R Z2808 u39 39),Z7039,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u102 Z293 102),(R Z3979 u72 72),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1327,Z5098,Z1327,Z1327⟩,⟨(R u106 Z2178 106),(R Z6232 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2942,(R Z7335 u24 24),Z2942,Z2942⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4328 u96 96),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1473 29),Z5417,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6556,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3206,Z7539,Z3206,Z3206⟩⟩,⟨⟨Z984,(R Z4531 u96 96),Z984,Z984⟩,⟨(R Z1735 u38 38),Z5583,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2604 113),(R (R Z6828 u24 24) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3434,(R Z7689 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,(R Z7847 u64 64),(R u65 Z118 65)⟩,⟨(R Z1170 u24 24),(R Z4816 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),Z5890,(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,⟨(R u103 Z2829 103),(R (R Z7117 u24 24) u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R Z4032 u72 72),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1352,Z5126,Z1352,Z1352⟩,⟨Z2217,Z6396,Z2217,Z2217⟩,⟨(R u60 Z3000 60),(R Z7396 u64 64),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z4380 u96 96),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5449,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2508 113),Z6612,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3260 u111 111),(R Z7560 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z1024,Z4567,Z1024,Z1024⟩,⟨(R u103 Z1796 103),Z5615,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u60 Z2648 60),Z6849,(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3503,(R Z7720 u28 28),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,Z7749,(R u65 Z22 65)⟩,⟨(R u29 Z1057 29),Z4687,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1829,Z5668,Z1829,Z1829⟩,⟨Z2736,(R Z6882 u64 64),Z2736,Z2736⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3829,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1199,(R (R Z4849 u72 72) u96 96),Z1199,Z1199⟩,⟨(R (R Z2053 u38 38) u39 39),(R Z6025 u64 64),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2873,(R Z7215 u24 24),Z2873,Z2873⟩⟩,⟨⟨(R u12 Z462 12),Z4167,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1390,Z5325,Z1390,Z1390⟩,⟨(R u60 Z2259 60),(R Z6468 u24 24),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3047 u124 124),(R Z7509 u24 24),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z920,Z4431,Z920,Z920⟩,⟨(R u29 Z1554 29),Z5516,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2529 49),Z6704,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3327,(R (R Z7637 u24 24) u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,(R Z7786 u64 64),(R u1 Z41 1)⟩,⟨(R Z1121 u24 24),Z4715,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1849,(R Z5741 u96 96),Z1849,Z1849⟩,⟨Z2775,Z6956,Z2775,Z2775⟩⟩,⟨⟨Z250,Z3877,Z250,Z250⟩,⟨(R u29 Z1267 29),(R Z4897 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6148,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2890,Z7307,Z2890,Z2890⟩⟩,⟨⟨(R Z538 u15 15),Z4294,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1412,Z5376,Z1412,Z1412⟩,⟨(R u45 Z2312 45),(R Z6520 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7525,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z959,Z4494,Z959,Z959⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5545,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2576 49),(R Z6806 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3382,(R Z7667 u24 24),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,Z7821,(R u1 Z90 1)⟩,⟨Z1143,(R (R Z4788 u72 72) u96 96),Z1143,Z1143⟩,⟨Z1865,Z5788,Z1865,Z1865⟩,⟨(R Z2812 u39 39),(R Z7084 u28 28),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z306,(R Z3994 u72 72),Z306,Z306⟩,⟨(R Z1333 u28 28),(R Z5104 u96 96),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z6289 u64 64),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u60 Z2957 60),(R (R Z7352 u28 28) u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4351,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1477 29),Z5425,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u80 Z2479 80),(R Z6567 u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3211,Z7543,Z3211,Z3211⟩⟩,⟨⟨Z989,(R Z4536 u96 96),Z989,Z989⟩,⟨(R u102 Z1750 102),Z5593,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2614 113),(R Z6832 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3454,(R Z7697 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1175,(R Z4824 u72 72),Z1175,Z1175⟩,⟨(R u103 Z2009 103),Z5964,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2833 103),(R Z7126 u28 28),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z366,(R Z4046 u72 72),Z366,Z366⟩,⟨Z1356,Z5137,Z1356,Z1356⟩,⟨Z2225,Z6412,Z2225,Z2225⟩,⟨(R u60 Z3005 60),Z7491,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z830,Z4399,Z830,Z830⟩,⟨(R u29 Z1503 29),(R Z5463 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2512 113),Z6632,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3293,(R (R Z7567 u24 24) u28 28),Z3293,Z3293⟩⟩,⟨⟨Z1028,Z4572,Z1028,Z1028⟩,⟨(R u103 Z1808 103),Z5641,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2667,(R Z6855 u64 64),Z2667,Z2667⟩,⟨Z3512,(R (R Z7726 u28 28) u64 64),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,Z7761,(R u65 Z26 65)⟩,⟨(R u93 Z1082 93),Z4694,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1833,Z5696,Z1833,Z1833⟩,⟨Z2752,(R Z6905 u24 24),Z2752,Z2752⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3858,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1234,(R (R Z4857 u72 72) u96 96),Z1234,Z1234⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6052,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨Z2877,(R Z7230 u24 24),Z2877,Z2877⟩⟩,⟨⟨Z491,Z4174,Z491,Z491⟩,⟨Z1394,Z5338,Z1394,Z1394⟩,⟨(R u106 Z2269 106),(R Z6481 u24 24),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3051,(R Z7513 u28 28),Z3051,Z3051⟩⟩,⟨⟨Z927,Z4451,Z927,Z927⟩,⟨(R u29 Z1566 29),(R Z5521 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2549 113),(R Z6736 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3335,(R (R Z7641 u24 24) u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,Z7797,(R u1 Z45 1)⟩,⟨Z1127,Z4731,Z1127,Z1127⟩,⟨Z1853,(R Z5746 u96 96),Z1853,Z1853⟩,⟨(R u102 Z2780 102),(R Z6975 u24 24),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3881,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u93 Z1287 93),(R Z5077 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2164 106),(R Z6185 u24 24),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u49 Z2895 49),Z7311,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u79 Z556 79),Z4309,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5381,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2333 45),(R (R Z6529 u28 28) u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3180 u64 64),(R Z7530 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z968,Z4506,Z968,Z968⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5550,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),(R (R Z6818 u24 24) u28 28),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3395,(R Z7679 u24 24),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,Z7830,(R u1 Z100 1)⟩,⟨Z1147,(R Z4798 u72 72),Z1147,Z1147⟩,⟨Z1869,Z5858,Z1869,Z1869⟩,⟨Z2818,Z7088,Z2818,Z2818⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),(R (R Z4006 u72 72) u96 96),(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨Z1341,Z5113,Z1341,Z1341⟩,⟨Z2197,(R Z6360 u28 28),Z2197,Z2197⟩,⟨Z2979,Z7370,Z2979,Z2979⟩⟩,⟨⟨(R Z694 u16 16),Z4364,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1486 93),(R Z5432 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),Z6580,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3234 u64 64),Z7547,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1005,(R Z4546 u96 96),Z1005,Z1005⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5598 u96 96),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2626,(R (R Z6838 u28 28) u64 64),Z2626,Z2626⟩,⟨Z3488,(R Z7705 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3800,Z141,Z141⟩,⟨Z1180,(R Z4832 u72 72),Z1180,Z1180⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u111 111),(R Z5981 u24 24),(R (R u103 (R Z2024 u101 101) 103) u111 111),(R (R u103 (R Z2024 u101 101) 103) u111 111)⟩,⟨Z2843,(R Z7176 u24 24),Z2843,Z2843⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4134,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1360,(R Z5147 u96 96),Z1360,Z1360⟩,⟨Z2235,Z6428,Z2235,Z2235⟩,⟨Z3011,Z7495,Z3011,Z3011⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4407,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1507 29),Z5472,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2516 113),(R Z6652 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7586 u28 28),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z1033,Z4584,Z1033,Z1033⟩,⟨Z1815,Z5646,Z1815,Z1815⟩,⟨(R Z2676 u124 124),Z6861,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3536,(R (R Z7731 u28 28) u64 64),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3570,(R Z7740 u64 64),(R u1 Z8 1)⟩,⟨Z1038,Z4673,Z1038,Z1038⟩,⟨Z1822,(R Z5657 u96 96),Z1822,Z1822⟩,⟨(R u49 Z2682 49),Z6867,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z158 12),Z3821,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1187,(R (R Z4838 u72 72) u96 96),Z1187,Z1187⟩,⟨Z2030,Z6000,Z2030,Z2030⟩,⟨(R (R Z2865 u24 24) u64 64),Z7206,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4146 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1381 u28 28),Z5156,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R Z2241 u111 111),(R Z6448 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3038,(R Z7502 u24 24),Z3038,Z3038⟩⟩,⟨⟨Z883,Z4419,Z883,Z883⟩,⟨(R u93 Z1532 93),Z5499,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2522,(R Z6672 u64 64),Z2522,Z2522⟩,⟨Z3317,(R Z7611 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z7774,(R u65 Z34 65)⟩,⟨Z1102,Z4703,Z1102,Z1102⟩,⟨Z1838,(R Z5711 u96 96),Z1838,Z1838⟩,⟨(R u102 Z2768 102),(R Z6948 u28 28),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z218,Z3864,Z218,Z218⟩,⟨(R (R Z1252 u72 72) u96 96),(R Z4867 u72 72),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨(R u102 Z2067 102),Z6068,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2883,(R (R Z7247 u28 28) u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u106 Z504 106),Z4187,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1403,Z5357,Z1403,Z1403⟩,⟨(R u45 Z2297 45),(R (R Z6492 u24 24) u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z7518 u28 28),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨Z933,Z4465,Z933,Z933⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5531,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2554 113),(R Z6763 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3352,(R (R Z7651 u24 24) u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,Z7806,(R u65 Z66 65)⟩,⟨Z1134,(R Z4755 u72 72),Z1134,Z1134⟩,⟨Z1858,Z5775,Z1858,Z1858⟩,⟨Z2796,(R Z7008 u64 64),Z2796,Z2796⟩⟩,⟨⟨Z290,Z3886,Z290,Z290⟩,⟨Z1315,Z5092,Z1315,Z1315⟩,⟨(R u106 Z2172 106),Z6208,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2933 113),Z7318,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z574 12),Z4322,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1470 29),Z5410,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2435,Z6544,Z2435,Z2435⟩,⟨Z3197,Z7536,Z3197,Z3197⟩⟩,⟨⟨Z980,(R Z4515 u96 96),Z980,Z980⟩,⟨Z1712,Z5577,Z1712,Z1712⟩,⟨(R u49 Z2591 49),(R Z6823 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3427,(R (R Z7684 u24 24) u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R Z7842 u64 64),(R u65 Z115 65)⟩,⟨Z1166,(R Z4813 u72 72),Z1166,Z1166⟩,⟨(R u102 Z1966 102),Z5868,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u103 Z2823 103),(R Z7094 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4027 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1348,Z5122,Z1348,Z1348⟩,⟨Z2211,Z6384,Z2211,Z2211⟩,⟨(R u106 Z2992 106),(R Z7387 u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R (R Z722 u77 77) u110 110),Z4374,(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,⟨(R u93 Z1493 93),Z5442,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2505 49),(R Z6600 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3255,Z7555,Z3255,Z3255⟩⟩,⟨⟨Z1021,(R Z4551 u96 96),Z1021,Z1021⟩,⟨(R Z1788 u39 39),(R Z5607 u96 96),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u60 Z2645 60),Z6843,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3498,(R Z7715 u28 28),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,Z7745,(R u65 Z19 65)⟩,⟨(R u29 Z1044 29),Z4679,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1826,(R Z5662 u96 96),Z1826,Z1826⟩,⟨(R u113 Z2720 113),Z6875,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z164,Z3826,Z164,Z164⟩,⟨Z1196,(R Z4845 u72 72),Z1196,Z1196⟩,⟨Z2050,Z6016,Z2050,Z2050⟩,⟨Z2870,Z7211,Z2870,Z2870⟩⟩,⟨⟨(R Z455 u77 77),Z4151,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1385 u28 28),Z5182,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u12 Z2249 12),(R Z6456 u24 24),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3044,(R Z7506 u24 24),Z3044,Z3044⟩⟩,⟨⟨Z905,(R Z4427 u96 96),Z905,Z905⟩,⟨(R u93 Z1536 93),(R Z5510 u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2526 49),Z6692,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3321,(R (R Z7633 u24 24) u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,Z7780,(R u1 Z38 1)⟩,⟨(R Z1117 u24 24),Z4707,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1846,(R Z5716 u96 96),Z1846,Z1846⟩,⟨(R u102 Z2772 102),Z6952,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R (R Z244 u77 77) u101 101),Z3874,(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨(R u29 Z1260 29),(R Z4893 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2083,Z6120,Z2083,Z2083⟩,⟨Z2887,(R Z7282 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u12 Z516 12),(R Z4272 u96 96),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1409,(R Z5368 u96 96),Z1409,Z1409⟩,⟨(R u45 Z2301 45),(R Z6508 u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7522,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z953,(R Z4471 u96 96),Z953,Z953⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z5538 u96 96),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2558 113),(R Z6795 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3372,(R Z7660 u24 24),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R Z7816 u64 64),(R u65 Z71 65)⟩,⟨Z1138,(R Z4764 u72 72),Z1138,Z1138⟩,⟨Z1862,Z5782,Z1862,Z1862⟩,⟨Z2809,Z7054,Z2809,Z2809⟩⟩,⟨⟨(R Z294 u72 72),(R Z3980 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1328 u28 28),Z5100,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u106 Z2182 106),(R Z6248 u24 24),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2946,(R Z7336 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4346,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1474 29),Z5418,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6560,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3207 u110 110),Z7540,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z985,(R Z4532 u96 96),Z985,Z985⟩,⟨(R Z1736 u42 42),Z5586,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2605 113),(R Z6829 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3437,(R Z7690 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3771,(R Z7848 u64 64),(R u65 Z125 65)⟩,⟨(R Z1171 u24 24),(R Z4820 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),Z5938,(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,⟨(R u103 Z2830 103),(R Z7121 u28 28),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z354,(R Z4034 u72 72),Z354,Z354⟩,⟨Z1353,(R Z5127 u96 96),Z1353,Z1353⟩,⟨Z2219,(R Z6400 u64 64),Z2219,Z2219⟩,⟨(R u60 Z3002 60),(R Z7397 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4383,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1500,(R Z5454 u96 96),Z1500,Z1500⟩,⟨(R u113 Z2509 113),Z6620,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3261 u111 111),Z7561,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z1025,Z4569,Z1025,Z1025⟩,⟨(R u103 Z1797 103),Z5616,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2651,Z6850,Z2651,Z2651⟩,⟨Z3505,(R Z7721 u28 28),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R Z7753 u64 64),(R u65 Z23 65)⟩,⟨(R u93 Z1070 93),Z4690,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,Z5670,Z1830,Z1830⟩,⟨Z2743,(R Z6883 u64 64),Z2743,Z2743⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3830,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1200,(R (R Z4853 u72 72) u96 96),Z1200,Z1200⟩,⟨(R Z2055 u39 39),(R Z6028 u64 64),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2874,(R (R Z7227 u24 24) u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u12 Z470 12),Z4170,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1391,Z5328,Z1391,Z1391⟩,⟨(R u12 Z2260 12),(R Z6472 u24 24),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3048 u124 124),(R Z7510 u24 24),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z923,Z4446,Z923,Z923⟩,⟨(R u29 Z1555 29),Z5517,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2530 49),(R Z6708 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3328,(R (R Z7638 u24 24) u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,Z7789,(R u1 Z42 1)⟩,⟨Z1122,Z4718,Z1122,Z1122⟩,⟨Z1850,(R Z5742 u96 96),Z1850,Z1850⟩,⟨(R u102 Z2776 102),Z6957,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z259,Z3878,Z259,Z259⟩,⟨Z1278,(R Z4899 u72 72),Z1278,Z1278⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6168 u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2891,(R Z7308 u24 24),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z550 79),Z4296,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1441,Z5377,Z1441,Z1441⟩,⟨(R u109 Z2323 109),(R Z6524 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7527,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z960,Z4495,Z960,Z960⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5546,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2577 49),(R Z6807 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3384,(R Z7671 u24 24),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3737,(R Z7822 u64 64),(R u1 Z91 1)⟩,⟨Z1144,(R Z4789 u72 72),Z1144,Z1144⟩,⟨Z1866,Z5853,Z1866,Z1866⟩,⟨(R Z2813 u39 39),Z7085,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z321 u15 15),(R Z3995 u72 72),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1335,Z5105,Z1335,Z1335⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6292 u64 64),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u60 Z2959 60),(R Z7361 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4352,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1483 29),Z5426,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u80 Z2480 80),(R Z6568 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3229,Z7544,Z3229,Z3229⟩⟩,⟨⟨Z992,(R Z4538 u96 96),Z992,Z992⟩,⟨(R u102 Z1751 102),Z5594,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2615 113),(R Z6833 u28 28),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3455,(R Z7699 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1177,(R Z4825 u72 72),Z1177,Z1177⟩,⟨(R u103 Z2010 103),Z5968,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2835,(R (R Z7127 u28 28) u64 64),Z2835,Z2835⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4047 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1357,(R Z5138 u96 96),Z1357,Z1357⟩,⟨Z2229,Z6416,Z2229,Z2229⟩,⟨(R u60 Z3006 60),Z7492,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4402,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1504 29),Z5468,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2513 113),Z6636,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3298,(R Z7572 u24 24),Z3298,Z3298⟩⟩,⟨⟨Z1029,Z4575,Z1029,Z1029⟩,⟨(R u103 Z1809 103),Z5642,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2670,Z6856,Z2670,Z2670⟩,⟨Z3527,(R Z7728 u28 28),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3617,(R Z7768 u64 64),(R u65 Z27 65)⟩,⟨(R u93 Z1083 93),Z4695,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,Z5698,Z1834,Z1834⟩,⟨(R Z2757 u38 38),Z6918,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3859,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1240,(R (R Z4858 u72 72) u96 96),Z1240,Z1240⟩,⟨(R u103 (R u102 Z2059 102) 103),(R Z6056 u24 24),(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2878,(R Z7231 u24 24),Z2878,Z2878⟩⟩,⟨⟨(R u106 Z492 106),Z4175,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1395,Z5342,Z1395,Z1395⟩,⟨(R u106 Z2270 106),(R Z6484 u24 24),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u60 Z3054 60),(R Z7514 u28 28),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z929,Z4452,Z929,Z929⟩,⟨(R u29 Z1568 29),Z5522,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2550 113),Z6741,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3337,(R (R (R Z7642 u24 24) u28 28) u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,Z7798,(R u65 Z62 65)⟩,⟨Z1128,Z4732,Z1128,Z1128⟩,⟨Z1854,(R Z5748 u96 96),Z1854,Z1854⟩,⟨Z2782,(R Z6979 u24 24),Z2782,Z2782⟩⟩,⟨⟨(R Z270 u38 38),Z3882,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1292 93),Z5078,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2165 106),(R Z6187 u24 24),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u49 Z2908 49),Z7312,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u79 Z557 79),Z4310,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),Z5403,(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2339 45),(R (R Z6531 u28 28) u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3181 u64 64),Z7531,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z969,Z4507,Z969,Z969⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5572,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),(R Z6819 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3397,(R Z7680 u24 24),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3760,(R Z7831 u64 64),(R u1 Z101 1)⟩,⟨Z1148,(R Z4799 u72 72),Z1148,Z1148⟩,⟨Z1870,Z5859,Z1870,Z1870⟩,⟨(R u103 Z2819 103),Z7089,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),(R (R Z4007 u72 72) u96 96),(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1344,Z5114,Z1344,Z1344⟩,⟨Z2198,Z6364,Z2198,Z2198⟩,⟨(R u106 Z2982 106),Z7375,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R Z695 u16 16),Z4365,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1488 93),Z5437,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2491 49),Z6584,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3235 u64 64),Z7548,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R Z4547 u96 96),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5602 u96 96),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2628,Z6839,Z2628,Z2628⟩,⟨Z3489,(R Z7706 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3810,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1181,(R Z4833 u72 72),Z1181,Z1181⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u111 111),(R Z5984 u24 24),(R (R u103 (R Z2025 u101 101) 103) u111 111),(R (R u103 (R Z2025 u101 101) 103) u111 111)⟩,⟨Z2846,Z7202,Z2846,Z2846⟩⟩,⟨⟨(R u1 Z408 1),Z4138,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1374,Z5151,Z1374,Z1374⟩,⟨(R Z2236 u111 111),Z6432,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3012,Z7498,Z3012,Z3012⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4414,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1508 29),Z5494,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2517 113),Z6656,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3313 u96 96) u124 124),(R (R Z7587 u28 28) u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z1034,Z4585,Z1034,Z1034⟩,⟨Z1818,Z5648,Z1818,Z1818⟩,⟨Z2677,(R Z6862 u64 64),Z2677,Z2677⟩,⟨Z3540,(R (R Z7732 u28 28) u64 64),Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36072 ok36072)
