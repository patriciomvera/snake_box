import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s38632 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 135256305746036) (lf 57349)) (node (lf 10330573028832560971784) (lf 548904) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076653869361651925158) (lf 10603528222) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827037) (lf 17181311131) (lf 1827037) (lf 1827037))) (node (node (lf 7305658333200028598407) (lf 3457327) (lf 118759067680848) (lf 7305658333200028598407)) (node (lf 88255274414894044026257412) (lf 14362001475) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559197) (lf 7822203208151649861676) (lf 12953559197) (lf 12953559197)) (node (lf 1990851) (lf 7969822176946659196936) (lf 1990851) (lf 1990851))) (node (node (lf 9731956875) (lf 3375457) (lf 9731956875) (lf 9731956875)) (node (lf 97318390292645) (lf 116557896908816) (lf 97318390292645) (lf 97318390292645)) (node (lf 1761479) (lf 7822284278442500816950) (lf 1761479) (lf 1761479)) (node (lf 16040943787) (lf 82473304375316) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339658901) (lf 819744752580083736) (lf 99516339658901) (lf 99516339658901)) (node (lf 92487031301390908245950482) (lf 6346391615862070296604) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762089264516544363790356) (lf 1098963530759962638) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852433461) (lf 127554355527716) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1335435) (lf 3195149) (lf 7231952429390097743908) (lf 1335435)) (node (lf 237595) (lf 963865988708352046) (lf 237595) (lf 237595)) (node (lf 11511025036863824265240) (lf 8264952079822667284510) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 761885) (lf 5460866824533992112136) (lf 761885) (lf 761885))) (node (node (lf 10268844169) (lf 3391803) (lf 140753998577782) (lf 10268844169)) (node (lf 56628003266567) (lf 7084234350616960499728) (lf 56628003266567) (lf 56628003266567)) (node (lf 12819292319) (lf 105564659515436) (lf 12819292319) (lf 12819292319)) (node (lf 15638241445) (lf 11812306956) (lf 15638241445) (lf 15638241445))) (node (node (lf 9346855575561) (lf 3309929) (lf 9346855575561) (lf 9346855575561)) (node (lf 8707709974640019669132) (lf 6346391613663047041048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15637979273) (lf 116561118134336) (lf 15637979273) (lf 15637979273)) (node (lf 1957999) (lf 7231862348601457147924) (lf 1957999) (lf 1957999))) (node (node (lf 30238247673875) (lf 89620666974236) (lf 30238247673875) (lf 30238247673875)) (node (lf 64324987297813) (lf 10469310492) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587159) (lf 140747554906134) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781975) (lf 17181229094) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 9463472261) (lf 3424537) (lf 9076843009546522525732) (lf 9463472261)) (node (lf 990895282651873428) (lf 864791194952532022) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516147) (lf 8265105202209998159902) (lf 516147) (lf 516147)) (node (lf 1826975) (lf 6124994647185017716744) (lf 1826975) (lf 1826975))) (node (node (lf 24740957888517) (lf 3260741) (lf 24740957888517) (lf 24740957888517)) (node (lf 57728185999399) (lf 7822131135164449013776) (lf 57728185999399) (lf 57728185999399)) (node (lf 869299194305118384) (lf 100067235512366) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7986798631) (lf 9076536751577721241612) (lf 7986798631) (lf 7986798631))) (node (node (lf 96766755192968) (lf 3277175) (lf 96766755192968) (lf 96766755192968)) (node (lf 105015240155279) (lf 8264916047727113371672) (lf 105015240155279) (lf 105015240155279)) (node (lf 129757137633420) (lf 698134917183275016) (lf 129757137633420) (lf 129757137633420)) (node (lf 1657386792662171728) (lf 90170020102166) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 118208171548823) (lf 1080953531236483100) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702859460757) (lf 7084360458003596869660) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076770979996205891734) (lf 2056272) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248985273) (lf 127555697705016) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 2617368583) (lf 3309861) (lf 8560262118987189125158) (lf 2617368583)) (node (lf 1335331) (lf 12885450816) (lf 1335331) (lf 1335331)) (node (lf 1400987) (lf 963870381587218472) (lf 1400987) (lf 1400987)) (node (lf 827427) (lf 792723703497785352) (lf 827427) (lf 827427))) (node (node (lf 10537246853) (lf 3260753) (lf 10537246853) (lf 10537246853)) (node (lf 11611234443) (lf 6715398548333900709904) (lf 11611234443) (lf 11611234443)) (node (lf 1459221259480481796) (lf 8264961099116549947444) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621353597059760168) (lf 6125057700878335901710) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 29139004465171) (lf 878287698908119056) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751783057) (lf 7822284261949826400280) (lf 106114751783057) (lf 106114751783057)) (node (lf 1728595) (lf 140754333794312) (lf 1728595) (lf 1728595)) (node (lf 1153054011731804336) (lf 7305658333195195957270) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 7896026205551422750854) (lf 10940039198) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65424633258023) (lf 7896161312436369653788) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777879) (lf 747687708499165220) (lf 1777879) (lf 1777879)) (node (lf 208914994790492) (lf 15972810832) (lf 208914994790492) (lf 208914994790492))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 6789149506826970382372) (lf 155659)) (node (lf 101715094462601) (lf 819749701120606252) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653868811560468630) (lf 7822194193255813709854) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 1130534360702631992) (lf 1827027) (lf 1827027))) (node (node (lf 22541666230281) (lf 3375413) (lf 17181311056) (lf 22541666230281)) (node (lf 810742502000967812) (lf 15033172003) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 864795044384964764) (lf 7084360466799689891884) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7852597349) (lf 8560262102494514708488) (lf 7852597349) (lf 7852597349))) (node (node (lf 96217938927759) (lf 3490145) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915728511141) (lf 131951059927056) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430036103) (lf 7896161326730020814902) (lf 14430036103) (lf 14430036103)) (node (lf 7315742765) (lf 90169885884436) (lf 7315742765) (lf 7315742765))) (node (node (lf 117110136316053) (lf 954870333587488792) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388627) (lf 7822131141761518780444) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319301) (lf 972862741596012564) (lf 134704470319301) (lf 134704470319301)) (node (lf 134706483601589) (lf 135250937036836) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 7158066364012550996100) (lf 3244303) (lf 1153022670682914852) (lf 7158066364012550996100)) (node (lf 1302683) (lf 13087653934) (lf 1302683) (lf 1302683)) (node (lf 12416639157) (lf 8264961087021922041886) (lf 12416639157) (lf 12416639157)) (node (lf 1810645) (lf 6051171642093026263048) (lf 1810645) (lf 1810645))) (node (node (lf 2885787659) (lf 3522875) (lf 1153051259327840312) (lf 2885787659)) (node (lf 100617059360903) (lf 83572547584016) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187619047702584) (lf 116559775957036) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 9395896332) (lf 16443547845) (lf 16443547845))) (node (node (lf 1224988445433233416) (lf 3244397) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 61026049810471) (lf 7895918115857467949080) (lf 61026049810471) (lf 61026049810471)) (node (lf 127556637982856) (lf 123158187999296) (lf 127556637982856) (lf 127556637982856)) (node (lf 16175194343) (lf 9076536755975767752724) (lf 16175194343) (lf 16175194343))) (node (node (lf 47832447000599) (lf 783715955829489692) (lf 47832447000599) (lf 47832447000599)) (node (lf 93091568025196665124454420) (lf 7822194192156302082076) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65426780905495) (lf 11141341222) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 1441872) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 10000375941) (lf 3473693) (lf 891809494383247398) (lf 10000375941)) (node (lf 34636696838159) (lf 963877534855512118) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564861) (lf 123155906297886) (lf 1564861) (lf 1564861)) (node (lf 12986944728738600517712) (lf 90169080578056) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95117487743115) (lf 3211591) (lf 95117487743115) (lf 95117487743115)) (node (lf 57727112224777) (lf 774698303698042896) (lf 57727112224777) (lf 57727112224777)) (node (lf 1153027620231119024) (lf 8855301942174068244526) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638257863) (lf 6789077437138304417806) (lf 15638257863) (lf 15638257863))) (node (node (lf 3422724115) (lf 3187075) (lf 3422724115) (lf 3422724115)) (node (lf 131403384971431) (lf 7895990173451506008088) (lf 131403384971431) (lf 131403384971431)) (node (lf 15973728454) (lf 10402988040) (lf 15973728454) (lf 15973728454)) (node (lf 141303419363565) (lf 108861718052886) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 100615985488019) (lf 13087506460) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857885867424759956) (lf 8855247889082935050268) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348821) (lf 15570526312) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248887001) (lf 135252279214136) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 4765048839) (lf 3260711) (lf 101166881570872) (lf 4765048839)) (node (lf 417827) (lf 963886881576763476) (lf 417827) (lf 417827)) (node (lf 4362575925) (lf 963886874261880872) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 1153011673687425032) (lf 1892581) (lf 1892581))) (node (node (lf 1171471) (lf 3539285) (lf 1171471) (lf 1171471)) (node (lf 8633859947400709554314) (lf 7822230214356251344912) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1613957) (lf 8265006135112823734324) (lf 1613957) (lf 1613957)) (node (lf 16175145191) (lf 7969732108252646506510) (lf 16175145191) (lf 16175145191))) (node (node (lf 46732801155093) (lf 963877532305375248) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607917) (lf 105563317338136) (lf 132504104607917) (lf 132504104607917)) (node (lf 16309199059) (lf 882790748511567884) (lf 16309199059) (lf 16309199059)) (node (lf 7986896947) (lf 1044931880640380950) (lf 7986896947) (lf 7986896947))) (node (node (lf 48929945346069) (lf 95668450738216) (lf 48929945346069) (lf 48929945346069)) (node (lf 93696104730989123407855638) (lf 8265105201110486532124) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272277) (lf 1044925283906158628) (lf 15101272277) (lf 15101272277)) (node (lf 1711431637323710524) (lf 129756868477016) (lf 1711431637323710524) (lf 1711431637323710524))))) (node (node (node (node (lf 1204357) (lf 3358983) (lf 1153012775078117412) (lf 1204357)) (node (lf 119309428007049) (lf 963864889196724268) (lf 119309428007049) (lf 119309428007049)) (node (lf 31339772813337) (lf 94568603549726) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728667) (lf 1107993270875504708) (lf 1728667) (lf 1728667))) (node (node (lf 9740061028098951421958) (lf 3359031) (lf 140751985311832) (lf 9740061028098951421958)) (node (lf 8412526040113556504708) (lf 16107462768) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592287) (lf 98967589650476) (lf 4362592287) (lf 4362592287)) (node (lf 7315693637) (lf 78074720927756) (lf 7315693637) (lf 7315693637))) (node (node (lf 10671480971) (lf 3195235) (lf 10671480971) (lf 10671480971)) (node (lf 130304812916909) (lf 6641530511643681980440) (lf 130304812916909) (lf 130304812916909)) (node (lf 14564253893) (lf 8265105215404137693238) (lf 14564253893) (lf 14564253893)) (node (lf 16175177963) (lf 9932767252) (lf 16175177963) (lf 16175177963))) (node (node (lf 117110136283269) (lf 1080947480969109528) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339638579237) (lf 86871887822876) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470204565) (lf 10403102742) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705544077493) (lf 107763280150566) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 2483101701) (lf 3490067) (lf 8781532974780047196196) (lf 2483101701)) (node (lf 10478020865789331144716) (lf 954862087988478004) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115288703129) (lf 7896071241543333707806) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510338135) (lf 1152999579059339272) (lf 6510338135) (lf 6510338135))) (node (node (lf 11476787339) (lf 3440961) (lf 11476787339) (lf 11476787339)) (node (lf 1035927981531652258) (lf 6641530507245635469328) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 175926223028280) (lf 8855446056262632734764) (lf 175926223028280) (lf 175926223028280)) (node (lf 7449944167) (lf 135249326424076) (lf 7449944167) (lf 7449944167))) (node (node (lf 79724190736521) (lf 3408241) (lf 79724190736521) (lf 79724190736521)) (node (lf 11142328842320922066958) (lf 819738698689347608) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1486246156182241290) (lf 117661971955796) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16040911023) (lf 972874286468104212) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832447049751) (lf 819744752848519196) (lf 47832447049751) (lf 47832447049751)) (node (lf 99517816152213) (lf 94568469331996) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 2056368) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249001705) (lf 15973351534) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 13221666949) (lf 3408159) (lf 1098975077242667046) (lf 13221666949)) (node (lf 10551960982613777399822) (lf 12214362166) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056381) (lf 11543085096) (lf 2056381) (lf 2056381)) (node (lf 1585320401323098192) (lf 9127460872) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 11610988683) (lf 3342663) (lf 11610988683) (lf 11610988683)) (node (lf 10920940896786378440712) (lf 963849490866176016) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 614467) (lf 8855392014166615818286) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 11812323342) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715651750) (lf 8264952076524132401176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130856783495310) (lf 138000521560072) (lf 130856783495310) (lf 130856783495310)) (node (lf 141303419363505) (lf 17181098006) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 118208171532423) (lf 819744752982736926) (lf 118208171532423) (lf 118208171532423)) (node (lf 1499191) (lf 7896026204447548293148) (lf 1499191) (lf 1499191)) (node (lf 1549291054346977364) (lf 15973179502) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1153056760913527000) (lf 135253084520516) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 11208302727) (lf 3244331) (lf 1071957878195994680) (lf 11208302727)) (node (lf 1466531) (lf 14227767331) (lf 1466531) (lf 1466531)) (node (lf 4094074925) (lf 1008923970718318632) (lf 4094074925) (lf 4094074925)) (node (lf 1876131) (lf 7969741112153366380552) (lf 1876131) (lf 1876131))) (node (node (lf 25840603766799) (lf 3277145) (lf 25840603766799) (lf 25840603766799)) (node (lf 59926403964941) (lf 8264961079325340647440) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295801989) (lf 8265096207105371308084) (lf 14295801989) (lf 14295801989)) (node (lf 1908965) (lf 1153011674090078222) (lf 1908965) (lf 1908965))) (node (node (lf 83418980840614172431630340) (lf 13087408144) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1080969475564880044) (lf 116558433779736) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16309182611) (lf 1107970729880502284) (lf 16309182611) (lf 16309182611)) (node (lf 16577880275) (lf 1153022669743390742) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759285257) (lf 116559171977256) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107859607) (lf 123155772080156) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843417) (lf 138000521805862) (lf 1843417) (lf 1843417)) (node (lf 141303419248833) (lf 17181638744) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1204359) (lf 3260681) (lf 1044931881579905060) (lf 1204359)) (node (lf 7969822186296669536392) (lf 11543273516) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953542185) (lf 95668115193886) (lf 35737953542185) (lf 35737953542185)) (node (lf 794717) (lf 1044953871208480856) (lf 794717) (lf 794717))) (node (node (lf 10268778631) (lf 3211577) (lf 140753059053672) (lf 10268778631)) (node (lf 30239321546759) (lf 684626310882066448) (lf 30239321546759) (lf 30239321546759)) (node (lf 12953575607) (lf 100067101294636) (lf 12953575607) (lf 12953575607)) (node (lf 6778560549) (lf 8559955859918876213260) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745222791) (lf 3178857) (lf 11745222791) (lf 11745222791)) (node (lf 6936768500368374268044) (lf 7895909108658213191704) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14564253833) (lf 131953610063926) (lf 14564253833) (lf 14564253833)) (node (lf 132507057823917) (lf 135249863294996) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7822230218758660702340) (lf 10201096216) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64324987412501) (lf 954848888546983964) (lf 64324987412501) (lf 64324987412501)) (node (lf 9002984002601856041108) (lf 972862741730230294) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1684411689229664310) (lf 127554489745446) (lf 1684411689229664310) (lf 1684411689229664310)))) (node (node (node (lf 4630618117) (lf 3162391) (lf 8560181053094384680996) (lf 4630618117)) (node (lf 85837127663780156267462668) (lf 1080962877555081268) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 864792845495992472) (lf 7896161313535881281566) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1843423) (lf 6789068426640514777096) (lf 1843423) (lf 1843423))) (node (node (lf 24740957888523) (lf 3547567) (lf 24740957888523) (lf 24740957888523)) (node (lf 31338833174565) (lf 8855139796094808195088) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115557171377) (lf 98967723868206) (lf 106115557171377) (lf 106115557171377)) (node (lf 7986864231) (lf 7231862344203410636812) (lf 7986864231) (lf 7986864231))) (node (node (lf 792713258540826760) (lf 3195253) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97318524510351) (lf 6641602569237720039448) (lf 97318524510351) (lf 97318524510351)) (node (lf 15839494340) (lf 8855446079352376918102) (lf 15839494340) (lf 15839494340)) (node (lf 62129856946257) (lf 972858889278717972) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615582834835) (lf 954870333855924252) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973625493) (lf 7895990175650529263644) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 13154607172) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577798329) (lf 107764488110136) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1543577607) (lf 3522847) (lf 8560118003799113007142) (lf 1543577607)) (node (lf 999886538786652302) (lf 1008911880586788928) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 2056383) (lf 11677319208) (lf 2056383) (lf 2056383)) (node (lf 140752589668568) (lf 134149546344456) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 95118293082253) (lf 3342667) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468875) (lf 6641602564839673528336) (lf 3154468875) (lf 3154468875)) (node (lf 1728707) (lf 117659421818926) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 118756785979406) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161436819) (lf 3539325) (lf 14161436819) (lf 14161436819)) (node (lf 8781505959233624260750) (lf 7822239225953552613400) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 184725470322704) (lf 1044920334828765192) (lf 184725470322704) (lf 184725470322704)) (node (lf 141303419314353) (lf 7305649325995941199894) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7895918115861830975622) (lf 963857187447791646) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772698647) (lf 7896071240443822080028) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384981) (lf 16846340214) (lf 14564384981) (lf 14564384981)) (node (lf 1153056760108089528) (lf 17181491270) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 13355835527) (lf 3440941) (lf 972886382975057990) (lf 13355835527)) (node (lf 55528894341157) (lf 1008923977362178134) (lf 55528894341157) (lf 55528894341157)) (node (lf 499757) (lf 15033172008) (lf 499757) (lf 499757)) (node (lf 1892515) (lf 828759097586679816) (lf 1892515) (lf 1892515))) (node (node (lf 9961448974183116652550) (lf 3391835) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11068532865973856059428) (lf 8855301925681393827856) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1468220762288046086) (lf 117659824472116) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 7315742795) (lf 1044931880103510030) (lf 7315742795) (lf 7315742795))) (node (node (lf 99516339626131) (lf 89620398538776) (lf 99516339626131) (lf 99516339626131)) (node (lf 1080969475564863632) (lf 8855446045267516456984) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 48933972254741) (lf 738675560569667598) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852679253) (lf 107763145932836) (lf 7852679253) (lf 7852679253))) (node (node (lf 10330428896601853558792) (lf 123156241842216) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135801968418983) (lf 864777994169024542) (lf 135801968418983) (lf 135801968418983)) (node (lf 761883) (lf 1130534359494672422) (lf 761883) (lf 761883)) (node (lf 3195139) (lf 135255768875116) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 90117) (lf 3293443) (lf 17181868148) (lf 90117)) (node (lf 84122774184073) (lf 1597480) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 6641602572536254922782) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810643) (lf 17181925552) (lf 1810643) (lf 1810643))) (node (node (lf 1122313) (lf 3506479) (lf 127555160834128) (lf 1122313)) (node (lf 99517413499013) (lf 14362894422) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058221) (lf 7895990184446622285868) (lf 12685058221) (lf 12685058221)) (node (lf 1990819) (lf 8560117987306438590472) (lf 1990819) (lf 1990819))) (node (node (lf 87420906365063) (lf 3408225) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318390292621) (lf 117657408552976) (lf 97318390292621) (lf 97318390292621)) (node (lf 1892551) (lf 8265006136212335362102) (lf 1892551) (lf 1892551)) (node (lf 1126030764565946538) (lf 6051207677487115059220) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 117108525703317) (lf 864774695634100248) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282405043) (lf 6641539521041959993372) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632852) (lf 698140415546802196) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724904574675183108148) (lf 129753378816036) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1597579) (lf 3244301) (lf 7969822192339821985828) (lf 1597579)) (node (lf 253979) (lf 1008901984982138926) (lf 253979) (lf 253979)) (node (lf 11511056563710483300376) (lf 8855247890182446678046) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 15101305045) (lf 76974940848136) (lf 15101305045) (lf 15101305045))) (node (node (lf 684626317392527492) (lf 3440955) (lf 1153040264211398712) (lf 684626317392527492)) (node (lf 88859811084653856798556166) (lf 7822104113566684741648) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819226783) (lf 7896161321232462676012) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 101164465455116) (lf 16443613413) (lf 16443613413))) (node (node (lf 44531361898509) (lf 3342697) (lf 44531361898509) (lf 44531361898509)) (node (lf 8707709976289488437388) (lf 6715326495137909162008) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638143113) (lf 8265105220901695832128) (lf 15638143113) (lf 15638143113)) (node (lf 13503521126143666995246) (lf 7969732111551181389844) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 30238650343447) (lf 107212853018652) (lf 30238650343447) (lf 30238650343447)) (node (lf 93089501971846011145191444) (lf 6420241642551826022428) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254343) (lf 11006148635) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577781943) (lf 12349472824) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000343173) (lf 3375389) (lf 1153049058962374692) (lf 10000343173)) (node (lf 990895282651873420) (lf 954863187500105782) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516139) (lf 8855401012569777553438) (lf 516139) (lf 516139)) (node (lf 1843297) (lf 6789077433839769534472) (lf 1843297) (lf 1843297))) (node (node (lf 9887580933094851559428) (lf 3293509) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 57727112241161) (lf 8264852992934283558928) (lf 57727112241161) (lf 57727112241161)) (node (lf 9445602264933595545776) (lf 7822284274044454305838) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6912794663) (lf 1153011673955860492) (lf 6912794663) (lf 6912794663))) (node (node (lf 96766755176584) (lf 3309943) (lf 96766755176584) (lf 96766755176584)) (node (lf 131404458762415) (lf 8855211858086892765208) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966907023) (lf 698136016694919176) (lf 14966907023) (lf 14966907023)) (node (lf 1657386792662138960) (lf 91269531746326) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 100615582834823) (lf 1080971123422527516) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702322458773) (lf 7822230220953321111580) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061472918) (lf 14496235547) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443580633) (lf 129754720993336) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 4764852231) (lf 3162407) (lf 8707908129171172032550) (lf 4764852231)) (node (lf 303139) (lf 13087801408) (lf 303139) (lf 303139)) (node (lf 2056363) (lf 1008906378532012072) (lf 2056363) (lf 2056363)) (node (lf 942183) (lf 6789140484234552836104) (lf 942183) (lf 942183))) (node (node (lf 11610988677) (lf 3342673) (lf 11610988677) (lf 11610988677)) (node (lf 15772000427) (lf 7822203192758487072784) (lf 15772000427) (lf 15772000427)) (node (lf 11953940565910645915652) (lf 100067638165556) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621357445551800360) (lf 6789140487533087719438) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 46731190509587) (lf 89619861667856) (lf 46731190509587) (lf 46731190509587)) (node (lf 132504104607919) (lf 7896071238244798824472) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839167571) (lf 698139315498287116) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011597586608) (lf 828759098526203926) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1253401) (lf 10603749406) (lf 1253401) (lf 1253401)) (node (lf 65424633159703) (lf 8265096193911231774748) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384921) (lf 138000521789476) (lf 14564384921) (lf 14564384921)) (node (lf 208914994790460) (lf 16509747280) (lf 208914994790460) (lf 208914994790460))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 7231871364596804927524) (lf 77978150488493595035746308)) (node (lf 119307280507017) (lf 878307491996762156) (lf 119307280507017) (lf 119307280507017)) (node (lf 1515577) (lf 7895981169550786134046) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 140754334187576) (lf 2056415) (lf 2056415))) (node (node (lf 9739988966106397196292) (lf 3391797) (lf 1044953872617767000) (lf 9739988966106397196292)) (node (lf 1026919682631049378) (lf 15033720928) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1564735) (lf 7822230229749414133804) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 8707836055084459556872) (lf 7047258181) (lf 7047258181))) (node (node (lf 10671497359) (lf 3514795) (lf 10671497359) (lf 10671497359)) (node (lf 97318390243469) (lf 5829873772398985314328) (lf 97318390243469) (lf 97318390243469)) (node (lf 15503909063) (lf 8265096208204882935862) (lf 15503909063) (lf 15503909063)) (node (lf 7584194605) (lf 91269397528596) (lf 7584194605) (lf 7584194605))) (node (node (lf 99516339626117) (lf 963853888912646168) (lf 99516339626117) (lf 99516339626117)) (node (lf 16308953267) (lf 7895918118056491204636) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771141) (lf 1044920335634071572) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443547861) (lf 17181212708) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1089541) (lf 3408145) (lf 7969876235535350530084) (lf 1089541)) (node (lf 1269907) (lf 819754099167117364) (lf 1269907) (lf 1269907)) (node (lf 106115288719513) (lf 8855256897381701435422) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832803997) (lf 792711608869699592) (lf 14832803997) (lf 14832803997))) (node (node (lf 5033287691) (lf 3350935) (lf 1153055657374416952) (lf 5033287691)) (node (lf 127005875364007) (lf 5829873768000938803216) (lf 127005875364007) (lf 127005875364007)) (node (lf 1441187619047702584) (lf 8265105209906579554348) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547813) (lf 118756651761676) (lf 16443547813) (lf 16443547813))) (node (node (lf 1225023080250851340) (lf 3260781) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 61026049777679) (lf 8264852997332330070040) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044953874094915720) (lf 131954281152576) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 132507192058031) (lf 7969741118750436147220) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 30238650327059) (lf 878297595318222876) (lf 30238650327059) (lf 30238650327059)) (node (lf 93091568025198314593222676) (lf 7895981168451274506268) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103366625961301253300994070) (lf 16845684774) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17249001717) (lf 14496956504) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 11074117765) (lf 3490077) (lf 972874287676063782) (lf 11074117765)) (node (lf 10551816850382935736334) (lf 1008906383028650038) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548467) (lf 131951999451166) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348696) (lf 91268592222216) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9731940491) (lf 3227975) (lf 9731940491) (lf 9731940491)) (node (lf 57728185999369) (lf 819734300642836496) (lf 57728185999369) (lf 57728185999369)) (node (lf 1153027620096901296) (lf 105564793733166) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15638257831) (lf 8559964868217642598414) (lf 15638257831) (lf 15638257831))) (node (node (lf 3422740499) (lf 3219847) (lf 3422740499) (lf 3422740499)) (node (lf 105015105872015) (lf 8264925054926368129048) (lf 105015105872015) (lf 105015105872015)) (node (lf 14899789966) (lf 16845438984) (lf 14899789966) (lf 14899789966)) (node (lf 132507192107185) (lf 118757322850326) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 118208171532435) (lf 89620801191966) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002839869819446395028) (lf 98966515908636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106603545) (lf 16846225512) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248886969) (lf 17181376568) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 79187223900077411688054791) (lf 3309863) (lf 972878686393663544) (lf 79187223900077411688054791)) (node (lf 1351843) (lf 1008922875703066708) (lf 1351843) (lf 1351843)) (node (lf 4362575917) (lf 1008922871206674472) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 792724803009429512) (lf 1925349) (lf 1925349))) (node (node (lf 17043571204107) (lf 3359063) (lf 17043571204107) (lf 17043571204107)) (node (lf 1417261) (lf 8264952072126085890064) (lf 1417261) (lf 1417261)) (node (lf 14295801989) (lf 8855301945472603127860) (lf 14295801989) (lf 14295801989)) (node (lf 1908967) (lf 8560027918612425900046) (lf 1908967) (lf 1908967))) (node (node (lf 29139004465157) (lf 1008913528579162128) (lf 29139004465157) (lf 29139004465157)) (node (lf 132503030833297) (lf 7896161310237346398232) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 972862741059141644) (lf 14295916691) (lf 14295916691)) (node (lf 16577896691) (lf 1107982275423682582) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759301641) (lf 98966985670696) (lf 31337759301641) (lf 31337759301641)) (node (lf 93696104730988573316399126) (lf 8855401011470265925660) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777877) (lf 1130533259848810532) (lf 1777877) (lf 1777877)) (node (lf 17248952545) (lf 130856380121176) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1335429) (lf 3522823) (lf 828759099465728036) (lf 1335429)) (node (lf 828746454143238280) (lf 1008900885470511148) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953558569) (lf 7822203200455068467230) (lf 35737953558569) (lf 35737953558569)) (node (lf 1126021967398977690) (lf 1044943975603830854) (lf 1126021967398977690) (lf 1126021967398977690))) (node (node (lf 9740061028098951421956) (lf 3408183) (lf 1062977067220303976) (lf 9740061028098951421956)) (node (lf 1368103) (lf 16107724912) (lf 1368103) (lf 1368103)) (node (lf 4228309039) (lf 7084369473998944649260) (lf 4228309039) (lf 4228309039)) (node (lf 7315693605) (lf 6051171644292049518604) (lf 7315693605) (lf 7315693605))) (node (node (lf 11745222795) (lf 3228003) (lf 11745222795) (lf 11745222795)) (node (lf 130304007577741) (lf 6715317487938654404632) (lf 130304007577741) (lf 130304007577741)) (node (lf 15637995717) (lf 8855401025763917086774) (lf 15637995717) (lf 15637995717)) (node (lf 132507057873069) (lf 118757188632596) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 6641530511650192507012) (lf 1080953530968047640) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64325255864371) (lf 774704900767809564) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834406084) (lf 16845553686) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1103514964915290292) (lf 108862791794726) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 4630585349) (lf 3178773) (lf 9002893903664964468772) (lf 4630585349)) (node (lf 10478164980977407000588) (lf 963877534721294388) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953526453) (lf 8265006123018195828766) (lf 12953526453) (lf 12953526453)) (node (lf 6510338079) (lf 5534689829625983565832) (lf 6510338079) (lf 6510338079))) (node (node (lf 765696608578928779) (lf 3473729) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 1035923583015338118) (lf 7084252365015470014480) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 175926223011896) (lf 123156845821996) (lf 175926223011896) (lf 175926223011896)) (node (lf 7986815079) (lf 17181016076) (lf 7986815079) (lf 7986815079))) (node (node (lf 97316511015053) (lf 3457393) (lf 97316511015053) (lf 97316511015053)) (node (lf 11142328850567594852366) (lf 963853888912687128) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15906611397) (lf 8855446078252865290324) (lf 15906611397) (lf 15906611397)) (node (lf 1080995317913796782) (lf 1044931880506163220) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 47832446984199) (lf 878301993364799516) (lf 47832446984199) (lf 47832446984199)) (node (lf 134702322573477) (lf 6641611578635998052380) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164807) (lf 12349300792) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249001689) (lf 16376004724) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 13221798021) (lf 3440927) (lf 1107982276497424422) (lf 13221798021)) (node (lf 86441664369572064459407374) (lf 13087719478) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564851) (lf 819750793317302312) (lf 1564851) (lf 1564851)) (node (lf 1153045214564942040) (lf 118756383326216) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 86321394720901) (lf 3162443) (lf 86321394720901) (lf 86321394720901)) (node (lf 1400875) (lf 1008885487810969616) (lf 1400875) (lf 1400875)) (node (lf 680003) (lf 116559910174766) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 101164599672846) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161191059) (lf 3441021) (lf 14161191059) (lf 14161191059)) (node (lf 8781442908838841073806) (lf 8855247886883911794712) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192721) (lf 828747552714588168) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419347177) (lf 6125057705276382412822) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118209782210711) (lf 954852741804097566) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772796967) (lf 8264961085922410414108) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549287205854937112) (lf 16846274670) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 1153056760913526968) (lf 17181474884) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 13355786375) (lf 3309867) (lf 1107986675215024184) (lf 13355786375)) (node (lf 1351717) (lf 14228414548) (lf 1351717) (lf 1351717)) (node (lf 4094074909) (lf 1080981565829988392) (lf 4094074909) (lf 4094074909)) (node (lf 1925351) (lf 8560036922513145774088) (lf 1925351) (lf 1925351))) (node (node (lf 25840603750411) (lf 3293529) (lf 25840603750411) (lf 25840603750411)) (node (lf 59927477723173) (lf 8855256889685120040976) (lf 59927477723173) (lf 59927477723173)) (node (lf 1630279) (lf 116560312827956) (lf 1630279) (lf 1630279)) (node (lf 1974505) (lf 1153012773601722382) (lf 1974505) (lf 1974505))) (node (node (lf 86321931657363) (lf 734172511369134104) (lf 86321931657363) (lf 86321931657363)) (node (lf 1080961229026328720) (lf 8265105198911463276568) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8929188018558074372242) (lf 698139315632504846) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 91270471270436) (lf 16309182643) (lf 16309182643))) (node (node (lf 48929945329673) (lf 116561319460904) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802102669479) (lf 131951865233436) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272217) (lf 828753601303609382) (lf 15101272217) (lf 15101272217)) (node (lf 141303352131776) (lf 129757942218856) (lf 141303352131776) (lf 141303352131776))))) (node (node (node (node (lf 1335431) (lf 3293449) (lf 1062946280089419812) (lf 1335431)) (node (lf 972878684850667656) (lf 13087637548) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35737953542169) (lf 7084360459103108497438) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321693) (lf 1098997066737025112) (lf 6510321693) (lf 6510321693))) (node (node (lf 84122371432581) (lf 3277113) (lf 1071986465498316908) (lf 84122371432581)) (node (lf 56628540153895) (lf 6420151563962208682000) (lf 56628540153895) (lf 56628540153895)) (node (lf 12953575599) (lf 7822284272944942678060) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 6051207673089068548108) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745353871) (lf 3211625) (lf 11745353871) (lf 11745353871)) (node (lf 8707709976289488486564) (lf 8264843990133075312664) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15637995657) (lf 7896161332227578953792) (lf 15637995657) (lf 15637995657)) (node (lf 16175177901) (lf 17181081620) (lf 16175177901) (lf 16175177901))) (node (node (lf 7822230220957683957892) (lf 13087473688) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339638464533) (lf 963856087935942684) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834291348) (lf 1044920335768289302) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13798700558169410289718) (lf 129753513033766) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 2483200005) (lf 3277079) (lf 1153030367264423972) (lf 2483200005)) (node (lf 103914386137229) (lf 12080930868) (lf 103914386137229) (lf 103914386137229)) (node (lf 516157) (lf 8265096195010743402526) (lf 516157) (lf 516157)) (node (lf 15101321375) (lf 7969660047360073564168) (lf 15101321375) (lf 15101321375))) (node (node (lf 15944059559941) (lf 3178821) (lf 15944059559941) (lf 15944059559941)) (node (lf 22542605918217) (lf 85771570872336) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197728441) (lf 7084369475098456277038) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449927751) (lf 7305649320498383061004) (lf 7449927751) (lf 7449927751))) (node (node (lf 79724123619464) (lf 3277173) (lf 79724123619464) (lf 79724123619464)) (node (lf 105015240155303) (lf 7084324427007554584600) (lf 105015240155303) (lf 105015240155303)) (node (lf 14765555852) (lf 123159664394326) (lf 14765555852) (lf 14765555852)) (node (lf 62129856913489) (lf 9003056024455457079316) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118207768879251) (lf 963856087935901724) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702591025317) (lf 8264925057125391384604) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571270) (lf 13288128539) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577667257) (lf 108863999754296) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 2617319431) (lf 3178789) (lf 8707691956389057855526) (lf 2617319431)) (node (lf 999903581552459926) (lf 1008913531800387648) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1466539) (lf 963869282075574312) (lf 1466539) (lf 1466539)) (node (lf 140752589652184) (lf 135249057988616) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 10537279629) (lf 3178833) (lf 10537279629) (lf 10537279629)) (node (lf 7181033515) (lf 8264916043329066860560) (lf 7181033515) (lf 7181033515)) (node (lf 1613893) (lf 8855446057362144362542) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 127552879132686) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 7896026202248525037592) (lf 106114751783085) (lf 106114751783085)) (node (lf 1513271053890756624) (lf 1098963530357309448) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1153054011731837160) (lf 8560027923010472411158) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7896026205551489900690) (lf 1008895937332641822) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 65424767508519) (lf 8265006121918684200988) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564384981) (lf 2097179) (lf 14564384981) (lf 14564384981)) (node (lf 1153055660596461752) (lf 14496235600) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 11208417415) (lf 3457325) (lf 1044943977013116998) (lf 11208417415)) (node (lf 88255274414894044227608610) (lf 1080981571400237142) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 499741) (lf 16107044904) (lf 499741) (lf 499741)) (node (lf 1990891) (lf 972874285662797832) (lf 1990891) (lf 1990891))) (node (node (lf 9961448981879765196806) (lf 3490139) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11068532857727317475340) (lf 105562780467216) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1468229558381068294) (lf 8855446060660679245876) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 7315742763) (lf 8560117990604973473806) (lf 7315742763) (lf 7315742763))) (node (node (lf 117108525670547) (lf 83567380332568) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 123155503644696) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 882790748645785614) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679221) (lf 108862657576996) (lf 7852679221) (lf 7852679221))) (node (node (lf 10330573011789929414664) (lf 123158389325864) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015642742935) (lf 963857187447570462) (lf 105015642742935) (lf 105015642742935)) (node (lf 778323) (lf 140754334040102) (lf 778323) (lf 778323)) (node (lf 3219847) (lf 17181802604) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 17181884534) (lf 155653)) (node (lf 101715094462613) (lf 783720904101576748) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076626847213796245654) (lf 6715389548831227346974) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 1044936279022436408) (lf 2056413) (lf 2056413))) (node (node (lf 13745036271623) (lf 3162419) (lf 129754184122448) (lf 13745036271623)) (node (lf 125906229502117) (lf 1080987066810892384) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058205) (lf 8264925065921484406828) (lf 12685058205) (lf 12685058205)) (node (lf 8929278100447367282850) (lf 8707691939896383438856) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96216999387271) (lf 3440993) (lf 96216999387271) (lf 96216999387271)) (node (lf 130304007577771) (lf 8855446040869469945872) (lf 130304007577771) (lf 130304007577771)) (node (lf 1630343) (lf 8855301946572114755638) (lf 1630343) (lf 1630343)) (node (lf 1941613) (lf 6789077440436839301140) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190661) (lf 864780748853870616) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170899) (lf 6715326497336932417564) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726246480931749908) (lf 10403086356) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662549) (lf 130852890460196) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1335443) (lf 3162383) (lf 8560118002699601379364) (lf 1335443)) (node (lf 221203) (lf 11678277678) (lf 221203) (lf 221203)) (node (lf 106115288719541) (lf 98966650126366) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843421) (lf 5534662808028219293704) (lf 1843421) (lf 1843421))) (node (node (lf 1138699) (lf 3473723) (lf 8707908139066776682552) (lf 1138699)) (node (lf 88859811120682653817520134) (lf 7895891089861657165840) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 864796144030826654) (lf 8265096202707324796972) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15906676933) (lf 107761535320076) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361898505) (lf 3178861) (lf 44531361898505) (lf 44531361898505)) (node (lf 1433647) (lf 7084261376612771282968) (lf 1433647) (lf 1433647)) (node (lf 127557845958852) (lf 8855401031261475225664) (lf 127557845958852) (lf 127557845958852)) (node (lf 16175194347) (lf 8560027921910960783380) (lf 16175194347) (lf 16175194347))) (node (node (lf 47830836387863) (lf 774708756574732316) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568025198314593337380) (lf 6641602571436743295004) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 11007123492) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 13154779204) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11074084997) (lf 3391773) (lf 828759099599945766) (lf 11074084997)) (node (lf 8117414155484147122316) (lf 954870335600754742) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 417835) (lf 117658348077086) (lf 417835) (lf 417835)) (node (lf 53332690018385) (lf 7305586267904576503816) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9887652990688889487364) (lf 3342661) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 31338833158153) (lf 8855148803294062952464) (lf 31338833158153) (lf 31338833158153)) (node (lf 1153027620231151800) (lf 7896071250339426730030) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040927463) (lf 82472901722126) (lf 16040927463) (lf 16040927463))) (node (node (lf 1204243) (lf 3342711) (lf 1204243) (lf 1204243)) (node (lf 131403519221903) (lf 94568200896536) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040648847) (lf 698139315229851656) (lf 16040648847) (lf 16040648847)) (node (lf 1657386792527921232) (lf 11812388886) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 118207768879239) (lf 10940022812) (lf 118207768879239) (lf 118207768879239)) (node (lf 6936804533563976614036) (lf 7896017197248293535772) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798001593970114710) (lf 14496784472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443580601) (lf 130854232637496) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 2617434119) (lf 3211559) (lf 1153049059096592422) (lf 2617434119)) (node (lf 319523) (lf 963886874261880867) (lf 319523) (lf 319523)) (node (lf 9224227824150015983770) (lf 1008911876090232872) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942187) (lf 7969732104954111623176) (lf 942187) (lf 942187))) (node (node (lf 11611119757) (lf 3391829) (lf 11611119757) (lf 11611119757)) (node (lf 11745452171) (lf 8264925050528321617936) (lf 11745452171) (lf 11745452171)) (node (lf 1745093) (lf 7822284277342989189172) (lf 1745093) (lf 1745093)) (node (lf 1621357445551783976) (lf 7231862345302922264590) (lf 1621357445551783976) (lf 1621357445551783976))) (node (node (lf 29139004497941) (lf 954852740864573456) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030849681) (lf 8265006119719660945432) (lf 132503030849681) (lf 132503030849681)) (node (lf 5839151123) (lf 10403020812) (lf 5839151123) (lf 5839151123)) (node (lf 7986913395) (lf 891809493309505558) (lf 7986913395) (lf 7986913395))) (node (node (lf 13745439023113) (lf 13087522846) (lf 13745439023113) (lf 13745439023113)) (node (lf 93694038668630720082395158) (lf 8855392004271011168284) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564384921) (lf 828752501791981604) (lf 14564384921) (lf 14564384921)) (node (lf 208914994659388) (lf 2097232) (lf 208914994659388) (lf 208914994659388))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 7969741127546529169444) (lf 1106053)) (node (lf 101715094446217) (lf 954857689941966892) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558581) (lf 8264916051025648255006) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 972885282054144068) (lf 1826971) (lf 1826971))) (node (node (lf 9740061023700435124228) (lf 3424565) (lf 1062968271127281752) (lf 9740061023700435124228)) (node (lf 1026915284114751620) (lf 15033172035) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362592311) (lf 7896017206044386557996) (lf 4362592311) (lf 4362592311)) (node (lf 7047258149) (lf 8707908112678497615880) (lf 7047258149) (lf 7047258149))) (node (node (lf 11745239183) (lf 3539297) (lf 11745239183) (lf 11745239183)) (node (lf 130304007577765) (lf 702645107438092312) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430036103) (lf 8855392018564662329398) (lf 14430036103) (lf 14430036103)) (node (lf 7315693613) (lf 11812372500) (lf 7315693613) (lf 7315693613))) (node (node (lf 117108525670533) (lf 963877532842246168) (lf 117108525670533) (lf 117108525670533)) (node (lf 8929043885775664726162) (lf 8264852999531353325596) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307415701) (lf 1098963531162615828) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443547829) (lf 11812519974) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 872488965) (lf 3457297) (lf 8560172045895129923620) (lf 872488965)) (node (lf 1269899) (lf 864790095440904244) (lf 1269899) (lf 1269899)) (node (lf 12953526455) (lf 100066161770526) (lf 12953526455) (lf 12953526455)) (node (lf 1810589) (lf 6789041405042750504968) (lf 1810589) (lf 1810589))) (node (node (lf 9597722763) (lf 3375425) (lf 1153049062452035672) (lf 9597722763)) (node (lf 127005338427527) (lf 702640709391581200) (lf 127005338427527) (lf 127005338427527)) (node (lf 1441187619047702584) (lf 8855401020266358947884) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15369543845) (lf 127552744914956) (lf 15369543845) (lf 15369543845))) (node (node (lf 1225023080250851336) (lf 3162479) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 11142112669538808283150) (lf 8855148807692109463576) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 127557845958792) (lf 8265105231896812109908) (lf 127557845958792) (lf 127557845958792)) (node (lf 16175194287) (lf 9002758786880050085908) (lf 16175194287) (lf 16175194287))) (node (node (lf 47830836371475) (lf 810737553593761820) (lf 47830836371475) (lf 47830836371475)) (node (lf 101716973740197) (lf 8264916049926136627228) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151126) (lf 1441819) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896681) (lf 15570698344) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 13221601413) (lf 3522845) (lf 1044931881714122790) (lf 13221601413)) (node (lf 10551960965571011592206) (lf 1008913531129298998) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548459) (lf 963864884028997672) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348688) (lf 11812274184) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 95118293049483) (lf 3260743) (lf 95118293049483) (lf 95118293049483)) (node (lf 10920724715757726105608) (lf 864770297587630096) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 565315) (lf 7896161322331974303790) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 90169483231246) (lf 16577847527) (lf 16577847527))) (node (node (lf 82814444134824463330082835) (lf 3375485) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131403384938639) (lf 95667712540696) (lf 131403384938639) (lf 131403384938639)) (node (lf 15973531790) (lf 738675560167014408) (lf 15973531790) (lf 15973531790)) (node (lf 141303419363561) (lf 127553416003606) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118209782145171) (lf 774708756708950046) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857884217955877012) (lf 7084369465202851627036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348761) (lf 15838961772) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248755897) (lf 13153992772) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 9597689991) (lf 3326247) (lf 1044936280431722552) (lf 9597689991)) (node (lf 1368227) (lf 1008922877850550356) (lf 1368227) (lf 1368227)) (node (lf 4362575901) (lf 1080980466318344232) (lf 4362575901) (lf 4362575901)) (node (lf 1990885) (lf 6789149491433807593480) (lf 1990885) (lf 1990885))) (node (node (lf 17043571204103) (lf 3178841) (lf 17043571204103) (lf 17043571204103)) (node (lf 24741897609229) (lf 98965710602256) (lf 24741897609229) (lf 24741897609229)) (node (lf 15369543813) (lf 105565196386356) (lf 15369543813) (lf 15369543813)) (node (lf 16175145189) (lf 8707601871202370748430) (lf 16175145189) (lf 16175145189))) (node (node (lf 46732801187861) (lf 9663963152) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607889) (lf 8265096191712208519192) (lf 132504104607889) (lf 132504104607889)) (node (lf 16309215443) (lf 1044920335097200652) (lf 16309215443) (lf 16309215443)) (node (lf 16443662547) (lf 140749300744214) (lf 16443662547) (lf 16443662547))) (node (node (lf 48929945346057) (lf 100066497314856) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107957927) (lf 117658213859356) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368537) (lf 1130534359360454692) (lf 14564368537) (lf 14564368537)) (node (lf 17248952513) (lf 134154915053656) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 891809494249029668) (lf 1597573)) (node (lf 972861642219094152) (lf 1008913530458210348) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953558553) (lf 7895990176750040891422) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 127553751547984) (lf 1810525) (lf 1810525))) (node (node (lf 84122371432583) (lf 3424567) (lf 1071984266475061352) (lf 84122371432583)) (node (lf 30239724216359) (lf 5756068777307456864272) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228309023) (lf 7896026213243641315372) (lf 4228309023) (lf 4228309023)) (node (lf 7852564549) (lf 6051198665889813790732) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911367) (lf 3309923) (lf 96217938911367) (lf 96217938911367)) (node (lf 130304812884133) (lf 7084252369413516525592) (lf 130304812884133) (lf 130304812884133)) (node (lf 13356277897) (lf 117659958689846) (lf 13356277897) (lf 13356277897)) (node (lf 15906726061) (lf 127553281785876) (lf 15906726061) (lf 15906726061))) (node (node (lf 7822122132367603810436) (lf 10200834072) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 29140480991253) (lf 783712100156768284) (lf 29140480991253) (lf 29140480991253)) (node (lf 8117540287063797563540) (lf 738675561106538518) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 11140726822) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409392645) (lf 3195157) (lf 9076680879959936892964) (lf 1409392645)) (node (lf 10478164998020038606868) (lf 1008905283517022260) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12416622745) (lf 8855301933377975222302) (lf 12416622745) (lf 12416622745)) (node (lf 6376054815) (lf 81372987424776) (lf 6376054815) (lf 6376054815))) (node (node (lf 1155085) (lf 3506497) (lf 1155085) (lf 1155085)) (node (lf 1035927981061849222) (lf 7822122127965194256400) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691389105) (lf 131952938975276) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047274567) (lf 6125057699778824273932) (lf 7047274567) (lf 7047274567))) (node (node (lf 97316511015049) (lf 3482023) (lf 97316511015049) (lf 97316511015049)) (node (lf 11142328850567594819598) (lf 1008889885857480728) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832672909) (lf 123159530176596) (lf 14832672909) (lf 14832672909)) (node (lf 1974385) (lf 7969822183543728963604) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546404981246148614) (lf 878307490923020316) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447589) (lf 7084333436405832597532) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116164759) (lf 16845832248) (lf 135804116164759) (lf 135804116164759)) (node (lf 17249001657) (lf 16510222454) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1105927) (lf 3473695) (lf 140749300875302) (lf 1105927)) (node (lf 105014031999119) (lf 954868679756480547) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564843) (lf 864786790262095912) (lf 1564843) (lf 1564843)) (node (lf 123709958095064) (lf 127552476479496) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 95117487743109) (lf 3244363) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154485291) (lf 9664004112) (lf 3154485291) (lf 3154485291)) (node (lf 1614019) (lf 8265105211006091182126) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 108861181181966) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 3473789) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651726) (lf 98966247473176) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 184725470445649) (lf 882790748243132424) (lf 184725470445649) (lf 184725470445649)) (node (lf 132507057856689) (lf 6789140491931134230550) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118209782145159) (lf 963857187447529502) (lf 118209782145159) (lf 118209782145159)) (node (lf 65424767508531) (lf 100066027552796) (lf 65424767508531) (lf 65424767508531)) (node (lf 1549291054346977304) (lf 16509747227) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 1153056760913395896) (lf 13288210502) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 10134610055) (lf 3375405) (lf 140749837828152) (lf 10134610055)) (node (lf 29140078370853) (lf 14227767363) (lf 29140078370853) (lf 29140078370853)) (node (lf 499765) (lf 14362001448) (lf 499765) (lf 499765)) (node (lf 1990887) (lf 8707610875103090622472) (lf 1990887) (lf 1990887))) (node (node (lf 25840603750407) (lf 3342681) (lf 25840603750407) (lf 25840603750407)) (node (lf 59926403915789) (lf 100065222246416) (lf 59926403915789) (lf 59926403915789)) (node (lf 56630687883271) (lf 8265105214304626065460) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925227) (lf 828759097989333006) (lf 1925227) (lf 1925227))) (node (node (lf 99516071190675) (lf 878287699444989976) (lf 99516071190675) (lf 99516071190675)) (node (lf 8855301943827497320592) (lf 8855401009271242670104) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1744981) (lf 10403037198) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 11812503588) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 48932092846101) (lf 117658683621416) (lf 48932092846101) (lf 48932092846101)) (node (lf 135802102669463) (lf 774706000279437342) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777817) (lf 1044926383417786406) (lf 1777817) (lf 1777817)) (node (lf 3162371) (lf 135255500439656) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597575) (lf 3326217) (lf 1107982276363206692) (lf 1597575)) (node (lf 972878684850651272) (lf 810743601377476654) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 31339638497305) (lf 7822230222052832739358) (lf 31339638497305) (lf 31339638497305)) (node (lf 761941) (lf 1108013062084804712) (lf 761941) (lf 761941))) (node (node (lf 9731907717) (lf 3309881) (lf 140753327489132) (lf 9731907717)) (node (lf 30239724199943) (lf 6641512492847125954576) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575583) (lf 7896071249239915102252) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 90169349013516) (lf 16443580645) (lf 16443580645))) (node (node (lf 6420178585566483398790) (lf 3228009) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707655931444491223180) (lf 8855139800492854706200) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15638143173) (lf 8265096213702441074752) (lf 15638143173) (lf 15638143173)) (node (lf 15906676909) (lf 6125057704176870785044) (lf 15906676909) (lf 15906676909))) (node (node (lf 7822230220957885309060) (lf 734173611149213724) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 64325255864357) (lf 1008892084880736284) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 1098963531296833558) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 134151559610406) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4630683653) (lf 3326231) (lf 8560262117887677497380) (lf 4630683653)) (node (lf 846763051944411276) (lf 12080144436) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499763) (lf 8855392005370522796062) (lf 499763) (lf 499763)) (node (lf 1827031) (lf 9002677715489687502856) (lf 1827031) (lf 1827031))) (node (node (lf 24740152582149) (lf 3195205) (lf 24740152582149) (lf 24740152582149)) (node (lf 57727112241189) (lf 711647908646338576) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197728433) (lf 7896026214343152943150) (lf 141300197728433) (lf 141300197728433)) (node (lf 7449927719) (lf 7969732107153134878732) (lf 7449927719) (lf 7449927719))) (node (node (lf 792713258540826760) (lf 3309941) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97318524477583) (lf 7822194189957278826520) (lf 97318524477583) (lf 97318524477583)) (node (lf 15839297676) (lf 131955757547606) (lf 15839297676) (lf 15839297676)) (node (lf 62129722695761) (lf 1153051256911921172) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 87421443301511) (lf 963877533110681628) (lf 87421443301511) (lf 87421443301511)) (node (lf 134702591025301) (lf 8855220867485170778140) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191327264458147414166) (lf 13288824902) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248985321) (lf 12348686392) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 4764803079) (lf 3195173) (lf 1153022670817132582) (lf 4764803079)) (node (lf 999903581552459918) (lf 12885426211) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1466523) (lf 1008905279020367912) (lf 1466523) (lf 1466523)) (node (lf 843877) (lf 17180983304) (lf 843877) (lf 843877))) (node (node (lf 11611021453) (lf 3211601) (lf 11611021453) (lf 11611021453)) (node (lf 90068884478223274941366282) (lf 94567664025616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1459221260487139394) (lf 123156980039726) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1621357445551800420) (lf 135249460641806) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1220629) (lf 116559171977283) (lf 1220629) (lf 1220629)) (node (lf 97318524526737) (lf 8264961083723387158552) (lf 97318524526737) (lf 97318524526737)) (node (lf 1513271053890756624) (lf 1107970729612066824) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1085498367919587504) (lf 9076536757075279380502) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7896026202252887867526) (lf 1008913529518686238) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65424767508503) (lf 8855301932278463594524) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441764505) (lf 2097307) (lf 119311441764505) (lf 119311441764505)) (node (lf 2056435) (lf 15570108496) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355901063) (lf 3506477) (lf 1107994371796418630) (lf 13355901063)) (node (lf 88255274378863047984037892) (lf 14362001443) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559221) (lf 6641611587432091074604) (lf 12953559221) (lf 12953559221)) (node (lf 1925315) (lf 1044931879700856840) (lf 1925315) (lf 1925315))) (node (node (lf 87420906365067) (lf 3539291) (lf 87420906365067) (lf 87420906365067)) (node (lf 11068532865973856059404) (lf 8265096187314162008080) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12027736550504384708614) (lf 123157382692916) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960235) (lf 1153022669206519822) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136283283) (lf 774708756306296856) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421747) (lf 131951596797976) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 972862741193359374) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852564565) (lf 11006509092) (lf 7852564565) (lf 7852564565))) (node (node (lf 10330573028832560988180) (lf 131952334995496) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 135801968320663) (lf 1008893184392364062) (lf 135801968320663) (lf 135801968320663)) (node (lf 778267) (lf 101166882185272) (lf 778267) (lf 778267)) (node (lf 3227907) (lf 135255903092846) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 155655) (lf 3326211) (lf 792724804888477732) (lf 155655)) (node (lf 119307280507029) (lf 810742501865848876) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653869361651826838) (lf 7084324430306089467934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 1130533261190987832) (lf 1810587) (lf 1810587))) (node (node (lf 22541129293831) (lf 3277107) (lf 130853695766608) (lf 22541129293831)) (node (lf 125906229436549) (lf 1080987068958376032) (lf 125906229436549) (lf 125906229436549)) (node (lf 12684992669) (lf 95669054717996) (lf 12684992669) (lf 12684992669)) (node (lf 7315726437) (lf 1153022668803866632) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731956871) (lf 3473761) (lf 9731956871) (lf 9731956871)) (node (lf 130303739125925) (lf 123154966773776) (lf 130303739125925) (lf 130303739125925)) (node (lf 15503909063) (lf 105565330604086) (lf 15503909063) (lf 15503909063)) (node (lf 7584194667) (lf 7969669061156398088212) (lf 7584194667) (lf 7584194667))) (node (node (lf 117108257235077) (lf 954852741401444376) (lf 117108257235077) (lf 117108257235077)) (node (lf 16308936883) (lf 7084261378811794538524) (lf 16308936883) (lf 16308936883)) (node (lf 119311307530437) (lf 882790749048438804) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662517) (lf 134151425392676) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1597587) (lf 3211535) (lf 9076626836764408348708) (lf 1597587)) (node (lf 1286299) (lf 11677491246) (lf 1286299) (lf 1286299)) (node (lf 101717107974297) (lf 7896026205547059920926) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101304989) (lf 78074452492296) (lf 15101304989) (lf 15101304989))) (node (node (lf 1006739467) (lf 3506491) (lf 1153049060304551992) (lf 1006739467)) (node (lf 88859811120685952352403462) (lf 8264825971336519286800) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581121) (lf 8855392013067104190508) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 108861046964236) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361882121) (lf 3195245) (lf 44531361882121) (lf 44531361882121)) (node (lf 25841409253391) (lf 7822131139562495524888) (lf 25841409253391) (lf 25841409253391)) (node (lf 118760544960648) (lf 117660629778496) (lf 118760544960648) (lf 118760544960648)) (node (lf 132507192090799) (lf 9002749779680795328532) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 30238247673863) (lf 878296495806578716) (lf 30238247673863) (lf 30238247673863)) (node (lf 93091568025198314593337364) (lf 7084324429206577840156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254295) (lf 16845668388) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805995245751) (lf 13288996934) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 13221568645) (lf 3440925) (lf 882802295128490022) (lf 13221568645)) (node (lf 1302559) (lf 963870386754863158) (lf 1302559) (lf 1302559)) (node (lf 11584834534455200006170) (lf 8855446048566051340318) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 12986944728738600517712) (lf 7969669054559328321544) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 86321394720907) (lf 3162439) (lf 86321394720907) (lf 86321394720907)) (node (lf 57728185999397) (lf 86871082516496) (lf 57728185999397) (lf 57728185999397)) (node (lf 1153027620231151792) (lf 8265006131814288850990) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16577798375) (lf 6051207674188580175886) (lf 16577798375) (lf 16577798375))) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (node (lf 96218744414351) (lf 7822203197156533583896) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040845455) (lf 698140414741495816) (lf 16040845455) (lf 16040845455)) (node (lf 132507192107241) (lf 101165136543766) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118209782161559) (lf 10469531676) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424759972) (lf 8264952078723155656732) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 16846094424) (lf 1777753) (lf 1777753)) (node (lf 16443449529) (lf 134152767569976) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 4764917767) (lf 3227943) (lf 891813893100847160) (lf 4764917767)) (node (lf 352291) (lf 963886879429279828) (lf 352291) (lf 352291)) (node (lf 1548349) (lf 12885426216) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 8560027915313891016712) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 6346382602072256233604) (lf 3424597) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15772016811) (lf 95667175669776) (lf 15772016811) (lf 15772016811)) (node (lf 1876165) (lf 7896071253637961613364) (lf 1876165) (lf 1876165)) (node (lf 16175145191) (lf 7305649321597894688782) (lf 16175145191) (lf 16175145191))) (node (node (lf 46731190542357) (lf 954870333050617872) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751766673) (lf 8855301930079440338968) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150867) (lf 16845471756) (lf 14430150867) (lf 14430150867)) (node (lf 7852679219) (lf 972874286602321942) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759301653) (lf 94568939094056) (lf 31337759301653) (lf 31337759301653)) (node (lf 93696104730989123407855654) (lf 116558702215196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272277) (lf 882795697320525860) (lf 15101272277) (lf 15101272277)) (node (lf 208914457788476) (lf 127557845188696) (lf 208914457788476) (lf 208914457788476))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 8560036937906308562980) (lf 1138821)) (node (lf 119307280490633) (lf 963864884028997667) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772813353) (lf 8855211861385427648542) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056403) (lf 1098986071620747332) (lf 2056403) (lf 2056403))) (node (node (lf 9740061028098481635332) (lf 3473717) (lf 1108004267401068632) (lf 9740061028098481635332)) (node (lf 1026919682161262724) (lf 15033983072) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362592303) (lf 8264952087519248678956) (lf 4362592303) (lf 4362592303)) (node (lf 7852630117) (lf 1153049057083326472) (lf 7852630117) (lf 7852630117))) (node (node (lf 96217938911371) (lf 3162467) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915728511117) (lf 6346382606463792283672) (lf 103915728511117) (lf 103915728511117)) (node (lf 15503777927) (lf 116560447045686) (lf 15503777927) (lf 15503777927)) (node (lf 13429734148749317144620) (lf 101165002326036) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 117110136348821) (lf 1008913529116033048) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 8855148809891132719132) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 1107970730417373204) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443416757) (lf 101166210285606) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1409359877) (lf 3522833) (lf 8707745998485074772004) (lf 1409359877)) (node (lf 1286173) (lf 878307492533633076) (lf 1286173) (lf 1286173)) (node (lf 12416639129) (lf 7822284265248361283614) (lf 12416639129) (lf 12416639129)) (node (lf 1826911) (lf 8559928836122088685576) (lf 1826911) (lf 1826911))) (node (node (lf 11476770955) (lf 3408193) (lf 1153055660864077932) (lf 11476770955)) (node (lf 819750800901554310) (lf 6346382602065745772560) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 175926223028284) (lf 117659287601196) (lf 175926223028284) (lf 175926223028284)) (node (lf 9003074085041038983332) (lf 129751768203276) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1225023080250834952) (lf 3285391) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 11142328850567594852390) (lf 86871619387416) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 127557845942408) (lf 8855401042256591503444) (lf 127557845942408) (lf 127557845942408)) (node (lf 16040943791) (lf 828759098391986196) (lf 16040943791) (lf 16040943791))) (node (node (lf 47830836371463) (lf 878300893853155356) (lf 47830836371463) (lf 47830836371463)) (node (lf 101716973740181) (lf 8855211860285916020764) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 1441947) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577896633) (lf 15839133804) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 11074183301) (lf 3359007) (lf 1062946280223637542) (lf 11074183301)) (node (lf 10551960982613777399830) (lf 12215148598) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548443) (lf 1008900880973791272) (lf 1548443) (lf 1548443)) (node (lf 1585320401457315920) (lf 101164197019656) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10537246859) (lf 3293511) (lf 10537246859) (lf 10537246859)) (node (lf 10920940896786378440740) (lf 954842291477217296) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 581699) (lf 8265096203806836424750) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 91268994875406) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (node (lf 7010555477762724118670) (lf 7822230218754297856024) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15973728398) (lf 747682759421771784) (lf 15973728398) (lf 15973728398)) (node (lf 132507192074417) (lf 135249997512726) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 100615985488007) (lf 783715955963707422) (lf 100615985488007) (lf 100615985488007)) (node (lf 9002857885867424645268) (lf 7822239228152575868956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287332377) (lf 16846258284) (lf 53332287332377) (lf 53332287332377)) (node (lf 15638143161) (lf 118760409858116) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 10134560903) (lf 3457321) (lf 1062950678941237304) (lf 10134560903)) (node (lf 1400995) (lf 1080980471888609364) (lf 1400995) (lf 1400995)) (node (lf 532541) (lf 14227767336) (lf 532541) (lf 532541)) (node (lf 1876163) (lf 7305658325498614562824) (lf 1876163) (lf 1876163))) (node (node (lf 25839664226311) (lf 3211609) (lf 25839664226311) (lf 25839664226311)) (node (lf 59926403964965) (lf 7896026197850478526480) (lf 59926403964965) (lf 59926403964965)) (node (lf 15369674949) (lf 7896161325630509187124) (lf 15369674949) (lf 15369674949)) (node (lf 16175145189) (lf 9076536752677232869390) (lf 16175145189) (lf 16175145189))) (node (node (lf 83418980732527781374738436) (lf 10939924496) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 864788446912544912) (lf 8855392002071987912728) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134419) (lf 1098963530625744908) (lf 14430134419) (lf 14430134419)) (node (lf 16443662515) (lf 7969822184643240591382) (lf 16443662515) (lf 16443662515))) (node (node (lf 48932092846103) (lf 105564055535656) (lf 48932092846103) (lf 48932092846103)) (node (lf 105015777091751) (lf 8855446047466539712540) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368537) (lf 140754334023716) (lf 14564368537) (lf 14564368537)) (node (lf 17248821441) (lf 135254426697816) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 972874287541846052) (lf 1138823)) (node (lf 972878684850667668) (lf 11544059948) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 31339772715033) (lf 8264925058224903012382) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321749) (lf 138004279394384) (lf 6510321749) (lf 6510321749))) (node (node (lf 9731907719) (lf 3178809) (lf 1108013063494090856) (lf 9731907719)) (node (lf 56628003282983) (lf 5829855753602429288464) (lf 56628003282983) (lf 56628003282983)) (node (lf 4228243487) (lf 8264961094718503436332) (lf 4228243487) (lf 4228243487)) (node (lf 7852564517) (lf 6789068428839538032652) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671480967) (lf 3342691) (lf 10671480967) (lf 10671480967)) (node (lf 130303739076749) (lf 7822122132363240767512) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638143175) (lf 123157516910646) (lf 15638143175) (lf 15638143175)) (node (lf 16175177957) (lf 129752305074196) (lf 16175177957) (lf 16175177957))) (node (node (lf 7822230220957885309074) (lf 10939990040) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 64324987412517) (lf 864776894657396764) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406036) (lf 882790749182656534) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 65427854778423) (lf 118758396592166) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 2483134469) (lf 3277077) (lf 1153029267752779812) (lf 2483134469)) (node (lf 10478164998020038606860) (lf 1008913530995081268) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953526425) (lf 105563719991326) (lf 12953526425) (lf 12953526425)) (node (lf 15101321431) (lf 792714907404632072) (lf 15101321431) (lf 15101321431))) (node (node (lf 15944059559947) (lf 3522881) (lf 15944059559947) (lf 15944059559947)) (node (lf 8486322024707295297670) (lf 8264843985735028801552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197744817) (lf 8264952088618760306734) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047274535) (lf 6789140486433576091660) (lf 7047274535) (lf 7047274535))) (node (node (lf 97316510998665) (lf 3539313) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318524510375) (lf 10200875032) (lf 97318524510375) (lf 97318524510375)) (node (lf 15906414733) (lf 131955623329876) (lf 15906414733) (lf 15906414733)) (node (lf 62129856946281) (lf 9002839851673342902292) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87421443301523) (lf 954852741669879836) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702859493557) (lf 7822203199355556839452) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804653068487) (lf 13153894427) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577798361) (lf 2097328) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1006706695) (lf 3490079) (lf 7969822193439333613606) (lf 1006706695)) (node (lf 855771350710796430) (lf 963875884313002048) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564827) (lf 1008901980485435432) (lf 1564827) (lf 1564827)) (node (lf 140752589668572) (lf 129751499767816) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 9731940485) (lf 3293515) (lf 9731940485) (lf 9731940485)) (node (lf 3020251147) (lf 6420241635954756255760) (lf 3020251147) (lf 3020251147)) (node (lf 1630403) (lf 8855401021365870575662) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 9530114062) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161207443) (lf 3506557) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959783715618958) (lf 7084369463003828371480) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 184724396580880) (lf 972862740790706184) (lf 184724396580880) (lf 184724396580880)) (node (lf 141303419347121) (lf 7231862349700968775702) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 6715326495144419672198) (lf 963859941058854942) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638441930791) (lf 7822284264148849655836) (lf 34638441930791) (lf 34638441930791)) (node (lf 1549291054346960920) (lf 16510050422) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 1108019664322756792) (lf 135253218738246) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 11208351879) (lf 3391789) (lf 107763951337540) (lf 11208351879)) (node (lf 29139809902597) (lf 14228676692) (lf 29139809902597) (lf 29139809902597)) (node (lf 4094009373) (lf 1080987063388209192) (lf 4094009373) (lf 4094009373)) (node (lf 1892547) (lf 1153012773199069192) (lf 1892547) (lf 1892547))) (node (node (lf 9961376916589078724614) (lf 3359067) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11068316684945203691532) (lf 8265006115321614434320) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1468229559387742274) (lf 8855401024664405458996) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 7449976939) (lf 972874286065451022) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108257235091) (lf 734173610880778264) (lf 117108257235091) (lf 117108257235091)) (node (lf 1080969475564880016) (lf 117657945423896) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 64327403610181) (lf 16845488142) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 101166076067876) (lf 2007157) (lf 2007157))) (node (node (lf 48932092846089) (lf 117660831105064) (lf 48932092846089) (lf 48932092846089)) (node (lf 100617327796375) (lf 783713199668396062) (lf 100617327796375) (lf 100617327796375)) (node (lf 778333) (lf 1130533259983028262) (lf 778333) (lf 778333)) (node (lf 3187075) (lf 17181769832) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204363) (lf 3178765) (lf 140749300858916) (lf 1204363)) (node (lf 1269787) (lf 819750800632234030) (lf 1269787) (lf 1269787)) (node (lf 35737953443865) (lf 7896017198347805163550) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241820701) (lf 140754334613612) (lf 6241820701) (lf 6241820701))) (node (node (lf 10268778629) (lf 3359035) (lf 140753461706862) (lf 10268778629)) (node (lf 56628540203047) (lf 6715299469142098378768) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819292335) (lf 8265006130714777223212) (lf 12819292335) (lf 12819292335)) (node (lf 15638241477) (lf 91268860657676) (lf 15638241477) (lf 15638241477))) (node (node (lf 1187857) (lf 3260777) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486540) (lf 85772107743256) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564237449) (lf 8855392024062220468288) (lf 14564237449) (lf 14564237449)) (node (lf 1080994218402152620) (lf 6789140490831622602772) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1237015) (lf 878288799225069596) (lf 1237015) (lf 1237015)) (node (lf 64325255864341) (lf 1080949679992406044) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587207) (lf 1107970730551590934) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880247) (lf 135251071254566) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630814725) (lf 3408153) (lf 1153040262869221412) (lf 4630814725)) (node (lf 990878240020267148) (lf 13087703092) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499755) (lf 116558836432926) (lf 499755) (lf 499755)) (node (lf 14967038111) (lf 82472499068936) (lf 14967038111) (lf 14967038111))) (node (node (lf 24740957921293) (lf 3227973) (lf 24740957921293) (lf 24740957921293)) (node (lf 31338833174537) (lf 6346391609265000529936) (lf 31338833174537) (lf 31338833174537)) (node (lf 141300197695665) (lf 8264961095818015064110) (lf 141300197695665) (lf 141300197695665)) (node (lf 7986798663) (lf 8560027917512914272268) (lf 7986798663) (lf 7986798663))) (node (node (lf 96766755192972) (lf 3252619) (lf 96766755192972) (lf 96766755192972)) (node (lf 131403519221927) (lf 7895981166252251250712) (lf 131403519221927) (lf 131403519221927)) (node (lf 15839494284) (lf 131956428636256) (lf 15839494284) (lf 15839494284)) (node (lf 1657386792662171752) (lf 1153055654958497812) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 100615985504407) (lf 1008913529384468508) (lf 100615985504407) (lf 100615985504407)) (node (lf 103915996881045) (lf 95667980976156) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571222) (lf 1269840) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248985305) (lf 118759604551736) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 1543626759) (lf 3260709) (lf 972868784883367974) (lf 1543626759)) (node (lf 8191210140077751713934) (lf 12886237248) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056371) (lf 12080021544) (lf 2056371) (lf 2056371)) (node (lf 942181) (lf 6125057697579801018376) (lf 942181) (lf 942181))) (node (node (lf 95118293049477) (lf 3244369) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745468587) (lf 6641611572038928285712) (lf 11745468587) (lf 11745468587)) (node (lf 1459212463387459588) (lf 131953073193006) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13282160193960349040680) (lf 17181032462) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 15944596496403) (lf 734170311808974864) (lf 15944596496403) (lf 15944596496403)) (node (lf 132503030849709) (lf 100065759117336) (lf 132503030849709) (lf 132503030849709)) (node (lf 1513271053890756624) (lf 140747891343368) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1153054011731837104) (lf 792724803948953622) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7896026205551489900678) (lf 1080971123556745246) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 30239992635415) (lf 105563585773596) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272279) (lf 2097403) (lf 15101272279) (lf 15101272279)) (node (lf 2056427) (lf 15838576720) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13356032135) (lf 3359023) (lf 140750777352262) (lf 13356032135)) (node (lf 88255274414891845003001860) (lf 14362632278) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559213) (lf 7084333445201925619756) (lf 12953559213) (lf 12953559213)) (node (lf 1925283) (lf 140749300629512) (lf 1925283) (lf 1925283))) (node (node (lf 96216999387275) (lf 3318163) (lf 96216999387275) (lf 96216999387275)) (node (lf 11068532865973856010252) (lf 8855391997673941401616) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12027736550504384708614) (lf 131953475846196) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726059) (lf 1153049057485979662) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321931657349) (lf 810737553325326360) (lf 86321931657349) (lf 86321931657349)) (node (lf 7717953587) (lf 711654505716105244) (lf 7717953587) (lf 7717953587)) (node (lf 102762974726248130400632900) (lf 1044920335231418382) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852564533) (lf 118758262374436) (lf 7852564533) (lf 7852564533))) (node (node (lf 10330573028832560988168) (lf 1335336) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 7010591510958326464662) (lf 1080950779504033822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287955020955674) (lf 138001058758712) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3260675) (lf 17181818990) (lf 3260675) (lf 3260675)))))))
set_option maxRecDepth 524288 in
private def p38632 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x248440dc08f080f23fc40d4405880a114c203518584c6461241dc2651075483649f8828a417004400681d6a41300340ec51b584ca0afc15191b5011d20ee35b806505490f3e497883a87970f3c22583caa40f18f428085baa24f01fc8935205830618ac2cb52038c72195a900c46f08f232220efc1df1e1e07cc7df41df83e207dc78941db83be00640ed51ffa3fe48047c082c51f81480616482cb1eed47fe72a8e4f058e39228fed0031f160e8478d4e599c6a39641d08e48a3f709ac0258288a3f312443199170a3ef47dc7898fbf03ce3d2a8fbd1f71e1e07bc78051f783ea07a47a351f5829e064a8ecc5f123b147ce2f891f18fd6196232ac6230bce1952870c01f019e43828f7c2fd23db255443dc93510f547ae35a86e0a3d30b5419951e78d5a0a423a0c5530c321d028f2c0ad01cd097622784490c7609728f1c1110051478626a86ad052205e406780288e831c2c3a051df893e0ffa8eec14f03b1476e334866b0e6547663f7865884b708a48bf825aa3af22ac49151d58d4a443a8e9c14f033147460c783c8a39f02b408e50878c7a184a842d085210e1cdc84151a1888e46844a650f9845243e4309465b8c02152212dc64104b5196632d86010cb122a622388b9115122564a38894a263128c8984243844e090a8e6c49b0e65472e31d8654a39315a43ba4939929624e28e3c26f05c200a28d3c05d234d47161ed82a4a387126c26051c1902a1fde3fb88c709f546fe00d8684a37b1b0c27dc4cf09f50d0e1a18732a377133c03484fc927724bc49d51b9870611928dbc26d0da21a128dad0d5102916be0ab85af0ae546ce31c854aa3631b4403882b2a35f01b48c0485d90ba46b64a58816a357435448c51a9a32a236a8d3c4cf09f602348d2c8c7129220528d1c2df069d239e4a388e68ee31a143ee87710c2546864ad889e929f123c2554809929e20248cfc9030c95467623684aca33711bc3f147e18c321f82270c4cd09c1466626784f6a32f216c8cac949118d464e7ba8fad057a3e328c8c6070a7509f6131827ca31f2a9454f81b1152d463623a87e2a31701fc2a5476d8fba1db28c4c4cd0d161382182c30508c9461e31c86548edb1db4309518587361a3401d827ea3071a2c370518185be02c408e517f829e06528bec1c10c7e097a86bc4a121ad45c68b8864aa2f718a4272853aa2f3088c24a81a3049d45de3798762a2ab123c8aa517588de186431891738c9a45c6257916f9212242c45a516d8452096a0cec2210c9615ec11a4197832e00440ce516b8012001406144cb84d6011435583bb051d1326265844909911fee40b87f980161fec3fc516586b6441a420c9471081206689088189fab017409391651fa945a6346827ca2cf09b4159458f84da163a8b2c12700b6015c02a8fa91dae3e5419e916384da1b5c159458f87e20ad22c4c5890b1e184a8b0c26d0d960aca8afc0b1068e04728aec79b0cbe1b828adc6290a7d45663c787d6a2af0e0c200515588de12ba44cd14f113123c64a489189003200447885d2a2a7053c0ee489b925e226a157c26d055d454626a826b00a600a249ec6290c2520d68a886e0800f001c0008834925b25244964805900a24f28a8d14f123520d60b888350ba5453e4a5885ca29b16742e9514b82a211928a4c04f078606628a3c029016708b4059514586760cdc2325121925e23c2427d121109d203e42c864d101e243289dd13b109d450e36a82b4856f09b415b415582aa075a8a0c14f03ad44fe08d8354a27b121c120513b92b6240289cc18d02f600a289bc177030e00a2120c62b048144d63148594a267448c32651318c8208a408d825ca23f089c88f512f84da1b5c15b512d8902131a411c93f104544ae4608837925e20da494c93f12514456312853a906b445441a5129929622f2893c6d7056923ae4ad88eaa24b2114481487792a221da891d0c7120544864ad894ca23f18b42408242a23b230c47f8860a23711fc87f51198ba6445e45e9115929623ba85dc62d2175444e3709111917a252c48d510f8dfa1c7a886c88d128e254a885c80d12ad442605a870521fd24c64a7870b101224c43a24933811239320c8c19109e2166a405c80b126543be23b90eea20f11fc2605105886242f2881c0e104854406137827108c943fe16f831ea1bb123486e50fd915e21164a88844a1f7439c25550f982ae096a445c951111543de26c86128b5b158c2d650f581c60a0c19050f382ba1ddc2cb50f18e160bf2877c6210e161f9a876c38321d70b7c2418464a1d308843108234a1cf431c45750e5890a060425950e386ee0c7a870c243047e12140cc50df852a3e3286ec37d07d1436e31087e4a1b3062410e50d7845206fc12d50d59292218a869c0f11da1434625588b7901e22da487c7f7121e199a867c1c30435220649a888090ff256c43f50cd829e00a2865c22904b943262b385968e831d043f38931218f25444a750c5844612442578251218722b4860c95b109d215e4858856a17f02d418f50bd88fa130285dc22701ca121c12150b9891e42de2368221095e02fc45a8237101b2034425412b844202fc11b812b105721144a8882a8483089c0c182408967089c12044b1896610ec25850b58442186c23682348ca3088c3198491049d193e32885f70c9d42ce20a848d096142c638184610c25) (ReplayFast.packedGroup 6 0x4a5e8a18f72a5131f6c3b587d8a4b3252c7ba5245858249148ca8f89123249dc7c587ab1f0d0f061e08592a4a300d4924c57909bd478601a87f8a36b053c49f51698c12152a889c0c70051440e31d90caa1e300e4345911323114376313823ea163189432b495ba0320b0480349518a9a252e19f89498da2459a4a3c7ed0991250641b800a927f07640ee893589421904865492f8f7a132248bc1e92491067630d819c907b07a441e491580b646d2489c26b23c104ae23b812a92171adc944490980d2494247fc7df216123f623c90f091f7010494f48f980da4a5a187c133061d23de034925884c7098c8b441918c52064211ac2210469092e111824a84a3088c12848df8c5a440a13dc26304f50a06131828084ff098c13f4237844208da11cc221047108c611082308467088411944dd899a137226fc4cd09bd22e620690dc84a7088c129424f8446093a126c22304990a9e13282a68547099415144ff899e13fa3ffc8b90ffd216645c8858909b22e4426482f917220ba452c90b11490536485814c9157242c48448079156201a40ec8ab1039221647f8884900723fc40148cf91fe233a437c93510dd20b649a882c911b251c44648a392a2228a418c9511061229e4ad88a680d7256c035489192b62242409c92f102523664978940914324fc4504811927e204246bc93f11bd20864a58820910f2524443438192920e023fac9490fe9199e48b866691ab245433348d39226199a2ffc8fd0bfd229e47b85fe914b23ec2ff48a391f217fa298c8d90a61228646a8530910f234c298488591ae14c2223c8a7088d21ce451844690e3229422348319142111a1c0c8850701204e443838085bb21cc16e481190e20b720a6c831029901ae408806a8fff204c035400b8ffe002a3fec7fd00151fd63fa800a9007200c0054807900e002a33dc67b0e3d492e113924aa47b018c91e52a78c4e472a918c0692461479e13591e6a36309b48d851c98fba47222d7c4d90b5d46f603491bca2fb08a48be5185858e46128b2c49b22c9163e03d858ea2bf01dc8af415b8456056a3bac7dd0ee90ba613782e8856309b4158423d844e08f211fc227047d09161138244852309ac148428f84d60a3a145c26b05150a36135828c8e071f7c381438d84e20e322b9c4d90ae50a26135828884b308a412c425f8452097a12bc22904ad436e23d90daa28701ec8a1522f80f648ba920c077248144be03f912ea54b1adc94552a380c601a4770521988b6115420042b3805219dc15944f78d6a133c90c84f6a54306dc014529f826e028a191c0fd00510a9635b8265250e0a9218ec31d089a0c8a94ec7a50fad4a6e396875ca533057410b5297826a028a94ac7370db9484601e9210a527064c00f80e6a523043409f483b8d664a1c41d48f18c02152a27ec6b509fa23c48f5524786ee43ac1bc50ed893e43b2425c84b088e242c45348c7871e0662436c8ab10d9218e160924689fb09942678863118e0a9427e83d10b3a07721f6c3ed08c920a649f882901ed4a3e08e836f239e0ddc058875706414a368d586dea51700f48c1911124214a261608093250f46ac370514384da0ff48a15217a42e1b7a942c6410a910ad613682b505660fb48a250e18c5a43821f9c26d07e54a0e48188e592a22392908c4cd0d16484293ac05b0dc249d493e49238b4e0f8c4915281a1fa12a293cc4cf24f1138e26684e2a4ff0994152524784ca1adc92351c18d6a47028aec1210119251635a84fa92471adc13282a510da22ac491894522b9449e1369126a4fb00bc0f9808ea4f7044c01452798b4a13f2893c3f1224d49de34491ea87e71b541f951d7903a475c36f5275a3ae20722dbc14703d206d22d9c5b70b6549ce31485968013002407c52718f4a250a493c94b124d49be34a857d0f0549b612381d8904b2524412526b814a03e244fc95b113e111a934c14703d215e401e8170a4cf07cc2bd85d2a4cb120c1e6526381ca0652930d24d2479497e92d808aa4a31694928525d8cba13ea92dc81d1156234427cc4cf09f1494626782bf0d86494492cc3d9246122f626681f51179495e26688bca45701a49159230928709b489348f38f4a10122cdc043014516662cc86030b3522f62bc803d0ba623bc479894b11fe22f44a184e30cbe1e6a922c069248948ae915886ca4ab20143c148f588fe0c6241ec1470af206d42e9883d115623d2929c7a50b81494690f84fca49f13ec926c0f9241a232a925c62b047d48b645e894b00d248b2924c03d0af2051c27181b5117620e64a48838a48f0f641525245a452487c049c2650125490e37b870ea4830cf48b0523f8cee19e4014521fa43e233a2d9c5b30c2548f635d84faa477017491449119296244433348c384da0ad2402c805118548e68d6808aa45b23248de51c5a45a022a049c6c123890246048800101250fce1f982b4a2a708148a95237908a214291ac2e708c946b68d688bca46700cc2e1523184ca1b0c152522f8d96163a916c81d245722ac46891bca453133c35f85a309f9489e19f9160a44b1d943cd522392421b82910d1291191487e47f886a8fef1fdc45d521d8cf61cca90dc6870dc148663709217a32a2462187c30f047647922e1c4cd0d2a15dc27145c18b8218242e152158bba484e2b385bea42315e4271483b87c620ea907d1eb00ba)) (q (ReplayFast.packedGroup 6 0x3e2c3ac8b7503de1f2c7bb415f82de0f3c361851b0a46057c4bd8f41256e3ddc0f78aa4879f148c1e78f7e8baf0c941b943cfa37a233489088c92252078c1e782031e8216942e985771f0e1ef47c543cf9e123e2c01e85c30f7a3e1a153cf0924a23a720b7c5211ef1057e037816e81f7024c28d8f7a81273df4049815f01f63b847758ee91dce40e4951851f1dca17d4153813722d63a4a153c68b245a4b2474982a7123243548ca84ff11f601bc76388630b523b8c3dd8eee854f208c36e91eb1dda1cd416083131de2368c77140fb82be024c7be83cf0a4a3dcc81c8f7b237a465448c85d701f6047c9548f811ef2208c3458f830dba0c4c39a882906f103ee81c84cf237a232446888cb241a1fdc7c091bd232a2464465920d119244a4030903910462ccc09b82a701f603dc192832b00064624817903106261d2c1b942a7826e46f48ca89190422234443680611d2a3de47a0868b034a068c36e8aef054e1cd421688be9d2b2a943dd8f410b523e22599d1bd119244a47bc92c91d291fde108886d00c2099403788fb25522ccc3fb80f7014e3a563e68ec28fef44a40308265048e07640ed91dd028a0f4415380f30ff21fdc75c803d1d291fde96480351e41175e3fb8f81237a234443690391eee01842eb88631ead1fde8de88cb241a2344267806104ca01bc10588fb25521fdc59982c11e3a3ad274dc4bf0ea20dda6d1c4bf06f1175e34582c10dc2246c48c91290bae4b24037820b11f63ad21e7c51f1efd057e7668f73012640e41e7815e966701bc47d8ebf014e03dc12381d923ba05147928035100d22fe1928376879f3df41e788bf12f7171c7bd92b71e8246f47c588cd11b225ea598c845216925ee3da87c11f1248947c348bf80de23ec9548f7b099e46f446488cb241a01841328e9d014e03dc12381d923ba05148f08f089077113412143cf841208341e745b78d121b721e7c0610b8e3dec78492b71e8246f446683cf0b6e0f8c7c487b51f15057e0af8f8090471a1c39e86dc82bf024c0af45d780c243548ca8863237a3d620afcf7b1eee49148de40939ee6024c76640f980ca218a049c51901263dfc0398f7d0bae057c47d92a91f02018474e80a7259200e445d88bf104a208c46b80f9018a156419282eb0e6a0dc4414c4bf1f1519161de859282df4ab4051415f841208347c0806104ca078c2668f7d02be02d47a08da31e1200f49088579028e22ec46087f5106e4484055816e82bf3d0474e815f1e11175e28a8f788127024c7c0415f807a029c41d409382be024a0b7d26902de175c2e984730c3608dc32285a10dc7229c421415f85823dda049c51500e614647be809302be23ec371903d205643c475e46e380e623ec3718f7910523e0241dc4cd028e15e43fa88bb09bd20a635b9183123644a49648e9b10763b043da8ec28dc701cc47d806104ca3de426686e31d7e048c0538039105222ec46d84df0aae17242e78b32905320943fa80f7028a49b2371c6b70d16460c94582a512360f4489491530dc5057e28a8519041a4aec7bf40938a323dfc7be851500c21464952809302be20a409b8f810d6e40cc48d89192252435493f897b25923a6c1ec8eb692f73d5c1ec90209053057c049807300c2028c0218f810d6e3c0c8d5903282bf01cc049815f026e46d47c086b72066246c8948f7925161b8e9648e948127024c371840510524084813902510771a2c41d4829a56207bc598409380e60184132815f026e46d478f92cf105225ec81690411d7e24fc04980a70072051495748298d6e018478f92cf12f624fc0a2882920164a2c1ed8f289053018413290351e423ae404980a7006a4aba0afc06100e6028c0088041008607640ee824707a220a4805815f1d7e048c54c52a580c2145495292d11f021adc819891921aa3ddc4318f409e071adc78f88631eae4a2c78152d184064aee7c086b71ef24a2c78452a580c214549529027208240d435b900b25164ac41018f28a54b145495286e3080a0f8c2d38c60a54b1b0403085150a32080c95d83db1ef2402c7c052178c861fca81bc4fb0e76485a819c6e10d121a2c81987ab206d45ae91692c89e4746548de4f1fa04a1adc95d4ebb8c4a14e275acebb1d6a3ae48de868b232a24648f54f1d80c2029c09191bd2456232c1e8920d03b6091c07b415f82be3c748049025254a3c7a0afc4cd201a3c8c75e903d04ca018401a8123014e4b2445d88bf0fea208c0af916a9e3b07d478e8e951e4a43c635b90f0a0171a2c1524829a05a402c75c80610d6e49fc09180a710514b3e7848f7703ea3dfa3fbd0251d6e1fdc81052cd82fa056a965c6890dc14b2601c9188a44b0f8c91252c78d2a138a962c03909c1407680b85a720393d4e7a980f8a0731adc3619038a587120425952c1893a095a95fc4a104ad4af61ec922aa577408478f90252516408a8d8c38502b53d761c4815a92b7256c8094f5b8c5a08fa7aac8f10a753d4e90687fc8fef00e48c486b50fed242e19f91b08dcb235c45f46e39eb63d547ab8f5d1ea61a2c030890a8cbb1b9432e86e2a57318ec12c52b79ef63dfc2d28f40a56b1a9429f52b38c820962958c3d907b63d72957c80310d5497692e84e0a55b004449f52a99d9a048c74e4867a2224aa2414c82910cd4aae860824ea5531a2c36f455da352157294fd21f2461) (q (ReplayFast.packedGroup 6 0x4e661e2878d25a94e5e36a82b0a72b05cc9c9c56f02b54dd621b9374a72311f421884c4a71f01dc157538d85aa0a54197538b928615329b2d36512a54e2624d836109814e1e0c0823ca70b1a9c146532782ba4c9a9b7c49b26dd487633a921c8c4f189c8c35383913e21d417c5381886613129bfc07b055d21e6238837d081e09d41d1887905fd4df680f909d11071a9c145485790ae220a9bdc29506594de62409312a6ef1fb498953758902131239fc2d5129a255443f887b10160cbc17c82bd0e7d21f643e880d04714dce06d911ea6e3126c1b184c6a6df0d84882536d85aa0bf29acc62726b121e64468878a6d70df49b4c781261d4d9e396810d0a9d4d964738582a6c70aa48ef5361900623529afc7190e261a129aec77721b54d6e20c894ea6b31fac901491d893224729abc2df021a0d3a98bc7ed262d4d5623a87810fc94cce24380d9047a05cc0bf80950052471c999813501654d4e0cf9298a69f03549a75351883212aa9a7c0c900514d3608080b2a6970e0c1e45349a1f61f929a3c4ab268b439c3f346238c46461a9a1c1890b2d4c3e23a930f0fc94d0644a8852a67f1b44158533d8ad6056a99dc2bb20994ce61548105069d23a642688e8a66f10dc260533381b208f4999831ea66b4cc418c5333863205fc998c6a7051d4cbe23d8621265b1c143f3532b83020f22982c47f06b64c12994c5670b794c9e3bb83c8a64b0da4991c7ed264310dc264531f83120f2298ec07700514c6e4ab88ab0c8d1f8686387e0a6331c6c06e831ea62f10cc26453158e1643bc8f682f8a627126421684c4a5fb128c97e531182ca08d2987d10d074d4c3622d831aa617115418d5309831e12ca983c361260b126c263530389360d52980c2ef10614bfe1be889ea5fb042488152fb82120d5297cc6cb056120fe41f81f8a5ef0364121483f908a20fa97ac499084a42f2979c04f05113d86350828a9cdf0a2c1448669001a459a722c49908561312720cf611c8a01a40338e409c8b3d8473780651c893d8602c805b00ba3d82978c05b0d86023c8d284fea5df080c8ee511983ea15e401e911909c54bb635092eb808a0a32974c1f123c2217404852e7807e497488e85c290e30f5c43850cd80ea4332972c6c305454b8e0a8838c966701dc59952e18d1a00c440b8815229e4354131827f1d7211c416a92daa5bf18fc8b652dd811e3f5404852db8d6e016c75c927f06fa124c438c333110221c2963c57d258d252603b8948a5b31adc37052d7805e40aa96ac04b05194b4e355828aa5a312dc232528b809e4a2a463c699118d4b3e31f90ca9f0b1ab40298f84a577013c1df8289090e47d295bc04f0d560f0c14752b189324412957c66b255b0ba4232515d805a015c8ae52a987760a3a952c02d0d62049c8ebc73b23ae023242fc85f04fd488e2039222a06f1ac481b52a380a6402a945c6a124f30ee4147525d873a4972936c9590fd1497634b827ea4b31a6427052518d7600b409391a691330e0c20144219132108242fc85f02e149267918814a48b01ec805522586120ad4334828f051a0eb4180914508ca0fbc157430986120ed4144522186021192906c057247a469404551eb8fea207c06251e1807a0e6c13f516b80ca0f6493f4eed9dda246a8a9c383093e100a878c6690519410624190fea073037429e50358376056a819c1b9238d40c60228071201540be350828ca05b159c843502b8af2138a813c06f0145216e791885aa043080c05150158736461444c8422a0171b2c3508f859186459c14790ed05193dee356828e9ef3115418f4f598d5a0a327abc30b05193ca60f48f2592f61694400c80111993c86037820901453c7e02282889e3b461434688349e0700f42668147128249a2778c63d0a9d3bbe03880a29ddb453c13f4ee98c8245b242fc83710bd3b9e03680a29dcb0604770c4851d8f18b42594ec38dbe246c760d12909c13afe34686e09d7b233c49086b72305231e01f84e304fe15d44634eb98d6e0b0c1514eb780b60b0c93e4eb5807a492274ac6d7021a459a749c71b0eb9368e32d853a96670d3436882b68647053c19191dc92930d344a4486790ce4b22577c4a1080525ee033927892a31d942e1879b11b2230248ec42b098100160028ecc91971264261486d807221b245fc64b1146240a436c55911ba236c894919524b9218e36a916690530b9c34247f78c12153a2aac60d0a950f3e910923c812701c44a84005800a024c038925909e61532153c701015e0ba2002c005012601c4153895120290a9e28c8f7e800b024c0388f7d054e3dd49548f7b129623ec28d851512863e140f18f811ef20f44358873b0d161b7448d891d2252235c9088f0904063d0402f85550d16246c48c91291072462426e80050b9206d2153cf75012601c44a582a70a9a146c7c043bda2221b72153cf7d012601c44a582a71ef614547c28f790d621a2c36e83b7923a235c2ac42a79efa1cec7c2416f893a131a049c0931ee9057e31692c2828b0ef41db84b281f701cc05140939d9a3dcc04980fb0a463dfc7be826500c246f4466912102de0f3c46488212252133c28d85230fee057c04e81371d3a0a9c053803901861fe426f822f028a15d40ca47f7a552010447d801900de3d0495b87f70baa17440f781e90aea15dc7bb8f0903320ef47c347f78aa6) (ReplayFast.packedGroup 6 0x362470d812103ca48e49fc421f843e169c70e8e111b1e1a2c96b8249a25649a210fc21f044e08a4400826704d2283c4dd89d508ee09249c148019032363c4008d709033015c2cc82291032362c6c68d871ac61acc919857712a2133405388c5187206ac4034819900235bc6b492330eca2012400c1ed00ae04840538f031c1e499c40c808a8f6f183430885bf0056379c6ab8d451a82351c6a18d5d099a49a42bc8147014e017c2d3883314ca1fd2004c0091be506d603b880080131ae46dc8b6b0012003403b8d79036a047c09087b71ad906d68c5883d0d7236e46fa8d9516d63864004807f1c2616946f4803103da016492f4009a31620f435c8db91bea36545b58de9006238640f6805907e638747028009102a022a004c5a703da01648ca8825107248ec709916312860c9419e83d11af200240da4e058d7236e45b5811f100235e40928e149beb08ac3068611045201ec8a193ec96d70b246d2483d8d7237d45b5883d1c092dae6a98b6b1ab137d635c94251b0a00344a58df4a3171ae4227845d2316495c3539425061a013c14583c90f863614a0b93fe9b0b36146ac8d4f0582354a9ffd257284a00343069420a4af462c35c860d1bc2505c9ff8d5316d6495c6ac53ff8d72462c6f094170c1a4ffc92b8e04a7ff1ae48c58de1282e183441e92578a2e152a6f0cde11a9a353c15c8d52a3171ae48c887cf2315464630394250096014c29d518b8c1a36e4a0b94210c1a462c6dc47b7844e08b43db4df58c1a505c2a74db99bea36e46ac4d7f809204ea402c80524dd35e66bf82c91af136566cd82c91b2937ce35c8d489bcb0c3438f4dbd9b660b2c6e44d859b0a36f26f0cde5058a0afc6f04de59be60aec6f24e059c0a0b246f2483d859620f26fad1911bea0aec6f4519185860b246f04dbd9c0a0b0c6f94db99a9e0af46a64d8585960afc6fa4b6b858e0b2c6a6483d9ab20b146f44801845a08a419e811c8f6f0c4c07343178d4e0c5c14646b99b5e46443db806f045608a441e826d22861b2c48594091bae230c6e88db90d720f44291851b285237146de81d925de168c0f192571b091ede8c88daf16d620043db883d907a36a23dbd42d008608ac227822708ae181c22e861104da01c436594091186100c3d687b7078e164c0cd4b6b9002115c22e91911b2220f46d4826d00e21b2ca0488c308061edc28d821716d520f64008db3057220f28c8c8011b663724163883d9b4a50b46d74801a3224ffc400826d28120824108820d045608b404f923f0052230c26b83d11b2236f46c280671b7237142d2883c9003200428d942a900350ac8c887b90412084410681e30a4236446d48dbd1b8a36146dc8dd700ca20029ffc06d00e201cc9ff942b9b5e50aca168da4a7ff18349ff5191a32236ba9ffd3ff0aa14646a169191045608a46c8806f03b2075c1fa83f11b4a50a4a15542d808a5092a14c60d0c22146c29185ba96d71834308819f0b7a181c2ca8dbd16d637128c8d4290082011c8c85429833e181ca148daf11f250b447d853b0c1a1844290851f281214542de826d28560012a16c0731b5e23e42aa542b9b520af46e45429a84a36baa13c6730e3d2dae6c28b6b1b715096186938496d716942bc81e916d54aa635592a8a7e716449f9485f8d2e0e8442f5423935202fc50254219296153aa0fc2270c0e08b4073804d0a71507616581eb0121505e19e80771296505aa0dc2bb01191b9637284e0a8331a1c16186dea82f18348b18548a82b36bc3ab8ddca827188423d87e6a823430c256516380fe458aa07c68d05924a92a06c87b11654ffe00d801d0d8a4ffa4a0c94102e1500e37e86d108ae117434d9403236e1e7c201540b83da16949785401885e071ca005409845608b426a80470051501e34d86fd0e8e1c7aa02d1290ff2058c26f540384da4ffaa00c7a508054ffe34d845d0c221bf434287c50f721dd29fec26b00514fee3d88d5e900315e440053f9a58e48cc6c4496988520f221d4c04f0751259e4b485c912cd493e031924ea7ef1d2438f53f580a247d29f9c3c303354fc637e91b6a7df135426b852aa7db0fc40f091270b75191611582270c0e18440ca864503254fae1418318a7d30afc0fb808ea47f08ac116923e9bcf379c02980471a99379e6aa80451bcd4f9e31993ae856709b415953e5845608b4146826b0cde00a29f1c491095948a6337828c9f0b069412648018b46200491446d78dae01fc7c253e1831e060c21c43bb87760a2a9efc7110e2e1a129eec619268d4f6e31f87a503a616fa9ecc48d07ca12b49ebc89511614f563ef8612a7a709bc136834ea7a318ac056861308a2090a9e7c61b26214f36274852ea797072c0e8802887530f0c1d453c989aa14e29e3c089025d4f16250863f03a645b29e1c6311a4d4f0625081bf04ad4efe31f81c104b14ef631f81c122d94eee25081cf04ad4ee630d93aaa76f186c9d591250c954ed630d93ab224a19329d9c82f1219141e37485070a494ec60708244a75f094417fd13b0c950bee17f843f05f54eb631e8550a75711dc05f8236a75318cc61b53a78ac6172c2c153a583020f2a886c46b26d90eae88683aa87531aac1484357888a0ea21a9c35708aa0d4a925c18324954e1e2429386a7470434396836506a94e860c18594a73f071410d539d81b608fa9cdc87f0659)))) (q (q (ReplayFast.packedGroup 6 0x479e2418d8117e2039412283b9063a0c8416f8376a29b1ddc3c7914d0fc9478620f8c78a37f1e7c3d18684a32f1c94394868495df0e0c577516b951e2a2c393875a828b1bcc694846f151e2a2c2058435085231e45bd8d170112123478188af1162431c42081ff035234ec2f081450e0a45ac3e8879d0f424f7a8b5c7770f1e1fa48a6c61d1a6905162f08d2908de10a468b848d1e0622b4448887f08161bcc0a287d10f2a45320a2cd2908de10a468b848d1e0622bc422843516f61e3c0a28d351b022fc27c2c5c70de634a42378f85086a1f6c3ec87770f1e1e343c38d350c3a45ac66e91970e0a1fa44aa895712b221ec40688b7095246fc65982d505fa35e405a8bf10302121412251bf951e2a2c389868518f21e8c2098d16a32f1bcc21a85c70fb61e1c3c687d90de61d6c5478a8b0d9a1c94342516b8de610d42e387db0f1e34d430e87870f1a1ddc2378a8f15161c9c3ad87050fd2255c406916b196635e48c8d0e517e1463624284b2a2d72a2c547872706be1d827c2c5c70de634a42378a8f15162dec7c287db0fa2102c2148f030f2a31e468b88ad1162022443f8891108244ac69d879d0f424f7c8a6cc790de6453466e829507ce111419787210eb544e62419138a29b1bcc396875aa2730d7c14282df063544ae2e381a90b9607e488ecd3502ba438627285989f0b2dec2e386f31a5211bc5478a8b0eee1e3c3c687871a6a172c30e8d3b1f0a22bc42290c71b021fa45f88705028a1f643d086850e4a1d6a173c2e70e0540ae28085c08e4f1c9c39586849f0b3c0c3ec87a51a2e3d6620a84a89e07102c2544eb988f64c5274acd6d2665218636188609c3b1adca0c4e1b844e4f4270cc46f27b9385602d93e89c27018c9304d71801e4382489c051122525a63c789689aa718ac6b8493b8c62354a41ec6b112751a5e34b883c9c2318d47c24e0f890a4caa706c4732621381601692dc9beb0dac98c4df380fe3a5201bc03724b1089601e902a829b08940a6438184d20e02409c26910250b7613382dc9023099c40848a189a22282298c4d10a6122162688884910f13444434de98c72153a6a1c47b1a85379e312853e9bcb00fc92c4de180d24b926dcc61d26a9367e01e92c69b3b01bc9774d9b890e4bda6ccc62b26110c3e024830e9b2f43ec8c648df844e237a6cac481048135ce3208d729b23014c7ac4d8f80a6479a6c6c49d2779362e2598243015a44e24b4c383031e25a26c4c9591b0f22dc8aa4d8388f6188442290c7046a4c9c86d4d818c3a059c23d82349afb1e7c3d193de9af711ac2544d798c3e4eaa6b9c4a30236097a6b8c18f0f1e165a6b7d2b50a7535b606c93869ad7036c9254d698c62186c3254d6383a64afa329c6250ca5357e20984b09283029c01a89409abb18d40d2824e9ab717343274d5981d209426abc6411aab042c8654d538b9216b26a7c78f268535360df84a107fd351e1a88355015a4c726a2c483261a0f1a6a1c621046d350611b8b6b909a25643f34a6594ca153a5adc62d04852d6623d823694cb473c03c8548941f1a8c9f849d580621a3490749bb80b63ae24a8c6a7062a0a32463d129229e231a49dc68725292306314902c917b01bc0a7820303b921864bd921f22d520f61d0827e907301a481b483389ca14ba40dd28d054520661ec82a484fb1a6413e48018346364213ec03f04f91ede00e91be84fb138488e827c8aa315440f8881b10c1191634c92e88aa31a648f043f587ea2a740b38ab087eb05b40b48a9487e7465c27d43bba2661f9a18bd1230fcd00260048dae843f10a421a81da83b3012c18b40099b9a00240ec821f2322369415d8da8843f1834a0b854f0d96252c19f801d00f6500c15841d98d720eec0ec86b9282e087c6a3807b244e18342a7421f83b21b2ca0b860d043e250c158833f0aa1087e35c819f08ae11749fd840283b31ae48c58d5708ae181c22e86111a9e07646a3821f1a8a07a41f98d531bc20ffc10c82b907b250941248de70b2a15e45ac43f39a8e35146ab81e91a9e183422b845d0c221ee42df84091aba0f8c2d3821516b5087e35c81d91a8e353c8c58d570c1a115c22e8611040a37843dc85bf081235741f185a71a29076635c8d4f043e07646f08205809e50920ecc6b92316355c11582290f724a2c1028d5d1a9a1b041f983d107ea3554322803f001a07642ce87c512a2356a1fac22b044e0144214819287e7183430882292282076c03e85ba843f1ae410f82491bc20eee3e58d5e8493014ca12421f8d7235148c58d571aaa087c3e28de1284a00343d68d531a9e08ac22b845d045210046ae81e107b61b042ce88bc843f1ae48c58d571a8a00f42668d4f04ca1d5434d8d5b0d2a170c45d88c11276087c3dc8d5d0d821d94937890f07421bd46f28d4c843f1ae4227845d1bc20f241868f60801337348c586b9045608a441e800904e61a9ca12830d009e0eec006802b05160e3c10f82491bce35646ab8d451ab61a2c8158579118220dc890893b24d249bc6a387651aba0fd40eb81e103c64532124cdc9058636a210fcdcd00121a9c186828b071e20f41dd918b284a014c02785990056003402582730d7218343088df5282e0fcc2df87b71002087c6be8d731b0235ec12492329003366c6cb8d831b32367c6ce868b25ae15e43b29254843f015c10f8e0d1ad6) (ReplayFast.packedGroup 6 0x44044148464a6ab12442468c28a687012c8175319891e4c62999c07711854cb687e84b0a6573b446328cc71a064e3c86f5327852a3b3a98ececd1db60b2415e8e2725be3b3a98cc48d197d4c560938ea0a6230e1c232530d89aa135c29253098362092a97bd0ab07994bbe142831ca5d350448bc522189060eb491052e59c9a3e3496fc071055d4b76222832ea5af0dd47db52c785060c7295fc4e5256b17b42cc5295831e0912930c78f24c1495e31492569b1718ac6c5528d82ba499e3bb92618bd64382923c48d21f548ee2f693a0a43f18d41285191892209427c2c0b522f5382e24380e5063d35e61bb8fb6828b03c40d1824a81f733f407d92610c2a34a423781450e0a1f9c4ac88b71c1635e48c84e0b828a03ec9308d290fe634fc6bc8e0b196618b4156d25517e1051607d92610c0e1814694846f243e0514659862d17e2447442288af096212bc2468d17055a48ea0a2cd29028a1bcc2379267095e31e445688af248e22442fa82ad0fae345c3ca84131f09487e69487f31a7e487c30a86070c0a11bc2419267095e22bc42290c70fca18b43148bf11a6a360411a8d8316f615ec1c185f51a2e428c2098c78a4c334a493088af108a18b43148bf11a6a360421a8b7aa4df12842325269833e085a933c48f091a33748768d16a4c3102c2584f5780963d5a92bc4e50a7136662428d98a47306c48a6c635049d44ae241818f01ca0912488c1890b3103ee694846f122203ec89587051af245343f38959116e464663c86f3151e2a2c2588d5f083e345c5bd85f51afa1f5a8a6c6210c3a2fc469a85eb031e4382895cd2901f605143798c79229a2dec20f8089096222b445788b3116221fc4488845105a21bc4209247196644745f884852322345c246912b24720f1c6c88538a4730dec92b81ff24720fa292bc38508a612145478a8b033e068c0d48c491a7618fc12f80e9021e04540948029016a062c12252479a522dec20f84b111622104459886f115a224445780890906464468b848d248e0a5466e835f1f45491e166827307960f1c0ae837b04020f9c91cc5c70f2a1f5a8c8c3831b060f241e38bf102ba063c139820103f234d416685cb22d7067c14988f31a75453663c81450de617d43eb8795055a345c2468d5f082622b44578891108a3e146599191223b18849d54f85951e2a2c241925706f6114c22d838707ce0a4c14a8cdd22720d7c3938350855b051437985f50fae11bc5478a8b07061e7c7078bf10c420ab465980bf275642e4424884519ba21ec45784af08860bdc13983c70d5e11348df87270e050ab61c18e0f17e211bc2418d83078e22bc14284af247212441148c48828b1bcc237878d0f0e45344ac88b7096245542578cdd09161244246916b1892345c3d58383248e100a07dc6f31a5211bc21a842916f6345c85988af108a431c8a681450f9a1ed488e8bf101f61c143f3861d1a6a4f8487040fb9a5211bc5bd8c791a2e42cc4578845223a2fc424288b1108222cc437882d115a21fc044840b151e2a2c7c2912b055a49841e682451b22012c29780fb0a4949860ae81f9033e068c0d48c491a76128c96f42ad890a114c22d83ad070e0e141d786af048a02d406780e1025200a407482aca25732cc694848d18f233741b782d5052a1d74390832e855b1c9c1ac8703055a1a12357c4e70d5d3e165bd8c790112102c7c2912aa23b18846c0911d046944ae2418b7b18f2022468b912b19ba0a541668273079a05740fc819f035240ac69d512b86be4a6a7c2c483151e2a2c22d83ad070a0c8418d80b50ea2350c0948bf101d2037c06680290a0a15320a2cd290852345c2468f850289244669487f31a7e44ac4888d791c1632cc92a8bf124c22dec9338d17082a0de483a5267890a089c382846f070625a41e38d350d4e187438f87e70fbe1bfc4ac8465116e122c2575261890a06049d281d904894956877862122164eaa705cd2924aa2dec7058d17082a3f2a705cd291c1622bc63c9259883e12c292ac70508de17d43ed87d50d3631e400492391a2e357c20988af20ea431c18687e7274a18845f8523989062a3c5458383237e495c3ef88af21da455466e4d7988de2a3c545878f0f1a1e1c8a68d3512ae256440688b722aa12bc66e848b092212346248d1704520e0c8f087df0dfe43b42328cb3090a35e45f851e18d0a46fc155840092234784488521f9966479e3858ffaa3c334a48f08fcaa157116c1904e0b890634a41c18d8317e231e4113841f1c1641d487683769223495469f8d2916f617d43ed86eb0de231e485589110896112422784510906479a855cd290916123c248848d19ba312468b8229037e48e2488c7d50f2a2dec2378a8f151a2a2454584af115a22bc448884524ae0dec1c383830d0a345c3d4841307ce1674851829b0baa1bd490f90a9215623bc69a868f0ef2244292bce0f1b062fc292acd2908de1e348a68959116e455425784b119ba122c248848d1892345c1149239248f06fc91dd1e116f548e61c18d3f151e2a2c20191bf0fbe43b48f3d24719661c2c84e512b9a5211bc2058435085212c463c8b7b1a2e22bc0448845218e44ac69a861d265a479a895c46f096222bc863914d1162210442285eb243e34ec0d4912b03fd479e69f8d2908de18748f387e70e1632ca90fc5670b2e354c0ae90e917e1)) (q (ReplayFast.packedGroup 6 0x198e3318f8f082e2dea003c281000e522a094cd43105604a21f5c89507d5001e9c88c791f761794003821719ba120c68b86631f1e36ac6d48f4307ba3e7c3d8944f1f31001e63c8fbb0bca16740038cdd0cc70a5468b400789063e3c6d48f97000e3ee4a8c40079b523e3c0f182032a0a3c2c2ea88ef11da44a449c9195000e50241e54007871e0c341d98f9b1f3a1a3c2bd8d9f000e1e0c7c886630a2a13fc7c94fbb99ba345c7dd82951b513eee2418fbb1a2e0a547c78dab1e860f747cf87b10f663e6410b944f858e545c7b94fbb8906513ca8281751b3a078403a8fbb2a333b2c18084651a960afc6d5550589060f241e287bd060211946d58db50582372aa27c38503c201bc03a8fb91f773e3ca278ed29f7324dc3e4821d07623b2e76582c5057e3dca765ce4b0572392249bc93705820afc72a49379f320b2c7254281a91608a41408483098a0fce241838329261004a4887ab078e09ac54791be8503522c1408c791a2e33742418229052a36ac880939107e62a3ca6143f39f1e0a6e141940928b90a06175838f023e3b2c5a58c57197e022420b8e4f1f1e3ba414d829929b201bc1c280a3126e00ac14180471eee3ee4280869905020fcc7dd483f88f620fc8744ecb8452522c2418ecb098a31e4a828b5d0112392c6a58e4f05820ae472a8e490f920c04729846503ea0ec471a5505aa0a2deaa8bc3012a2b0ec4232550581125412765c2292916120c08f8ecb098a3ba4a6c806f08be0e1405188fb03ba0a0c021823d07961ddca8a8b5d17a6436c4ab880d1b0223046855515852a3e3ca04cf73058e1ef47cc4ecb8906047c59a8ee900de028c47d8283008608f41e58b9d08f61e3ca048c6b12ae20346c04ec98bca5382712ce251d920b2c76555138de63e62a6cc48300de53640515511837e54246a6550f82ba0862a86d05d1cee0b1480854c38c8245b4a6190caaa170b1c7b9550988061b548b3807704ad541e2418eef29b30a0ca6c5505852a105c7365503836a35d2a80c07700f63b12871c5e5043524de03781dc905f11ec8714743825a1d0c4178936a8f3120c2329479030a471aa7fc07110c553f603888c2a9f70abc9c7807b04ad531ea638e86a9f305741e654f7894e522aa7ac57b0fc953ce04482951cfe4b7c82a513f86be0b7c89f54f1894643aa89cc719227144fe251913ea9df067c2d6c5cb0b5953b63d281d308054a563159294a9d74cfca6f53ada67e44bc9c793aca9d30394a73c62d0a7d539631f86f30bc214042968525008e028c037811729c745a42de54e1a72e44bc157807b0b81537e897938f0a99537673482bd1d1d532e1c1949121da1f74a654f59891a3d62a6dc6292191536602183c4a9af535c20f841518c5535e5ae8413166953561c2814f0789534e23787e4a9a317943ed513f8e5a44faa67c453070a53368f190caa9970e0c876849f0fbe4782a64c78f03120f2a366c6cd0f5142ae24190ab0789531e96f905ca98b1bcc29654c3836e478aa60c71b06395036a06910ca97f140429354bd84e60f1aa5dcccf052a342aa5cd04525f241b298ed31d25f23b3a9f6c0f127d9513e14a944ea96f315c0788bfca96b01b403a8214a967012c11e54b18fe63eda156c2ad1a7d52be4a185c0a95b383c1e286ab0c5a4b5412254a58c821cb4a5254ab8c06150299ec189070a4cf2a54c2730795529e45784aea94b046c2a754a384e2500aa50c1c11ae5527e6d89498a93b37746ef90eca937442c6a154999b5e43b2871d0c7108a120c3108d831a861f9c22d90e2a92f01dc8b354958bca10148b19252a9271f7c1718464a923120c142878d078d4fb611190c110fe4fb444f548f8302120ca40548d81e23122950c1bd2541521e3209486a9170e3ca44c11f01f5521e8f1854ea90b321492a8bbaa9071c2c16a82f8a86350c466d548181ca08f2871c0b50e0a438aa3fcb8d01e22eeaa3ec84521d151eea1d90e8a8f3120c23283c50506471aa3bc2850f1a0f2aa3acc0d223a2e32a39cc85223a2eea99ec1b72679478e08b91e2a8e306c431a946f8952430c127546d8eee51ae2ee8567240951a605a915aa8cf18843f3546586f6227aa31c49704a1518686387e6a4f7046493d545f8c4211eca298234822b1e343eb410f822a043aa2ec283030a0f2a9d8c18b2761516e20b82951deb3bd49c79044a8b303c424b921ea8af3b4c9c78f8ea8ab0a547c75453a216436aa28c87b1091513e0788c28a89b139c29e544b86421d5c18c544989061c641428320a88f360c4285445891e455416a939b1159510e11685490a9e5106282811ca87f05e40c58028a87b430c125543ba1fa12baa1cc1bf1ae550de86184aea3a312148e85435a1860942a19c48f0922305aa18c0f1188d40ae2f0902a8ae715cc30952638092498aa17c0b51a8550ae03d9166a853022463b446188b611342308828a8432dcc0d88b2a821f043c014541f82ea00a2a0ccb5d1a2206946145417870e1dd2402c8051b3d50461e383c9009e0a32543ca13142a1a12542ca85150e1a12a04c7770f1e1f9486d861d17c5500e1c28028a7ff293420989faa7f7077403e8528a7f31e343e953ed865a0f7c1254b6b88f218845b5911ca7d3062495f53e182f200a29eec35126660d529e8c607283e14fa9d0cfdd1efa0af47ca4edb9d9e3b3415e8eda9053) (q (ReplayFast.packedGroup 6 0x38b2712c7770fd218743c78c3a8f470a7c24292e50eee3374a4b870529ee001c9cc8b7b297602d494a80f105aa39b4351901907061264261874b1c4a2154440832d052610041f9876b0f4a1e8c3168711048a1edc8ee4e2581e251641258d3b033e3894778501981e20b54736814510a2215423c90c711021fa4196861d203152ee07882d51cda11e417e887510f643044aa82510bee1fa20a2c1451a2d525e5458a8f292d4e662428181270e4e442299398a95302d488f5497aa0a1bcc3ad5071a0d241c439d906ca91b514417e429f853e2fc2a44c36f1f6d5216353910e853f188414f8cdd217253da66dc70522b50a7e1c78cdb29110a7614f829d26c151d603a81d6a47f48fc17b547385aa0bda773d4bd05ed336e003948519b63b9ca5d50c98bb64322773ccdb08fa53ec00387ed1dce1274a398383078e0f24a08827302ba1bb43ed85c728ea11dc05f82d5292e08c2a3ac0071682313c23d90e90112211c42081fb033e389412b54738fda11f466d94fb044211eca3980bf05aa4474421884910f60bdc13983c706f6537444f5473800e2d046278c970112105c14a94c6a47f0574a544ee78fda11f4a7d8007023e131498984531a2e0f1c1e48c7928220a54139804f0cd21bb4a3a82b1291a3b9c7674cdb800e336c23e87ed247e1fb40039473108e21045a5847d29f60f240ae84c52626127465f8c1718ae068c20b808903f15216694800729a2535466dd48519b5547e2fa86f30fb5534623e94fb000e1fb472284c508a60f1ca08866d0cd21a849fc94d10f51547687384aeaa370dd4a585519a1ce436aa8bc49d219554263148538aa0f1ddca2955058f1a1e1c8cb55038c82153a85ec49d217953eea7b877728a62fc2a7bc007196553762498d16a9b3190486b53eda7da345a3fdc7fb011d535600394bb99662fc416a80bf223a212443d88fd1a7d52de38587e2a8a7514c88e5497a8a20bda936c2c7209939ce426926c825302fc0944e2587060fcc71284029cdb125c6244e5f9cda397c1638e72a91b24dc7e094570586393aa3fc60f0c0a1652a3cc84910f60beaa3ad47f01e251d4606847b109202fc16a887b05ed513e49b8e4f1f1e0b0c7e054098daa1f4a99dc61f28114066a5d8c6aa00f06f49594e619cc2406499d8e7c9cc3398416182c9200d50c630f846d2813059c11a5397857a3e3a477c27311dd4cae39888c3069d4c9e0e193629cc3398415e8e6aa63b00540138194a5cb1274262523f88a61312140c29528ad001ea7b80070502126c694503388f643a2715c5030a990a06a7b8d290866001c24c90330502127496f8e2aa35f15b43ce915f8f0e505a8a3d35f22571c0c342481190221ff2819c007093231e468b828109923e8c7c683db05823ed43d88fac8503001c24e8499096e31e481982b1271e4b7c3658280a067001c24c8d17000e31e425b8fa1052a33727ddc0f1264d3ee614a8fa0800f001ca454f9186be1fca499c5e50b81001e2199165000d0fce1c183fe800f53dc00383f3086624cc1f98f91085253ea499ccc718ca30cc0788483023e36c49958daf1da20e0c213846516ca46bc4994f91a9ee3e4466383f3000e3ee421490df1a053ee6a7b8f9118c93e6e3208f93a2da01d48654f9188660fca77fc4830316037c11e4efd81463be4021823c9df301040514e2b85260ac49c786cb19ba31e4a468e2b1dea0b2c77c4e31a9aa01bc0eb4e2fa302473c18f4e2d8a0236f252dc295082e41121f9d4f7000e0fcc24184c1198e296c08f8c651b623e8c6d78e2d0706119471784030daa459c03b93bb1da203c46194e2f9f4638b41c1807b22ce1b2c7d682c705963dd4726828320665362716c29305624b9436582cb1f590fce24184c1198e120c2608a5b023e319486f8db11f4636bc7c68d03057e0e0c1ff8e4d00de53640dc9478800f001c1f994f7086610a46328cc70526047c157938f00f6095c61980f11aee540c910931c9c53537473b43f3800e10a41f94dbd8c7a15221f9c3f3000e53dc2198cc71a060a5408f8377086a2d940448e4b1c5230cc6de80f11d9d38a67748f2100de0044a7281dc9b7b01b408e800f11f13616315912a87e7001ca7b843318c906d67148e2d058e38ba003cd852916001c1f98c7906d2120c2628383090652440da84030daa1e7c3d8916700e21edca498dbd1a9106d61c1826d0906047c03d91611296459c0da8e312a0e47fc1418301061a48fc2328efd1b9e372c6e98737286138c633b838303723bfc71891fe9dff120c10183c51c630a0c1858301228d06d603d894b22c606d48af84650c1615226c2c00707e631e408f83831b0a5422712c6d5292d36161148383090606fc0e794d922c247fc18084651a9636d41658dca85033374a46828087e7001c1499397271e0abc03d83f31c620ac436592df090647fc18092df05621b2c8ff82af00f64e3c9cb82931dfe36145a58cbf0112105c7274d859a2e52347128d8528ad3bfe08f821307623374a468efdaa0635dc2324e31a96e318ca2b8ec51b0b0f7476e43f3a9f6001a140ce311dfe0b2c77e4007a9160a040038c79090613141c184010f4a0ffc24187b10f560fcc1e48d9d1b09198e0368663014523be0ae83c48cc7003c08e40078502001c63c8d17023e198c5a58c17011223b620b81a31e8e393c415d20b204d) (ReplayFast.packedGroup 6 0x55d2ad1c641044e440431688df21f243daad0c41b265a38329ebc37d091a54949eb83e6ab3f430ca92559d9eee5526aa490e8ab37034419052d58042006c08e432d888a0dec96a832c87d310441f455998e0a0c7297fc49325fd565e0b2847304425596ab283a2ab2b3834249837d1095564e23981652a763832ac8c19f035245b431f8d3aab1f1dcc2b7838cab1b0e2c20043a586fa0e92ac5c6010a9d15c62b88774ab131eccac453d986fa4f62ac4c7bf0ee94f6620693d8a61f1e0430e8169261d561e20883a2ab0b17ac41955838a0214b2ab1d0e921b60574ab1558182d22f8aabfd547221636e2abec41b25023832868d54b21a155ee2f287a50fb155e6aa588aeaaef10b42615337893a4cdaabac6690e6555ce1c48402aae3127423f84c6aadf123468b556d85e2227a48ac6c3122955ae010801301cd55a631a8d3aaacf224444f83e505a60a4c1a75565911a21caa6ed4dd19b90e561ca82f6a8c3455486288af0bee5182ab1c77721910a7e14f8846a5270124949554b88f6552aab0c0b519b5557e149832eaabb11141c882f6aab705840b58806aab312442575557863255563539550aaa71a841475551808a0a3a19ac08902ca20fa198c33508860cc2a4ac7a5038e5252aa7c7050a793bae1628eeaaa9b1c6c8ad554b908a431c874839f21b54cce3659332aa930e8486d554788e6187c0b682349c6338c488e53698c4205b49b4510988f6188442290c7221155160218192a473125491c51099a8644243f35543836e0e32363c6c70f5151e605f9479223955064228234aa7f0b24853553d80a63deaa9dc847111a0e8aa9cc3630936130aa9bd53719c210745ae5537882e103c5a85535816a14f2a99d53319c210646815533881e104c6745531883241d2a96c957101a3832a91c0110032028a9cbc78b0d0939ce310847b1ce6350a7e0d3971f8153de7ed8e53024a3b62a6bc1251c9952b617a8faea91711ac17c544588d60bf2a14d17f29d93f161e4804f078d03ee011801501cd001e07d9131000d3a2e314854091db17d429743f3a9da01141e24007a916511423e88ed084a03ec24f84c525ea0d8c1c180071f8a089c6cc92352a4653dc5bd942907e610043d287b30f560f246ce8c791a7e34d469d80890e16172c7455429844e047c15491451dfa373c6a5870b2851511623e88ed084a0e0c0038fc5030252b27e2c8ed01f6511497a48ed91da522a718d0fd1af523b62198c491c6254b4003811f20323e8c1bc80071c6254b480c8fa311da03ec192873520323f2c3a887570eb23f147de8fc31f821c243588823123224b43915019a9ae340c80c8b649c63312468b80072a5a03ec23e849b098223b41b18c7916f634fc0d1841701121c2c7a38e4f1f8650b4718552f8f7a47fa476c8ed192d51161b18007055923b608f8b41189e5114476552d9dca522ca9680fb000e44141b182acaa5b03ec24d948aaa571cb42a74e77858239daa91d5230f4554a631f85010236152aa93c2e5019e02caa92c48d09514f1e41693c6a85350a45bc54e38a02538a156c2ad1965538e31e94e2988306a40d18c40a7174e2c1a9513589ca44d2a91c6a30e3d0a1e0c58287079550263739408aa430b94059435184de09b41a854fba3da1f8a9a0d34107c953b61e2939b051953561c1878d0f0e478291ac7df2469534639787310d09533e99591e4a99b159c2ec94c78c5252f62728592a977073c0e480289cab395403d834ea8cb1254a3254b38c524322988c7dd26214cae024804b0795395699583549c97395472582bd1c913abe74f8ead1c460b0c75740fb81f6522a757ce9f1d5a388c74e8eaf292f00c4346827f229e246c70e54899df2010400b80e6a88b2d040448c4e81f710cc07d540da81a4f829d8c62d090a4ec29f6c56f0c2543de32090f729994f8623584aea5ab0a4c1ff487590a60a7e42081fc828b366424282270c5a3b9446f8d7127c2463207dc29f028a21d407d87f3093a1214260811f000e0dca8e8c26b04e20f1a07dc38f023e522407d516b894253b2773c78f23a1383e3c7862b1c1d276e9cd92d5078921d60a2829f090a001c77387f319663374736847910ea0e0c24c8969189234fc69a870b0c3a1f9c4a68955218221ec4ed94830eee52f243ac29f05aa39b42428479189234fc9f6870b10ea25349b687e7016a187494a8d349dcf0a7c0039497286632cca598cdd05aa0e0c23584af115e431c43b88ad21823b9c0789459288a45ac1254ee79b32121461d861d0c5a1f941218777016a3b9aa59d43308d612bc4568cdd05aa4fb462454979a5252263f68144a7370f1435583c8a7331904a67526f890a062ca5983caa033105c6324e25870649ba0a2c007028a047ca444e0f831e43224edc47901e20b54128824b1a7e17dc0cf870b07e61fa4149939b12990516264811f000e05141b947a3878e1a9ca084145853e1e8c4ed8b7b028a0a7c24292e5000e13145fe8c1708a61264a088c290cd20a5420b82b11f1d051614f8485098a337414f848525ca39b4a7b82d50f46276c5bd845309320f1c0a2827310a211e443b94a905ed27766c8853c93b7383c22993908f47525c3828007053e4e6466e8777090a4b94a7b82d516f61e8c4ed89dd08f218b4712895312aa239c43d82fd016a4a541228c3b02ba18749d38c412a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x90c1d7860508ca4404058943e98ab11bc9f14bf981ae00a25fbc385259917f6a0684410bfa4e5c24b8c548bfb2fd45fc85fd17ed50369f38bf517f250345fb52f78d4e4baa81ac38520693f067e08f76a54b05f4014528fa742049c72550599f523dd47d68f8d1f623a8482c8e4ca277003c006811ca0b3016ca0750258b9247e2755c21d043605d40f04ea9908a08da6e8c049283d37267f38e531d560b0c7cb4dbf9b9a37446df8dc91b5235246b2868700b60b0c9524e919d22409475481211ca1409609181251c453b5e89d824e9d233b5c74881271c4d3b4676894d71f510bfe31982ff049d1b0673586c0a01347fc1c7852f043a0144af291e513ce258c4d080bf1d5d3a0e947848306dd20167898fed100a3f3a733cd911df614ba72fce6720123a0c15e82c91cbd402673382cb0582397a741ce6305864022733ce671d060ae41628e5e9d07416415d8e829ccf409480782bf1ccd40f60c2817523c53a26744903d057a0b24738503d9cca0b0c8064e89a07a3a2415d90609fd7120c026805125ed3aae7558fe71fb63fac7cb8fe91ca61a1c02d92a4a62b123ca6e46c19f6a3e347d28ea11f5a1b04433504d93ce258c4f489ef2172268273ccfa9262a3932735ce79208a41341658e6a9cf357ac73e82c11cf157ae16182bf20d957960ba818524f5578e0e085e30b79577e15c8f7495972b2c91c8ad0ab3312141139403a202500c2325567a1ce12c2a8ec71b29d15376237951d29a551f6988914696b7036c5ad54198c9a44ec12845fd891e11ac16a93e10bfa45c29d7c49727cd17f645685fd113d4e5e3198491275d4e0e20f841515953cc67978e7b03e23cc2835c8ab0c9d3cbe8358e7903e63cba9bcc10b277d4d5e00c800d03350c9e24b8223064d4cc63c29396a25b03748ad48938942355a444c49118911fa624b8d5c852733f41498481050234fc5838d5518924c1c1118cdd092e4de43f48c7919ba345c1be8cb304ea11c416a93828fd303641b3823d225a115418c831f009e4cc2149ccfd0fd256646aa94dd18f22fc46248d172b5a103c444829311264c845bd489386fa068c44983e485270a4c14a8cdd09364d5a449c16508e651f44494889a64231e465982751a2e0df42078d55189256b45f884732b7650645bd849b021a05940d183a32ace2222acbc1971e1953763f495991aaa56ec1b3836129ba34fc63c8bf11966337468b847304ea0b541be93838e164e0aa0cd4dd283231e45f88cb316f6337468b827505aa0df4acb47e999fa56646aa95bb2bca102caf18e450992119c23f83611a7e2fc463c8cb319ba09d416a86210e1639b4a4195df10f60e4c4aa87e8abcf17bc89b821cabc7579420584992b3257c4af184c308fe579c20e95eb1681578e1b383612bce1074af18b1aabcf579c5ce55f198ee10745bc55ef84ea407aaf5c2752bd55796af295ed885a1322af5d01f2bd3364444191fb0a79579e2398c4f166a0594aee90e8abcb57942158fcaabcb56641b083671a7e337463c8bf119662dec239827502ca520ca2890e8abc72d045a595e184ea3ae616a8eb8ab330a04583546788f621148638d4328ce02d4acc55df88e61884385889f270625341ce87e89aab190424e8d54864f4304448889f04960c9c1f255dda21643baa96c6212a5a43baaedc1c305521012a9bd1fb25e608f2a0cd53718ba2cd42088c6298833104a0c50c588de43122a8c0330aa1576631582428f6f4b543db8684a8eb01ec15b42919b1e0a443538538a8433baca3a4c4198825082a99d53318c631742068c64abaf037c0bf823c9c7b1e040b68e3c9df701140514eeb803e006408e47b78f6e008c08e41b5836a0b2c7754ee39dc63bec16481b4abab151429246a98d521e4a9e3d3c71091574e13a8c64ab7b0abc96f807b042556ee1108223171956d60a78256ab230f6482a54818c5a05fcada537d88de10346dc90e7129d276e3c7931e866b114c4ed42ad8082084a140c2ad18920a04694849118f2001c67e841908d212a445690c1115e431c08f95d31b722fc469a833503064df4a3cc48729010cd66ee8c491a5212445bd8d5d2b7a34ea140c33521760a0219ac00719fa31e465982752b7652a4140cbf1055a312469f8c79000e33f4a3c8cb3066a10dc23f8c79000e33f49828e4519ba345c078840f05010cd60038cfd18f234fc5f89479196611fc1568c4916f6107419a81a32626345aa3cc27528f10ab615690bb18f256445f895d3800e33f4694841908d21884258957f2b4222bc69a8b7b108a431c87495d1a1b6573e0ae8777257d564615690bb093a0ab423f84c508162fc40038cfd093a31e421b842d16f6345cac88334855b001c08f82ad26fb0de467e8c79196609d49be8d3e855b0ab408f816f22620dcaa3cc70b28f157361619054ab9701ec0aa55c9852a4b7c7d0558182ca5602ae3c40f28a9571631f9212ab8731dc13a8cb0ab83220c8fd8d8f1d1556fe13a8f8aab7b377c460537d8e164df2addceb323f63e2a447c88f05a621ec17c55b984ea3dd2abbc4992aed56de45693e0ab6b038411f55b383a635caad8c46f0fcd401e3ce856d0b751dc68f1900700511b4e3698770ab5f05a49d355ad892a345aad5c2d508e220c20b7c48102dd56a638d8e0a8fd311d43f455a78fc6569643b8831072e0be2abad10f0dfa) (ReplayFast.packedGroup 6 0x53b41e381791b224fea730d33f2776459a3c4c387232d096e379929b0eba0e3c297852d1b22458c735825b0f1239460c0821c8f131bcc9f784850d8254143c4425ba102422c73d908d202e412c34386b704b6208a2a3c641009a545c898836f009a44c46c9874d08521f3421a933f0a8d364e02695028f1319048658453256614b429794e50a0a36448da83cc8a8f14bc6c88e610f46420473d8ef7024a2b5227bc64f068345bc258404d809a1d2439687290e4a1d442a3834109ee39443c48d931a8a0a143db87dd0ad218a46d786129b271e243a487b52a1213bc3db8387239113de02687490ea20d0424186930e4a1ca42a2872d0e9a13dc6c98e511dd644ec717801d2a0a351414287b7070e0f2474481949ca301343a8874d06821d2439287290a8a120c349852d0a521ecc3df84d5069639449cc857123c5364e02683410e9253a2349c26b1b250d0602687490d2636641a047898f221e243db469389ee01343a8872d0e9a1d247ef86931fd13faea568f748d274f44a068ee51ae2047402a807500ee39ac6c88f751f463eb47d78f8d1e8a1a4c40c4fdf89ee01342a2874d0e92044408b8fdf1fd318643f687510e4a1514396874d0e9214b429484e70f661efc26a94cf0a7e180ca0b9197236e3f86735904c9fbf4ec4a06852d09aa1efca6b4e898bea14b2728c52909aa139c34243418c525424278834089ef01343a885450e9a1d243da87cd12923eac7d68faf1f6a3e9c6e986870b4613da026ce510e36495c0264e8388fa470a728c04d0f1e39446cc94cf22f539e6242929497ef15ac5fb4e51809a1f34712c7cb1065374e7268fad05863e3236cc5030db1372e1148e249b8f120c6e394a3078d15ce74485729b8f038c1a5853c9b8350fc2594dbf88da08da6c9c26f06352e667ef8fdd1f2a3f8472886870d621b748d589ba96c715bc81a4b61a71e218c44c4ac18d3a1a841e34aad8c32150a4b2cbe70b9e2c7a4afc95112461864a6e848f169a173c66949519fce394c7f48f7f0cba1a1c12d492392462d842e68d1a9247173c2e48b628e271c4c24694dc8e274c5466045739fce394c7f48f97292e3dfa12dc0311dd90136026865b298a1bcc2fa87cd0f7e096c749875706be14fc2a4830b0c820f2c77592628a8711bc8b8434b80a63faa12dc04d0de614a426a94c50f7e1f342e387ed0cb603a46c883cb00a2096c3ab836f0232044ca6b8341a3ca14fa12dc75d0a6e15243208e7923fe2af45668acf0c3a4e5a058cc59275e3002026c4d70a8601e4281834b0eae01341a080b106be15cc2fa85110f9a1ecc3df825b14ca14f212dc4830222528ca4883c9032a15c412d4573869602c41af916309060d0402687ed0eb21d5c28180790a86135c29787130ae64b547418a652302510c142853f0e06451c30187872622505c8df84a48ae71d6424182290222528ca488923078e397c1e287870f56096c86b821b207a15cc4f68db51b560f6c6ec425b84b6065422a8025228d248ea4884830eb21d5c135830b060245448a38787079205d4a278dc90f472cdc2e78c6e8e270d7c24187ed086a10a43da87c10e264b54741918128861294142947c8e27120c114811129461c4c1e6825b032a054c22a84590c2614d4a25471384d60a1418091510ae2451a058c341009a0d2c3ab91e50162144429e40b189ae01e41a0834b0fda0dbc08994a3009a046c3ab82e7067a479430c87590a02140c39a838f0a5e37246c88eaf0e26513c80486c124f602c423384e70d0a1e1c2b883cb237e057435282351086314486080bf15960ce2352cb0d0b9e2e62058c36f067a479439a838f1d5e044ca5180b128521a92389cd91086a1ed43e0853f09ce180ca0b86850d824a3c4af85cf12c91b064bc85cf13e11a966c98dd31b96352c6e08da700b2503a1a0c34b0eae0d0428887cd0f7e4cac29e434186961d649e64339952e173c560421f9606173455440b182260d041af8339067a47946df9402809b0d2c3ac87570a0601e426b84850fda013410f86a50a5e1ecc3df94d7016202b408881130e06090c741836f0c060a14a0b87b68d4b1fb424287590eae1a94089835f067a528c6c894ed1cbe27fca1f421f8eb2135c03c8501009a1fb43ab84290f6a1f344a1852f0d4a046c089834106be0ce410f8d912b32371c6e58da71b26352c6d58dd90592016449146a5a9d20dba026c4850316013411e852f00961f343df83ca809b12140c5804d04790d2e28086c106961fb42fa86f3086a1864297875d0d4a507c7498537051a086c73c871323fe2af45648acd155a2b3c568847720491c4e26b811b02224a848b18e5f12c515ce9508255220114ce1c2857286971b0428184d70de61d74a0f834b0a5e1f343d987bf0e2614cc224848312a2479482c83cb128645fc201471384e25792299c7a3078e0f24a48871304d606542b8868486971bcc3ae8daf0a06150c26b86a50a663a4c3888537051a4164136916312860d2c93d93df0da60e0c21494d50ae1507e28184d70026507c28887cd0f661efc995853b27be180ca0b55e5870e4f7aa0fc6f3279915ce22f83870ae51b0603c84d70e6a4ec4a0f85110a2e1f343d987bf29ae02b408991630d81535e24294a307920f1c135943ea83f1214379875d0a5e14cc29b8242a81b18b429c52cd890a089c03c84d7047a)) (q (ReplayFast.packedGroup 6 0x1904085854e93eb11e43f245fd8fda2b3c3a9804d13ea043408585c70e0a03a40a180b503b247fc30c85fc959f1f243ae43af88ee08da159c1c724a508ce1d782330e9a0acc2a2852c92bf050c026493f8c6630021d7c7cd056608cc4a4804d0ea21cb43a68e6b021603a42e3861901610ace119875113e908ce026843512be1d5c3ac836506d608cc083810102660ebc10e818502ea0acc49f853d09aa27fc014493f843a05d40c2893e875f01344af82330266042c074836b06ca1d643ab84350b8e186429f853d0cb636448b18e5f016108ce026895f06d60d943ac8757086a1cd41c7854d2b161fdc26b91630466353c29f85391de2035c0658d91043a086c72f817500fa00a41d7857284670134ac590e512be0d942a6916306d61d643ab84350fda171c3df86190a9e14fc29c862f0c8202d46c883cb1cbe05743258903108a08cc5ef8b7f159711bc8fc495f92be1bcc749495f8de61fb4026875d13ea257c0a18a998a6e14ba4afc107021a042c0748705086a1efc0a180b503b218644af83cb1cf639ac1038b6093eb0504026495f8b8e17f24a8c435299124fe72f9229043a397c0c293fc900b4a0411b421f82ea2d8a057c6330c623112026c04d015e087c3a887570a9a562c288853884b71864325421f815e013410f874904b612143df87cd23a218b4a0693c909ce14448cb91692011096e10f80af04b6013476886c90e92171c30c864b100a240a489c8451b01201655d88451a8602d429f853d0a2223c2369c0f1275d1b263198ac6878718cc8cf421f815e01343df87cd0786087c1138d9924de35c42a684d70a0a535a10fc0af0f661efc10f804d0a9a562c3fb875d282e1c6c26b85030a224f7cab5853a8d4b12446ae457180f647721e1c5f5015d0d2e6c18d4308b642fa181c49123390a160789462843f1f24057c7ed043e02bc0268735071e0a143a887570eb20d7c2a6958b22c60d2c86c821d043601f4a27830309ae140429f80d11ba20ebe4fa85c913e10d2e057828506be1d4402687590eae087c39a838f0a9a458c181944f09ae1404282852f100a3a4418584e5071e257c3bb80d11b8d0c0e6e4830b0ae50a1610f80af009a0c0c3a48285043a086c0c281751226120c34984d700fa471c01480d1063d0a1610f80af06061d343a4804d1da23eac48984830d261cb426b91632a0a39ac6a28805050a46bc8cb4303815e013474984830ea60f0c3fb869309ae1b2437687b10f7a3fa210fc43504b602bc1a5836906be01343a8958b0ae20c0c2a691630eb21d5c2058735085212941d787510a9a1d64280852f043e1534280835f22c60da474880b506161b4c272861912461a9423784b121fa08da369c6d327410ebe1c78dc5244215ca181c483044e090c8c68303075e10a425284648ae3182c2a7434b809a244c21a87ed009a24fc12d8ed1015e120c3a486930e5a1f2c26b85010a0a14bc3e084290f6a0d2c8b184a51f5620148c98daf050a0eb48cb93110ae2471a49fc7cb1d2602ba489c52d07871d342a643b79206193219cc63d0b7902be3f683b7067208740c0825b015e1d44392872d0de6086c29693ef0a5e14042828eab09ce186448987d70f0e0f0ca8291b71cbe4132489c3fd1fc246fa057c04d0de60edc19c825b0436153403e84d70fee562c10e8181030a38ac29785011d56244c3ab84e70a7e039c01080af0e061a148df915e92271d74768891304d624fa489d3df1afa457a360ced70c9914d61388534876f0ce402686c10e9a1d447688735298a14042828913076d24fe8ff89628d831b043c7804d0fee562ca5e49139cce47fc40246c18d8201342a684d72b160ce439a8e2b0de614bc2808505076e13a427389130eae14fc073801f004202bc0ca87030d0a1e1c73383ca92273b4410f480595a2173454c43b7a9ee394c7df8fdb1fce0b2c1db865c8d83013419c958b090a090c8c682270a9a135c39a838f0de614bc2828537122647fc4a88d710d82370229ac45b070e44aa19cce25086a1f2c3da84290f82013439a83390e921cb43a8933f0f123b446e98acf0b9e2a6219cc25b0fda10d43e587b508521f04205804d0a6a1d5c1b7832505ce0ce23c4c38f0ae63fb47f783b91b221d9440243398a9a250c26b8735071e38ac28085051cce15cc5cc8923096222b486083390a9e1abc30494170da61b04342433986722b2c3288e4b03da463a369ce4b024a3b6a29ac54d12863b446e98ad484b714d42f585351b261d443a4825b0c8201343e687bf0f6617d42a58d4505060a14241869309ae14143699197076215c40ca8029238e033418f46d389061a4c6a283c9050a1e2229ac04d04b6364c3a884830e921a4c392874d0c8208a4a62852f0a0214149f79505069624fc3eb8d45050a465c3698387079214d418f84552b6a471a49fc75109061d2434995050f6a10d41a584e7232e4acc9cc8571127d40261c395889fd3505c7efc68505c6451a12dc25b159b17ac379883284b71904026825b0e92153a12dc04d0c822b3412d4ef788ee08d2566d5170a8f44c41b7425b8fda151c320804d0de61d7494d87291cc239ac12d8619209a3bdc2fa90cb1da23e8c2508a9927062b3277bc6f30c8214bc9f78d912a0a432c73dc45308920f1a12dc6f30a8e1904026848504b61efc2fa85e121964acc93784530942) (q (ReplayFast.packedGroup 6 0x240c2f08988950b11f4263455f931a188426a855f15262a146b885c71312176453b4a8594da29be31492c88abf26342e3847b0c4208bc33e86770cde009c00a868109aa15d4abf9371120629bc2f085f5131206544b5898f023e4cec0b3884d12b2504c3829039150e1c2c2af803f051a3c224c4c9890c9529be2f8898d89ae135429286f3131a135426b8527003a005453780a3150a2a4e31292c8950b19f433b866f0d022a144c7867d0cee19bc34084d5127229b46c0884d12b2504c877870520722a1a537c4d509ae263429380a1259218944b5957f127229b24b5c96b000e28da4c6c4d5131a35c49cc498d8c5e136426b89890b7613542928527131a25c40508fe90f4a280c4cd841714a5263626b84d50a4a154c54949898c622a0a4b3c98914d229ec2e7855312ce26324c4c5c90b9a29bc4c4855312cf02844b353998c42192c49c84d509ae14942938a9314ee154c2e789710142266a549c6f31525351e26a8d46a707442ca095371908a431c819857d21b54d963bb815d28bd4b2626a93c90a761c14847c0b51ecf526ca0945798aee15e4a2f493989aa136431485932a1214ec3bb8705016a39ca3c1c57d09c516a684785a91ecd0fbe1de92c887db0fbc1f646ff8dfa1bfc1aa46659236249c49c870f0cca1e0a995c057024a023298ac05926294c7e34686dea62b00c40f582c5011d4b162409370a53711e438586190fcd1a4634892c49e934a6c7a485a71fad4a6e2d285a31e9d3eb67d682c71f45420e84182c720d148b69168de4a31311ec87d9412a06b4a6c81a8db08dcb1b94894891b10454086037902090370b0c02d881aa223246c89491888b87170c888918290db018c091886ca613018c4a2400192362464894919500014b8e379930ca5c336ac1608db4a5b707bc79252cd80ba00bc0f8808ea54b48b46cf529faa46066293cc04f24f14a6e302853b03b214e294ac1370a7d40d63028249206a14fa947c6f70e6e1c3a941d25b011d49f63e68762a4df492493e5263a53e402291dc05327e548a601681270119480e3d085baa3cb17842dd46e58d1e15dc26e455f8d221b942af51d18fda10cca9c51c9890208f23cdc5a30d7e1e6a8e1c3b125c546ee03385a909fd000634884fb0002138240dc6b7103546d672582c905863dca6bfc0431afd0c9e248846906fa12a419388ac853f059c14f933aa3571894901519d88fe0da4263443f891e12bc21f8332a28f154c0789146a31f1c6c3af5181892218cc8b9515f88f21c2c1dd51478c661864a0c512b8c660eea874c8af116a211486388ab21b3067486d50bf82ce40cc8928eae90c30ae4430485d90ba4972846d50d057e0ae4734505993da27bc20689eaa09b00c4a0d50358616364280bc30b2685402636191ba9fd31ec43dc8fca9fc33ddc7c782bb1c9d3b8e17a8e569db718743c094dc9daf11bca3d4ed1a87642d2757c5c91ad13aae422903299f7570c67d4ea982ba1662733c4812bb1389697284c908fe0dca6f9c6290b25374603891668c93185c31893a7250619226e4c499085a13026cbc4690e16365a6e3c1a3092a0bfa6e2c6210c8e448c86d4dc1886e1fb4a8f4d93801e003404f95e69ae3240c6a3c845218e350ca0980b52a9d2e668199237049d2d8e70692371ab92d861c18427263d2b46237870b268a4f8252bd5e904ea3df24afcdb90f024d92252c473046908ce03b9160836b06d477140b185120a2c006866911850136119804d0162257c25f83650ea210a406d84850276090c085865b094a4b324ebc8b70961257e026823301b6257a4eac62b2475261616489d492ef089c6b84969892a4c2248bc48125c9237624289688d2f00ec34b478988e64f3a397c1132a410b9e39782e68e270b0c96d46f585864b8227ec06909f91b6626694048d5f0d446a3432380ea0c8a2fec4cd122d0eee30c83ba8a6b1214a1f94a3079908ce1198b61009908ce0588429009a17f41b287590eae1d443f680b1081608cc08f8735071e1f043da87cd29be1e24074810b020e04040998dc90a7e14f430186150c5213546c894171d5e560c36c86af09d202bc0ed89230a6a11bc54c84b11c321c4c8b988ad115e1a3c2ac90c1108a2374128892712ee1a1401486f502b61c3c0ae82f521d23e047248f7305862d8a4bbc9d70b9a25da3c4c04d0bfa1d441b294df01621fb411987cd0f6a1f043ac875708161cd42a6958b0fee135c09d80b50f12032c29c8ef10c321414272898515322e624c2c92315a2295c2e689848bfb01343d185fc973325944028d210b9e2da2402c46d100917f602687ed028602d40588141021a10a43e5938f173207648c985fc973302c402687ed02820434214938f094a1f2c0838143016a1d7415385fd23260ed45cc4d4588ee3aa44284b99875a364402593e508ca181429c4b63961a17345cd40b1809a02c45b0c36b01ba050a3d1c10b028115ce51493af13c902c62b987510e5a1d34026814101d2042c2a289491cd6186405885c70a5917f66338c591742350c87e91548ae717f4026857302661d643ab82330a7e14f4272865b0a2236446f98dc923fe1e8a2b9c04d0a9a17f41b291632b161d643ab82330e6a0e3ca27853909ca14446c887a30ae52b463c784eb254a165a54cc48f091a33022fec04d028617f4568875315312b46379875c959f) (ReplayFast.packedGroup 6 0x1a0621288988cfb38a415d82c920c9157e2af8f8a8cdf0b2c1638e6889b3256c7e382b924d90c5e3f686f30fb104763e4900481f742347e54027a6364a6a011c4d709aa008c01380a10bea149a013d1a30ae6135426b802701f6368a013c0230cde1a0426a84d90c5a27548728a1a804719f433784d5062e3c1c18b802309aa009c4d3862d023a14ea18bc02326e6009c4d340238ae6135c26a80231b45047626b801d09aa1bcc77c8528804748144ba857309ae196c26a85390e0a15349428e2d15262a3c00e80150046039c08e848109363e743a985c70c3211e418b898892eb135c2b9854d01d238b494284d5016a2a4c5479373026214a44ba86f314f6277c4e18e110c3635124bac02712e9481639a8f9d8cfa19bc26a8f9d0ae6135c32d51a38cfa19bc26a8f06a303126c1b184c08ea74c343a98755098d3f362318fcc8caf1fac32b45738ae645be5498a8ea21b18742b1816912bd3f1e82282bd20d928a62f9918694371e4c6e04a0b8fda4b124f2c1091ac527262159164919711f4465457389aa15cca0689a2933f04244cf497188fe4cda2b9ca0b004e3f1c3a384d709aa272451789710c32149439685c713ca15ca505cfc70e0a1c6c01389c90e921d2c0b78a1b0c32282c3f34a1b89aa3f1c382871b004e2724316853b016a1d243a5816f12aa21ec50d8a63221a52945144a0b88de11e450550fb908a0eba861c49127c13fb624784ae9f3b1c7c29c4f079f3a3c1a7f0c845285d3f1e33e866f09aa268ca068fc70e3d3f3681a831a9f8f135431680e50a753ece24093890f964c1a7d4c35b1f993e7638f940c9e0f19f433784d501f61c7c29e4e51890213026a9c1f11e0d2d8e051852695071034234959f247129de35290c327c529b631885cd22e129a630c8dc694a706c47a84a4d8c3611b48c04a49a2de12b2522c2bb1ef928fe8928788946f125c5b149118f1e17bc4884a3384ea404a474d54711d2160a517c4d50c5a036c29d4a1586da4c5a4fdc0db1cf1232e21288ca92d711f44b549f78c5a4e724f9c15d02bd0ace2fa82b2937f11bc9a449bd88ea43ec6dc49b9a1ce36e24d9c63f2bc526be050821c92d70e0c21283c892c30e0c212849907fd1d0e24e93808cef4494327455f9cba0aec7d042b38abe298c3a1838f230e19dc337801d002a1a0426a84d9086e0a3c15989fb004e26fc4ea8a6d0f261e047e38f87057209d47d98f9d142a0d6c8b342b3934619bc00a8743071e0a3c21b84d70d02135426c89d50f2625845018a770f0217247e38a83081e0acc52949619fda3efc1ce8f7e8e87157c01389b325c6009c21b896b1372009c4e184d709aa149c29280a112c2154c3a189af1f5126e6971867d0cde13544dc496ba30e28dc4b589be93734b3ca0649b59d963f824d9d1a3145e43944da49af8cfa19bc26a85390c2b14ec189871e8abf157c51f86151347009c4e449679206431c6dc46158c2a268c30c937109aa13644ea89ab13ee27cc3188db92246259a4d5c4190961268e8c38a8e8c2b157c8c384d509b222bc8638615134628dc4ea8db914d9268e30a88b5115622bc863855f26e2136430c94d30eee48144b3863114d236e4519496789ae1354325864d12ce149a30ac8b5115622bc863855f26e2009c8c384d709aa13644df89af137a18646dc863129a626e432687770b26185429286f31385157e9b88027230e13544d989bf137a1864318855f115e22d486388ab29a6192c3bb85c9122226e22afc9b3004e268c237855f082654924b3c4d709aa26ac4b349b3886a13646a9896b13661ddc00a93a50cde523c146496b871e461c728896a93674dc4237861929a6255c4ac88ab116e157ca92841313ee27cc31885c90c95157e21a89b3094e009c4e48383002a089c242818129da0f1481a90ed0abe28a24d9d371004e461c337801509aa136452689b3149218644ea81810c6229142e4864b1206431ca69877726394dc626b82b314a6135c159846f004e19bc00a84d509b24e0c30c89c913aa280c53b84132a4a22bc86394d31b721ddc51f843526e14e0e2378027230e135426c89bf13aa4ffc5369525115e431c6dc8a3712d610d4728c0a11ca14dc60c0931da74a51e414651a38c5a468a8c3c625230d446e1ad911aa59f42ec38f51d18f261f6a4f2c9e501e228a283ccf491e9516a62d49078a377127496751a3804e26d28a3c4311d053f3624d91a29e730db49914f118c0212ca6a3c6bf23751b0631984950d8126ae3798524933f128c86547438db6020c26b865b11e21c84074899f0e8625824cfc1351f51185630a860109ae13542a9852712c218a42a580a11a8e04344dc80e912ea267c4d585cf275d2a4e31285f1230d29be31c8612931f4e0c819498d84ce09a44184939892e451a2bcc47d23a1157e8aa8a62804f157c4c6893914de2a4c536957f0af225ac7888a6d045e135c013801509aa149c050898f032a059c79c4f1194de24e4549855f045e3f3478885f526393f3653681670bea263a6b8c36125e92a1e23e8383084a360a49cc98d0abe2a1c32785c70af224e453b4a8789aa35c253cc80d02ba40ca4c6c55f09aa3f322afc47b0c4226342af8a870b8e17842f885f50bd629e44c78a6d0ac64dc26a3c4d70c82351a9b8d33b02ce4b2642388e70b01351e085854a950f26342e386211a8e)))) (q (q (ReplayFast.packedGroup 6 0x3a840428379054a1bcc7564da7823e004c01080e7085a369c11d84851dc627ac7d28279085e27ac08f8013003609ac0518f0b1cb21f0472e4f0b92f2047c13683d1010a3e9c7f381f31e163c3415283790de63c527f3cfab1f2e0de415286f31fcd3e9e13587c70f9a47f27d2c9eb023e004c00d826b1e1210bc05189791c9205a40f989f10bd63dfa771c11f085a006c13583d11f4a0de477193a11f4e39229d0c26b04da3dcc1618f810eb23e2a771c11f085a0f447d2837904da4e8477182bb1f321d647d053a184da006c13586db236a3e9e21788fa9dc7047c009801b085e50fa6d3c11f00260084073842d0c5a089c33c867104da006c341827104d60f4425989ff1f4a0dbc24f88291b4e36ac15d8d4b041a23ea244c48913fd264e3858992948b0bd47ba4489a896047c1e88fa7142e19fc338826d04d612247bb8fc105ea3f0c3aa871e891302fc05a811f2742109c215836f06f2127c2448ee3024e09b41358a451f29122608f826f04e209ac1068f5b091226b413a94151b4e1192a0ad41527a112267ad8488a743047c009801b01464e8424c84b9285e02246a58d49220150be05a911f285d4e8608f80130036028c136826b06f23b8c09386f327413b8e136826b1c9639243aa8ee2a8f712e4880543f814650fc72e4fa79f463e961368f8d04d63dd413691930026006c15d8e4d1e42148c051851b0a423d147d5820d1f4e3e9403285a51e1a1a642fe544ba8c6510e135826d1d9602d4a25826b04da3b2c05a82b9058e510c7cc546384da09acaef8f8ca8973dcc1608f812887146c290853d0eaa18546d1543f84da09ac7268e4b0eb20de2a1dc9e7017e2682a17c973017e25f21f4c37d07d10d5624f82df06aa089c243846507120e2c4d180cd01be00a29d9c07500fa23c2096c12d276619321a8c35506a2043a507c38329321f7481a8fcd141e0f1aa14c63d0a02152aa0fc38326c5506e30e88a2a16318ec8585419892250dc14251038946440aa0bc1a50b9a0bfaa06c10b25655016251810904ad500e85d951aa7ff17343254f938bc2481a6c5d0cb1f26362a9fec63127054d2600f801926914fee2e68d68a7eb02fca4693b8a68b11bc9a284aea74f185c4048db887e34e9c1f88d5c8673140419c49a385be268a9f9c2df145e0d744d1c34f21fe268c18c53f1886a085a9f7c845218e558a755c15d1d55164e2cb93f50b254f968608650a1e711a4310957c90eb124443a824e91d32114863903321e61f92438c61f02da23a21f8c8e710a50c561f892de860f0c1c18a846490af48c44388de08663215c19843dd87ba0f648294f5f9ed60f6c7af46158a421b1434d851b0c290c46188871e8c2b1bf43998615068a23c29efc09f013200a29e7d169240d138e35a868b0db900e601c84e2a52f0b0494b53cb815a012400a53c9a1964ebe2248242a3c319cc21483830cea19a48f052f79b224bdc29e4e8b8796364474553a5a65a4eaa3b6c6fd0d9e1a122c4c76d0b121e4a37ccfe31dba049472d40ab84464304453889f04a202ac37c888505b94e7629e8d8f1ef94e662379558a707185c3254941a06625046a1538189d2038429d52a78be24a9a9b8cd43282602d49afc7051bcd16ae2b186310b554d4622f8451206a0f143c9534f8372070c5b150cd8da20cfc1f682b0802b00548664d93802a364a9a4c01529ad14d600a85349fbf00547ef5331802a528a81ec01520794c7600a943ea6370054998530d802a52ea3b8c0150ee14a8600a92a0a60f0054a6a52fb802a53420a2c01502894b8e00a9486a32f00548cb52cf802a530a93dc01524f5478e00a91e2821f00540874829802a20a2230c01508c14a1e00a94ca9b1700546c546af802a1aba6bec0151af9283e00a8a0ea4db00549af51e1802a4782393c0150e4d46fe00a91bea44700549e55137802a44da904c01527bd481600a934e9d2b005474a4323802a0c8a8e3c015238d46de00a91b68d0b00543424029802a00a2776c6b700b61a341628031240a49fc904808f08223bb496c52098d1a488a902c6b70d1a0b1494346f580b61bd47bd455d8aba4c228d3c125234d46b62149156a017013c80551a380f609541fd9140a2df019c81b51138ac6257e30e895ea1f3218c20182aea11b44a46f2504d881a549248ac1f712293f1e36594fc9f3b00dc8d692289ef7016c8264df180e219a48b347498e9255d26f1d0351b4d354681a8df11bc60aec6a8415382a643e422484b29e0f1244236861b287608da734c41b14ed384e2a991729aff014c6c890411ef535160538e1297f309d417d4b63802a032c5fc4b31802a034c8894a039e8e393c0f28f0e93bf00546bf8029018e064a2b9c9230ae5268e00a86a727e1266e00892088ed71dacac645739a3a348c2e58b6489af32a42e78b4489ab109c8a942b388d24d4200ac2b30029008e16f89de803b04249e04015a2de008c2e389a309ae007400a84d516c513de2a984f68047008c4cd86190ae6243445b84b1083e280a547c795127515ce2b984d70c9618bc2a44a7b8aa6193a531cb31120528be16f835d06a9286e234841b0959277e25192fa938718fc4cf40238046298a4d1ca2f1345154616285508047268c85d80228d0312643404425884a455a4d3c49d233926261b4932092eb036418c495b83461b023a9c4772675) (q (ReplayFast.packedGroup 6 0x943418a210946127c0f087a91ea240141f18a4713a206942d389810bea3fc2510cf3f13d1287e50f89cf003600940f08a5314413cfe1358f8b04da3e841a1848b05723f947db873906e2462485d89c486870d0c7ff8343142212dc7d843439e7e28441a14f3f8cfe19e48e643439f6e19fc33c83429e6f46d40eb4f2788da12443198a4d095e048ca1a4f1589360d6c8da4dab88da3b42520c4691c2526c64d880bf141128b65208a2d082628aa6d4c501279d35362478a248b5f161c2d74d41896a3b4a533c42f2929290e2e482fe94232a4c3f94a0d84da09ac72587cb13690e8623d86191da20e84a6e49f184da09bc1388da91f4236ac96849d388f612bc45a88ab0c3253743bb8ed102ba28446b48eaf0b8e438450649b793ce11ec30c826f04d611fc4f4835b06321a4c05a87051a81265e0b2841d107d199e3bf877b0ccd12ee23d84130959074e4e2861b1476568413681d309763b1c4cb44bb885e265a0e9c1d3138a28ec0548a9308da3c544cb85ef085e12ec256841913fd12ee4f080af1e2a11b413588ad115e430442290c71d3a094485a9549033e03a40ae8fa483a728ec4e284bb03a6265c3c48a7f130f21144aec90327f502a633886830f26271479380a91475204623684910c66098687484ae81530094009819b2afe098413580a923f912ee1368271085e3532130c61b0976261c85a8ead108a1244246890313a6290c9fd81d314cd02a6abf80a913e21064787841904d63ddc20c83a12ace281a054d57f12ba186c236822104da0984135840b0f9610bc4f88a43091a54941be9189136e201445688af1166227c347877b108a431c43782f101521bec85a9549006a058414c93d727b20b3480780590d664d8214cc29505322042796c26d04d63e247258f7307c608247a04f278ce21a0c3c980250026066c54989c504da09ac51a8a6b0f0205b47938f2d1e7e27e420c82bd1e6e1f2c79d5073aace43ba755c62108da12bc75594dc9fd712445684f8384e209ac93243cd879a1f1c1e24eab8eee22bc75583ca9c63123471842ed844222b4457889f108a0bb41d746538fd6194a711c26d04d6388c8c98f5f8f963eda771c46f248e1f92753c5c922e139ce7b683e3214139665228ea095173b8c220930e94730df49874a318c6645e2503c61929a526dea8c84ac935b11b49409430853f068c14f49939f4e22ba4bfc26d04de128c7f549798b9e4e0a4b9c61929b924be33f867127ed12ee25d8973130d12ee4d689b71461075e25d849d093225e4224827104d610cc1e383c503ae24bc13683dd0f5613220ebc15d0eee10cc00d802503ae25fc0c093210f7a517c75343dd93260f747af8f6287bb0f8c1ee9044932741cc1ee8f6a92ff006c012820303ad24be25d8979093227b4224826d04e209ac21983c7125e13624bcc9790976126c24c848b12fe264c11186331476285c5278a2508ea0b541be883110a24c848bc8996938318cc1424993897612744f0497f897612744f08a1712f228ec11187ed0976126c24c848b08f2293c5488a2506fa4a6c4bec2d5234125e65498a8a897736c425d48018866130225dc26d04d639cc96a89c1100225f423e8481097625fc3e2919312f125fe136826b12f2464c51c87cf0de6148478689931cb216644d689b6897727044be84bb264125f6137827112fd20064e0826f003600941388a0708624bd423e897d1412119411489cd03ae2002503c9c104de09c4503897e9473004c012820d0325281e25d8481002600949908193140e3c6a4e0ca1725aa1304240847d1ce64aac26487ed04d609b426c87050026009401085210a7a039c050819313261c2c51c8f8313814aae73992ab09914b5696a8fb692f300940098193134225e44f552d59ce609bc138897f097609b413589b513ce4aae38587ed13f939ce6d78e7322013fae084834e9ce739cc135826d232619fc3388faf0de61c7a739c48108fa279c4f589a100260094739819312f325e47c1c1651e1939ce33f867104d610dc991871f1f863e0c7f5839d1ce54a5e21b80a28fe31fc48d551df8e16284a8dac26f04e211fc4bfcdaf08c925ce4bf816d12e526de0b289b69d9709b41358e4ba36a392c7cc82bb1f010e6e7c58fcb07363b2a8c2c845218e552cace4fe78e1627324d2c70b13490b7637d82dc9f4f211486393709f4b001410c4f1589222782785c37d26d1074e13682710942074c3d284089dc73a946dc4ecb873a517a4d6c16702d226b2520c40f08322902763c1c711e53ab6239957c9d4f09b41358e5f13413a964ac88b714353a8e00980211d8e039a210c39b230a07d42104e9d93c219445454e598e1628e26d3c8ad0bee4aaa503ca0712fa05944d24085810a285a244c39d28a5021604289fe87ff27a408f92d521a6272a042c0850912047c136801304e209ac010827901ce089c3168e231b4e126424092c307fe44048108ecb1b69388ea318fa29b4f004c01080e70c5a09b4138826b06de0de424f91df0802369c7bb8ecb252e3e0429087550a71369e1bc826d1b4e0ae416395129b4f09b41358fc10eb23f2a13cc26d04d63a7474f82b91d450216244826d04d6369c74e8e9f010a0af415d8ead1c46146c2908ea7245a3a92042c42904da12246d38e9f04d63a7408f801300360f444f58279085a10bc05189791c46) (ReplayFast.packedGroup 6 0x246448f892721aa465444d870f24864c2437d8ffd1dba25247cf82c12462108c1e9846f10ad1c8e8de8f9e83bb1a1c391408181023ed208ed20d1ff9020608e80810a42396a040cfef03ba3c6401781f301023b7404186f90dea218602b808b102a46548de920d1f3e489c7fe40819e323fbc0f9802f03ba3b7402b808301023d3c03e807b1fae3e7c37c91c481033c647f781f3005e07740cf80831fde20f42898080907b3b7402b808300fe3f5c7a488398df2497a187c0831fde3b7480b8eb10242144c2e08f4902762a920eecf19061e01d4036807900ee3d3c72d8fd71f3e079401781dd1f123ed408e8fef1bd620e48d29008861f0c3c08e8fee861f375c1878f890a263f5c79b8f9f1e32148472d802f03e63ed49248839a02e3ac402d808b024e3f8a187c30f1f3e206e9208fb48deb144c7eb430f832a3f8a0eec5211cb60aec018807500f23d3c7eb940b0a3a3fba0cacfb505e63fd42908e5b057600c402d8dd90a2614747eb8fef28163d3c37a8f1900a2053c0ee859d24c6402497883d111a2078c8a0881d04aa18fc91485bb1d62159c18795a3032907767da82f31fea148472d82bb0062144c7eb851d1fde502c7a786f51e32053c02d8dd71bb2206c40a9229011e3ac40f18da7061e47740ee84a12201206e1798ff50a261c4e7918fd68deb0bcc7fa85211cb60aec7f7805b24dd0bce37a8eb10a6e3fe439e82f31cb60af435b868d0dbe246479183e98a2a3f5a179c6f51d6214dc7fc873d057a1adc34680e91baa016c0188e1d1036246c48c8921229e4354203826304fe49fc04782f305de0df424988730e26225441c83e91fae07b43e1c5111fdd1bd60748dd50f86396c02d8127281e1bd23e1c2bd0d1a3ed409a80470a2a3f5c03490371ffa0d1428f88f91fde0af47eb80690d1a40dc7fe8fb50f863f2474d90048f870af435b88611e3a3c641018f4e8e473ac429b8ff88def49743e1900089c70b2c72d400192163ff43588fc9058e3e24a168ff90e6e1bdc28f85191fa23f5c00084e28def0b1c7c4942d1ff2242c7fe86e51b2220f4175891b124e3d02372cfef0db63f442928fe30dee3e7c35b82bd05823e247e4942d09963fe437290008def01cc345890b22c63ff4192873b0d620fbc36e8eb11236246447d9129125a48443918f190dee08347fc8fc903b20b1c7c445519f3a154475893cb1e3137ae03a80791e91369e0f981ed1e324f2c7a7479f8f3e0e2c2014a0f8ad224f24c3c25904ae18049d74623802200340ee435588f2559c3f3434f89224f846d38ad08157127c1ae93d305be0d3c1548deb06aa28bc50780ab25fa358c9e08c5f174231e463a8b370727261c3c440ab893e0d749e982df069e0aa48188deb1b5e119423f8c671802127c1ae93d305be0d3c1548deb06aa2e843108491093e0d749e982df069e0aa48188a2f141e317cabf8ead18de2cdca0085ef18ea02ac3118c78815718d42f78491093e0d749e982df069e0aa48188deb1b5e119423382eb064a402c0559353049d02ae31a86210922517c5cc82351086211442688af120625642568d6928260e4c2d080aa863b0c74850d53d0a79420e8418f7c9bd70d746f587df093e28bc16f834f0fba1c748db5059a61a35ca818c49f08960e241c5920527e5283e2418a0ea04311b48b8500f8eee2534a69500b88de50da7efc46d115a22bc86088450ca207a411a4f359e6a07947404a2188d2288240cc0651031276e21489da9f9b1f749a845ab8b9216aa183d035060d18563a586149f6318b49c04e6988d239a236bd0350dad3e9681a900a8e8711f43a14f73845253c23c1c03d0f053d06343928e945b28b482c4f3f86d6463a4c0c94913013cde81a92a29d8f40d4922434386d60d0a74ec42f1d8d398602190209bdf00449a4442589321092230c45508c137b681a90308d431a84aa84deb88a23f326a7d0351bd5294e81a8dec949340d46f7444188e2569214ec26505390cb6220832c948f08a487b46d9807a1b62510c40d27ad2876239954890330b0440c49db893e4c1a4c0c6d11cc114ce8cb8fde88bb1174299443d887a55724bad0352441244623c948290d310a49434645858a1912432d03524491e662f78d4e8ed310d44ed4463885e55ea230c46308c116e61c5877487c7159c2ec833887b718f4a9543d985be56a21cdc9511b2224421c8ca490c950d0e06e94c08657037418e4329890e25d213dc26d1f4209ac7c5832b1f6e3b7c1b58135026639747598fe50576016ca0789e71fee0bd43aa8ffa8297129c19287351bba377c33f867904de09c40a5846504f61ccc7ff431184de377c6ee827108ca09ac240847d1e6e26a450e84b9073509ee33f86710e6a3edc7f2873906223fea0a5ca5f04da3e841a183d906563b7c19483251bb6122c2378f3f22aa22b445790c1113e431c0a58f51049609544f0414b88de0d0c1368fa10d7a09ac7c5806507be052c93f886510d2453c46c83db200a291c1c888130cbe1d9ca5b827a87b71da43cc43d994be2604510834304da3e8435e826b1f160c9424f83db200a0f8c2dc8f51148e0f645274a4786863fa47fb873b1fc916e62ce85b91fb201a46f0886b119e13fa1f1c2bd05723fa47fb43db894611bc1368fa10916291c1ed83e3095a22b48608a931d39291e24f8a4e930309b47d086790036))) (q (ReplayFast.packedGroup 6 0x3f24365942b0126053c0168fd11fc600cc041826d09e601747ce85511d621be4024808d0a4e205c10388c682434c54162885c823b1f14800402f805e02063e59004805f020472d8fc91bae00bc7eb851700fe458c7f78fa501263e240168fd125ce029680080918f7a4012017c02d1fa2020472d80331f921b2c02e802f046650ac7a781eb107100be0408e5b00ba00b47e88dd7012201dc4a48fa51ffa3e2435d802f09fd02467e480811cb60244049cdd71bb20b147c48fb5009e40bcaa9833b076243aa048ce5b00ba00b47e880330df2496c046408184da01c40219161064a02040a78e610a3600a408f80ff1fae029476e8063249a13e2040cdd71bda3e247a7851b1fae019c0168fd109f200be84688c8805b00b472d802f0a423fd2017c02d1cb602440178fb50102024c7cf4081823a233c49080811f121a3415e92d8805f02047c480911fae00b472d8fe31f6a1a34017805100da0bcc09a8f9f01463984485820d1e9e3ff4000916e823b00b472d851f1fde02447eb86b5005e25ec9848f4f1dba398409a8fb4810302447eb86b5005a396c28f8fef01023d3c4bd88cf12423f8c4118ff904923ed2040c6ad005a396c0488fd70d6a00bc0288dd71bb2053c037820322a202940408f9f01460a3414792bb023e471c1d8846507f6468c96f8edd064a493a040c02d1cb600bc0a78203023a4004344806f01223f5c27e82c101023f2208ec5912291024601685151cb500b60488ff50dea00bc0488ff5023a3e249458fc91bae01440908f4f1d8e3e7c15f805b04ca14747f781f704d605746ea84cf032a3b749e580151d6202940168e050ff624549788817102a167c41090d524620f5c1e9814d1fc6049c06180c508ee0b542234195823a3e240488ff51bae00bc02881211e9e3b1c7cf86c325163f2415f8fb5202e3ac47f1802d234d048601780911fea14747f7811d1f124a2c7e481f70106375c0cf821b02423f5c4848f9f1f4a01dc1878fb4824302442898ff4823b02447fa86f5006202447fa851d1fde020c08e82bb058a3ed47cf8fc9248248bc76e8f4f0df207b441e8860823b02447fa851d1fde01742798031023a3d3c7a481ed2505047608e8f9f01223fd428e8fef0062020c917807b1f9207dc40d8edd0df221847da411d9fc600c40488ff50a3a3fbca0586c31e9e469c76e8075032902460488f9f023a3f5c041802f09ce3f8c0ee8f89024249e403b807b1f923b7437c8f4f26124694a0e41dd81223e7c08e8fd70d6a0b2401891a71dba01dc090409189ce024401781dd24f23e220eecfe303ba205486a89bb064a101c4908817229e024416186b7010600c4131931f05e63ed417587350e7a40147fc84bf0a6e04ec1ba41dd810607747c48f7b1fc60bcc37c41dd81220204017409185861adc0178fc91dda3ed47c4826b04aa0774758830b0752400434492cb103224647a791952796020c37c91bd01223f5c0fb87c284ab1adc0178815080e435449080f925963d3c800814f075242ec91d41dd80b60a8a08ec07f023904867da802f00a2375c09082cb05923f244328f88824304844a58ffc824304747eb805d1fc640dc92881dc823b375c7f1811d1ffa1ac439d8fb50dae3e241648031263e2484203932b1dba0cf48b1411d92963ed2040c6ad24f100be08e8fd7005e3f241f480811fea3c6428f8e5b05960174332411d8a220fa2017cfb501023fd401780538d6a19747eb402f87d23ed478c8dd71bb209547cf851f1cb60a940178f8900a61ab418486d710ca3d5c1468fd700ee01ec75883011dba3d3c866812103ca0472152c3e90a3e396c0408ff505920fa415287c720010a9678c8697229e246c0408ebf1fe90a8e9148fe284ab09547c482a31cb602047fa82bd1e3200ec1f485111fc63f5c17991a71db90a8e28f83e884ab0fa40408ff504aa0b0c15142559f6a014c356828d1bae0a3c4ba8f571d624aa480083e901023fd478c82550547147c72d42558d12016c01a86e1054a246449083d121aa101c151808f011a457419281e303ca047c76e8f4f04aa50821f4cfb501023fd478c8dd71fde0fa472d85b71fae10847e4865d0dba3e2402992a90dae40047cf8689058649d236ec0811fea3ed42db8fd70cba3fbc1f48e5b1e321a3416486dd24ea3e7a36ec0811fea0fa472d82c90d1a3ed42db8fd708423f2432e8f19005e449c03f8f4f1296458c02c8ffd067a3f8c37c91d68cbb1adc3588f9f1ffa01fc4a544218b6e3f5c0408ff51fde0fa472d8fb51e320b2c32e8f891dda3c742108f9f0d620f447fe833f225d19760408ff51fde0fa472d82cb0b6e3f5c7da8f191bae1b5c7cf86b71d6e101c490921b0cba3fe439a830d1fc61cec8ea8ffc8b6f3c641f48e5b01023fd402e85b71f920b2c332d1c1259916de0408ff50d6a3c647f783e91cb607cc0178fb51bae16dc7c4805325524004344857b241e3ca41618f4f1f3e01ec43245b783e626121f4cfef07d23e2428a8fd701023fd435a868d1f6a3c642db8fc90cca233c49086e10dba0af47cf890b1ffa1a1e39d8fe28ccb02047fa86b5008e3ed44bd8f4f1e4204d49848edc8b6f0b1c78e43e99fde0fa47da942d1ff21ab4023828f071e0a3417580811fea1a1c78c86b51fc61cf442b8fc9099640042bd86650b6d215e39e86b50d0e37540fa86dd1236) (q (ReplayFast.packedGroup 6 0x4740a691010fde37720a6c7ef1bbd0486123811d12de19fc33c86710d061edc09080f1025f35d46bb9100824309b4137826b062212fc0908a230c32154c319864d22be240c4838a05218e20b44f489b5010604bc05a83210e0a504c85d89a8824319fc33c87331bd1047634186710cfe127433c849b0f6e126425b896f04da293c4f08a2513fe03c414a8ef281f309b4009801b1bf6292415d92971ac102961368013045244043058dfb149245b415d8f211ac1024e15c8db28123294c70482b91bf1023624281811d464e1a040c63b0cad019e382853e80bb18649a2405b83de07ac72940598ace176c90992710b79014e6c8804f0b31012e280863d0e5a1522022c5670bb618f42859202807b3d7c6e9403988ae1164460403387f60fdc232402f84d600a417291c721e2459a016c14700be1fd2015c05f014e3d4a000c02f005a00ac7e88e5b00663fd4888802f005a3ed40298fd10002460c7fa40379e2245b2015cfb5000200b47e8802f1fea1a2c01b8ff91fc61cf401c86df1d86219c48d8919005600f401f8eb12252435478c8f89026e0c2c26e83a91e3e400473083b90aee3d3c7e48fef01f2083c7778f9e807300bc7fa86b70d6201747cf4037a85a3e2401b8ffd12163e7c01c802f1fea1adc0168fd1007e000402290010b863fbc28c8092808b1d2c0168fd100021a8c88782eb04f900de0168fd1285a3e2401f8001005e3fd434586b11d8600bc3438ff4800300bc7fa80451ff200047fe804b1cb61a1c01b404b80963e7c0178ff51bae376416582c91f6a3f240468f88806f01147fc804b1f3e00bc7fa802d1fa201c402c8f89058e3ed47e486e50a3208447eb8fe311f63ac401b886d11763b748ca833d128a0c540338f4e80b30114040404b805e3fd416182bd1cb601647c44001805e3fd47da80011f3e0b0c15e8e5b285a3e22000cfb5005e3fd46eb8dd9000202344858f890592396a022cfb5005a3f440178ff50d16012c7cf82c3057a0b0472d8f891f921b9402284cb0422146447c90011fae3f8c76e873d261221b44648eb122520c2c8fd878307723c62025c02d1fa200bc7fa868b0002012c0298f890592396c37280711216084447d8ffd1d621cdc1f7404b800200b47e8802f1fea1a2c6eb805b12963ff4358873710ca012c75883bd0d2100060178ff51f920004271405b805e3fd40168fd11bae376400b800d00ee01c403f8edd1cb63f5c1658fc90612024418583011d62433402d869081230c24144828d075a19a4335914505620ba41f6408d8d4e0c34a12828b001e00341da83ad056a451433982e907da0aba029c02f00a63fd2045c389272502067fc8059a85a3ed201cc02d1fa200bc7fa82bd1d7900be0178f9f00723e2402c8e5b005a3f4428d922d1fad016e1e78ffc8073016472d812100b2396c28d8fd725da09ac0178f9f005a3f442e380811e324a2c95b805b200216742e086950aee4024037814f1cc22324902912900710206048802d1fa202047e490010d2a44642ce808a8103016472d851b1fae00bc7cf802d1fa2132c040403980723ac2045c0591cb600bc7cf851b1fae00b47e8805b1e320244040d2a52001016e7e4802f1f3e016472d851b1fae1b0c97686a1090600b47e88dd9256e40042bb92db1e9e22f46ce92191b950166040802f1f3e00b47e8803300b221ac20388cf1c2a3fbc28b809280b300bc7cf802d1fa200cc02c88bb118a207470a8fef0a2e1c4a02cc02d1fa2016c7eb80591f12145c7f7923320024adc75a8f1880b701647c4826b005e3e7c15f805b005a3f4401988f71bc248c47a7832507a2022c468881d259a023c0468f1903c6047c027814f014a478ca1040a581061be2045c02f0e45016602c88172252022a049d1bd1fad022e0168de51fa101660178f9f005a3f4415f80331c2a3fbc28b8fd7005e3e7c42d86f6805f00bc7da40578bea0872017c02f1e3200b47e880931cb6047402c8fc90c8a3e24052803d2482405c76e8eb100ae029c04588172252208427080c30cc21b6208ec81b0df101660498e5b245e3d3c02c802d1fa202940178f19007a022c40b91291b3e0472052c0931cb600bc78c81f103ca3f249178f4e812701c48b0832501263ac440d8edd1fc6048c7da890b1ffa146c6a28fd6812700b47e88dd71bda3e2434c807122c21b2ca7e849f07a200bc78c8041012649044a4834702621abc28d80a31fae148c0dc8fef1e9e019c05240939dba024c0a6851b1fad05367a7805f005a3f446eb8ded1f121a6436594fd07a200bc78c84f3014a04862918fee814b3d242fe4093805a3f446eb8ded1f121a64038802f1e32146c7eb80a504163fbc0498224814b23ec7da4093917646547da923d00bb242c7fe402f8d9609b40168dd71bb200bc2ce805d1cb6148c03894fd0086146c7f79161093e3d240a782031cc236741fb80290646432c17286090c021194059823b13be0f048bf405d805a3f446eb8083006601747a7805901263e249458fa5256e3f2403b900103d61be434a808b1d82205a049c05d1e9e024c040c0811f91024e0168fd100660484052405d9fc61b2c1368dd7029e48bc03d942b1f923e9419280931f1201747eb85171fde07dc0a6881b1db905360168fd10066015c0928f9d011e3ac440a8049104a49ac014405d9bae01ec7d28f89245e) (ReplayFast.packedGroup 6 0x4c6a146c013261909f6009877084f7004c95042798026276a138c01325f50516009814484df004c971426d8026465a135c013259d098e0098a4684ab004c93d42498026478a087c013021d08ee0098868841f004c6be420d802649b2103c0130e4d075e00991be83a7004c9114195802644da08ec013241102960099204810b004c74a402980261a1200dc0290027006c7118012807708f411f8449004b18048b64013803609c401d819513de04744b18db10026268454981d713f2123424789ed13d202147b981d28027006c0ca89ef023a258c6d8801309161234052820c8027004c85d89e6802706544f7846f095e22b400d826b1eea3edc6d6803b002609bc01282eb040e227c16a82ef13d23ebc251892f06a1081e08e8963010a27b400d826d1f1a3edc1f083d300021ed47d1411d832a27bc01d801b04de09ac4bf811d13d2123c10389a10652279c16a93e11b5a22bc8638b5b01b6121472c95a713d5081e0ca89ef0076006c4bf89e9091e075e0ca89ef003609ac3108a93040e27e44f393e11eea017445782f521f5047600d826f04d611ac23689e70652268201dc9cb003609bc1358a9313f2186401d89ef03ae047423f80b506361c147b38db113423c5406c83ff12c500ee111801b04da09ac248846f040e279c01d89a11eea3e349a284af1cb20bbc45688af1062430406d865112c60f7c106c08513d900ee248820713ce11bc2488633003609ac7ba94dd095e45c476882ed21d23f7c01d814910bd081e237801b04d64d142578705115e1a4ca3384871341065600d826f04d6075c08e847f21760c6c05a89a10e0a3d9a08ec01b04de09ac47a81d6812712145ad401b812608340ca811d003627ba0a5c0db0c5a190408593c8803727f400d867f0ce2052c4f4835d040d08360498195023a006c33f867106ce27f4103c9e70e3e479a049c093023a2842101c0db29cd024e0ca811d003619fc338836106ce12f425b937313fa279c4f4871f01262684385847905aa14fca0980b523dd065608e801b0cfe19c40ca8203026e081c1b384bd096e1c7c049853e840f04745088194840728340cac01b04da09ac0ca826d04d6157c00d81350406148428d8f54840709b413581dd9f163fdc15e8fa0832b04dc2af414d85724192097d0a720ba0af4814411d80360d94512811d13fe006c136826b1f423e2c13d82bd1ffe1d3c7fb411d823a006c3a887572b164a543ac8ecb13fd047608e89fe824319f471490110586410a08ec01b026a09b4135855f0eb2392a07cc6370bbe194a073c46f0e8102a685981a32879029611384872201024e30286072201024631994188043154c8af401b8122006c3f6809100360da41b1896f0cfe19e4338826d00261a0c01080a50f6e27fc04280f901ce02a404989b11f76508a049cd65012612d413c40a9810a09b44e689cf133a02a44e840f992de024400d8369010a029434186710cfe0d8c33c87b713fe09b424080f9023a03c47dc89d0823b1a0c338867f0cf21edca148a1e81f309b41358ecf1d9a04bc15c8d40814b024400d849d04520da41b1896f002600846ef91010902039c05240a9817e0a5474f40a5810a09b47d083111d6650ec14a89b0811b0df4418401b803602a4048826d04d63e847c589ef0abe0af47fb874f0eaa146c290865b0a71006e07c861901520244135846f1f16006c1af90bb138a02344f4848f29ba0e847688777147605747c1408d815209ac7c5826d1f42157c15e8ff70a3614847ec922d1fa5006e07c846f0c3202a44b7808506de047400d848d095e4d1405288ae803709ac7c5826d0026006c4f68a0904ea157c515808d01450296382826d1f4211bc009826b142e02941ef83d31ea23f2c790855f13fd0476042826d0026006c1358021138a039c7598f27287626c405f89cd0abe12344e984a3277a028a07cc0a901f225bc08e8a13000e28d44fc826b2b7d047607c8a59015202444b7835f1446123c0038a3508de27e420c84a9115e431c422826d0026006c1358f8b0abe26f450e80a314d644f44e240a981f202444b7826d0026006c13587590152296408e835f13f2288c24780071c9628d405184191f8226f410687c1257e29aa08ec0f9015225bc0488a130eb209b4009801b04d627e40038085141a28d45168a4b014609d47e087b51e5902a652f896f08de024430c87570ea202a40428a4f091a495c7168a7314fe18c475340a981221d5c009801b04d60d7c6a689ff141a42ec05192570152271421a8eaa81f347cc048c091152102966ed8f8b26023fea049cd6728f609e2048c091142225bc8d582810aa63f92048c09108fe004c010848101ce12f425c896f1f963acca21943a812303e41b989ff01f2047409091010c16024c4f086050cfe19e4399826d014a4b840488195029a1ce430586050a9214e42898e16832b09b413583130a76152428985151cbd029625f80a48243024c11489e081f3024c33f867106b61c7c07c82291fce373207cc6710cfe0d6c38f8093023a09b488080f9024205343859131139905366a78df70572381a090d131139503e6338867f06b61c7c25f80f91c3e1c2c4f34093823a19fc3388121064a0d6c38f814d012644046ef84bf13e2378c6e78db50e160ae44f3409384d6089c6e689a50e16477c4f88ddd1b4a26dc25f8092829b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13fc58186e522ca10b430c8d3d1a2a154c4ad46e58c662c0c65780211a790e2e58183e10c3202bc1c58c430dca154c23f90bb06b619345c586f7a212240a1c5c7ed260a4b141c543e196060f8427146f58706360a271c6f518890f865bb8b0307c21bdc27184810fda4c4c0ed8f51034632f463080f101123b7c72e88df11f10f8658186f707c2138a37bc4e309022ca460a8bfb01121fb49898e5d2b92309a271cb7709c60da41c58cd917da31d465780f1011204a21c5c0af16522e2c60593b716d6173c382925718710c1e87f831913460e2c18346f599b224e469e46ef8e3645da1f0d51d0902336458189c110aa220407883d7195e34541f08c748dcb302c0108c428dc714642a646e1a71e0abc03d92c08dbf09d420790288dbb1e542b8c6810ae2109236cd0ef21ce35ea012ceff21ca4e1c0c08603019a09ec012845302b609f236bc1db1e891b0e21a94768d6f41ac4ab40c5806a031234bc0cf04f519ae2408ddf2b4518de02f80f30b8721140c6847b0c4240cc11b8147006a47aa029c28925a6014a0bdc17b226914d6226957689ff0d8c271c7ed1f6d134e1ad84d188663a0a266c36907af1fb4abb418d831a138c530846d07ae18dc35b8a750a6a266426694a103821794513848f1da205740b68a3d043e10d410c809f0cd513360c686370c36088426984d10d2e133445f43d787ae278a271c4e307ae278c6c68697031a18dc30d822109a613442e188bf114a0574266895724ce436a271c637031a13fc2e384e3133217345408567299a4d9489a44ff8d6e06344cc84ff14e91ade28f818c87af18dc319818d0c36088426984d108f617fc45283d7109a255c481823721b61f9c05a819d0e0a456c53a44e389c618da266c4cd0c6d1abe11b80b519b61f9a34cc78f29991a5e31b863115011a5637787628d271e3c4b5468b8f421e7401445358c6e06342e785348d1302d4033426f84da09ba343c7a50d011a1621689468b87063411084d309a2170a341c46d28e10636549818d151919fe31682270c7a50a47d886130202041c2b7801a8aff127431f857f237519f631f81d304bd19e675295b08cef159ca149135064645ea0c6c18d138d119e2868309819e038400d418d8612119c0c684e39332173c53a418d8c32171c4cc85cd031a278c54082230c660f5c428917907be29421aac70b06a906360c68a8088cf0c2423384e314ea3b9451e8db912b222dc4d58a0089c713342e38a610c5a520488f92c3019e05cc1908437273e006a266ca810b9229d2233cd9514c2090423381830c32171c26984d1099a088c319849109c6229c0cf88ad1e06085a266c241089213349de89e2899b090422484cd0c622764a40826a899b060c30c85c709ca133426984d11b6e1664453900e820727dc06d862d290205cc081467189021274315c8df0c82054c86545038a0604722c4c70500b902b60568215296a010400d44218302087c9c382f3038a025410a418d8c7e36642b3862b044e063486484b30b2a1e2c2288588831b18fc2b3817b031a19c470d81d30036142421046718c7e159c315822721961164309465b89ce09b20a9c11102a5141e46087dd24ae04742ec84e50a0d15fe191916c82df1fb41b4816e899f07042f2818127e10c262678a81138e15fc7078a3d0bb6159c5498a8d0c320c24530865b13c64f6c528840d1dc61ddca6643098ce2278c31f83088ce32a4c32d8a8c8aff29d42bf8781147a4ec45498a8d0cb6278c33886738ade072c0bc91b08ce32a4c546865b13c619ae31f85010492152a2bfca7515262a3430c84cd09a615fc473895315262a3430c89f52176286232dc6330cb519962fa8316838706e40e182f2877b03f44c341038486112407e8257037a0ef413d40fd820603f2330d3c10ca603f607e801a8cb7088c32d465d893a09aa32dc4d109a6186445f46578946043c12b465382064eea267c6370c62134c2688619099e22fa322c93d0ad6092231bca931519181e3f9828087c30b541f043098902127418444cf899a133c6e18dbb0a2236da2fec7ed0e85170e81986210dc516de0ca801b09e216521efc7a507bd167e236848f132612ba2c8c17304f9154620a89ac8a6b1334269861f02ce4b24a184533870645aa28fd2570e0a423c8bd451789ba1f9a27fc621099a134c0b392c91b0113f6292852d008e074a271c22309a613442ff8859049d1386039801a89bb1c1492b44cb8e0a446a22bc0a10275108631f93288403022420e820087ff11f48dc43fb870610a49cd81d711310fbe3bb90c7140d0fb68538e8f057e41921f4cd3517e255fc67e43e189264dea1efc5db0ace481a1ebc4d109a6228a1e9c47b07750f3e27285ed0c52275492b853b0ad615a408e80cf06421ba429743c18b9e36e44af89570bf622ac4bc43bd85e620ec05943b5851a45b21d8c633187d054e320862d0492054c22c845122da00542594153844e054c30943ad9b02173c33b42bb875a3a0415d9022875b0ae415f8e648753403416290568743103c9b5435181664cc21a3c7750677180c29f413182623be2009c01320b10c8e00993ca8643004c9ef431580264d3a188c0130ed90c3e00991e08613004c6c542f380262cc2177c01316c50056009801485db004c6c942e9802614d2164c0130a650ad6009903c854b004c98e42a38026) (ReplayFast.packedGroup 6 0x4a60c681291a4e04ac1b193228ee311fc13fc4372301069e1ad9146825734ec0c68b03025644c40d3827f0c3202bc3268903108a1dc488e8cae8ee32fac0108baa834f04ac21b849b1b2a18b488f93751dca02bc96180cf23f6069c0b987710aa632b46978cf70f0209d4190952f1f0d1dc630c864d1206431c3b8929b1a791dc66518db9191904ae30c8437093611fc1ad93371ca202bc5f69109120609fc3264129825604a4693434b8a3e30e20d0c845069504a669d818d160604a40d084cd0ee21a5c641477188f618643c1877113811e0e6058697aa0e3702266c7ed0999068630c81a10d2e2e2c5dc8bab138211e43b8c851218e1f943bb8dc08d2f1fb421b8d950902447c9898ee523f63e2c34b82b10cea19a43c994088d2f3f2c7d082b918e9068685d8bec82532c0c24e84370fda4b9422595110bfa245c4d38fcb0d2e190486594eb01d23e840d082bf0ee204a464141a18a3e06823b8c295057e04a464a469797a22f142078b9a89c71904a40862d02a64acc34b93c887f7120c1148383037e12849e09493056a0fea095cd270256138c581475b850a1d6691b93b885370b2c73b412b825634ea0d0cc692afe316a095c18d086e1274581864129b209ac865948117da04ac14d8e248257127432090cb01d2186499b910508fe32bc92a812b19ee55fc0d0429b9606063421b8373271e1d6466b8d1318e60a547c7840f053633da3acc55319b2345463a866b852a3e52271c4e31a7519560bf80df2391147628e875a81531244054418d96ee039412f866b031a32bc32a91f31a79195631c866715a2187432a8d308cd7039412f90bb17da3e9c457866b0961199e2488c44831b44c407291f30eb2097c072818d19b217e4581859f0ee22fb43338cae8ee32c0c8aa88ad10fe430431c85f9195a310c16a80f1050a0ccc2fb8721268a29949af4667a2aa22bc43b82d515a21c2c47e80e70c3a18ac333418d8eb22c0c072818d19ae320c92a92a717711db638789290e6d1d6666c825f01ca167c0c6825f16061d6438294e917d91d663158c44831b097c072859f01ca4a9c5f6402d831a00b2015c18d00550a660c682988ea306344a0474f831a556a14ec18d05391d160c687fc801706340054743831a201a3a0c18d0fe91cde0c688d28e4f063446a4723831a243a372c18d10051ace0c687f88d1b0b841464667816a30e473c8c1e8c5711bc07894608bf312442478c1484bf097c69344cd86d21bba22ec47f099911063c3878d04d90e2e0b38b9884bf4764072416f8fee15ac12a40e596060e2c0b780e504be5294303425f81ca2dcc0b78d231606001c67a841b08de335424784a9115e211412f8be9074f1884706425f81ca05bc5818cd50c0e348c2378b73091e001c67a841b095222bc5458d2d2a3a32ac16a84dd01cf431cad8919b0bf21102072cb7704be0e2c1d380e5294a039a1ecc35f07b1039e22e86410c5622bc45a887711ca431c4558cd90c5a1864ad887050a72136c29f80b5140e1ddc23782d505ee09cc316861924ae34c42e78db912f2039c67c462ba2aa336222ed51d195d039658180e504ff154c69e40e78bf6121422e94f90b0103961d380e5160634f405ec61915a20d54073929b0e16110c20f841b12aa21ec405944529161d1405e868d04fe1ac441a40e5874e2c0c12f838b045218ac6578d3d01ca51e40ae86b319f20f0433346b39cf208ec6988d150b9e105427b466b883e31d2315cb03195e34f43158cf908362a2c333c2d91a6118ae66c91551b0a22d469888ab0b9e29ea1f3c48f19b10e9e0b78d26821f043ca9342d981ca45ea12fc25f16ed09de481890d2a96275a12fc16f07162c0c12f913117da349c66c9155116a34f445585530e4d097e5bb816f16060e2c13b825e85a3123c756427797da44c423d861904ee336424791551da2017445781670e0a211469894691b7d09de23d93c304ee350c6c080b52a9a346a13bc619108a213448189590dca192a12fcbed226218646578cd92172349a0b7c16f1a75069e626802118e505be0b79131071506862a98cad1a5e13745b5416f87162ddc581825f0c5605bc85d81a10aa633dc5f5957f0e6d06865f68cf9147e1c9a0b7c62b08fe2c0c12f849d0fda0da40b784c32aee102c0c6861914fa33645f68cf918ea3454110847b0f1205940448493052a0df44218849108e20fcac9889f112221bc44681a7034209dc16c82db07ce0b441d388070d66199a315cb03093a19ac6578723090218aa391cbed24aa34f2335c49d0fda19ac581825f19b22fb46578cf908f6447405f82d5109221ec17b827518e9097e24e87230aa6097c3898d3c8e6f147c697425f8e46154c69e8433093a1fb448b8bed195e31d488e945316d6022432086f3108e1ddc382812924ae1f6c42080e91a62171c12f819f02ce07ea391c49d0e4605167cd81448e4710cc23e8bed0e461c9c4818907108a431c6c1886f1a8640cca098383016a057438290ab04e6336463a8d15082e0a5404482cc8e4f193c2e7851f1a611c4e3f687128e4732bc63a911d017e4f1a389c36915090e2e1c58d3a8df31054974438b96ee31141c580af0c3211bc248934522e21c142e792571a610e2e1c58d268dcb145c491409188de02421f0c46f07c113fe7938f0687c33364a0c8d26871734ec5bb83e10716)) (q (ReplayFast.packedGroup 6 0x36348e78e2d0662148430a853c866301443f6942901d2098c04185bf1b1a12fc53394e11c5a1c84096891b0aa6312c68c8cdf13820a54198484f9896337c5f989c1109e504a48dcfdd1f7a0b047ca412d8c3224fc096855318f516fea14826300da014425b84bf08fe3bec051913b008e010c11493c50b7e180eaea8e2c8b7f1ef43d886f10dd60f2c2df920684c7014425b942900eb140431e9007297e14b427487b10dd6481c815883f0e3a180c2b7807504c6215a0efc1df1c6a393c0fa8e5292333cc479781f703ea38da2c7c42d0f6a163ca57491790a2430442290c71202436248ad4ab0b75243e115914a841b18f42f086f30a021d843b190070e520832485d28923a1242615d8e70920f14042f0863d1b5221cc2a691690f4223f69ea8732919f473c03a882290e7180c2808339240e23c43d294208ceb1e9433a476b9dd644ec0cc469d863e1a9c18c46758faa1f6434e87930cea1daca15879e82433e842808fd9237a233c49085e10c7a16f4903920b0f5e1ee4790887320063fdc0909276917b4874399871d117923ce47e920683ab0aa40ea88f291fb183cac784648b7f15b4ac7949300510c0681a847f06024b42286d1630f921b2ca15925282ab563c2dd85bf0a1a055247dd12f0f921ec436594750b8123e62f1833891ef010c8fa44f389e6149a47ac8451a422f7c6c08b6891cb25e48928d8091b3120c87a46bf8d7e0952469c3830f4a127c21484d511320f247e2917e91a31e3437687da90b3360458047f5891a123c57047918f22216235acddf0d6901463fa8051235e234446987f491ab123461648d38c861fcc46947f580c6190c3fa48d39c5a50a41a28fb691a344e41af872d05921b9c74948cd9b0e2432463c06317e523162468eac917f159c2ed93da90b7186c30b8bd6905b176cae285db0f42216a3b2c4f101c614f2361cd2119da551c5ef46bbaa96240a32dc6750cd21e843c987d080c7178403145d3832e0fd478d431d9206243445b86c2844b089458040518bc2014215bcc3f184a217459741d181c60c72028c05100c718f428086f3200e149432d8e2c80a301442b38575217616742ed92170a02481c19c87a503a23fc47ec8063119a44842e981e324160adc8fa8f1a80c713e48de919900c63e8435d8edf16663ffa15bc8cd2242174c0fa882c83a3159c2ed92070f4a0ce428080450aea16744d981cb03a23fc48988fd9056e3e848de88cd2242174c41681f503ee3c6caa28e5c8d6b377446041bb8376071406f91c72b35089655d957f15d9014611285e50eca485c11281e30c7a42ec2858501200e17042de871d0ade3fc47a88fd900a2066c78d82170f5e1ee48018ff70af61ad4792405181c60144a55479b849203423b2d217044a07140dd876501be03440898d788ecb089428084e9013e149a35fc22b27d90146023805104291aa661f86511a41197e2068f0a844b42ec3218197118a178485d86430cbe14040cb863d0b3a1e9480388bf00020f4490b8ff11fb21afc8cc88c9119a44a446c82250f35197e280863d0c8642ec80381970fe63fc478d8fd91c5a50a45998fe51f42154c8de88c922523ad47e984e70f26400c2bd8d36844b197c3b2822520061aa47e948c587ea22fe3f98f1a90af473c29f40d190ae034400d43f587ea2ad4551816515d122f6171831e914f07540e6801a913710341c84533885214ca44acaa90b9e2c021e0c703005105a65548b0115da05a45548b0107822bb238ec71d0e2a00a242bc857003521ceaa9953d0a550a6e14d83ec90db1efc3e683c890d740d4a8a486990be2d7c2068b5490cf36e45b84865808614aa430c6eb0de200a2285c50b0f42170242fc4150836338a42ec1690781216e2b382a30d1621662778df290af471c059483f8c1e47923bac56d0ee913560e384d4907b36e441dc959116e4e6241cc46922e52076234904c81bf071440e40cd819a037a41acdb90aa644ca416c4391f9520964b3864c87cb0a541f247998ace18a43cc48238a1a170240ec1bb0035206e0dd8173042d20661b49316902f178c00d8321273d20563dc852a901f104451c480ba77a114c9df81c1022209f42c89392900f18cc40789c09007006400681988ffb173c65147fb80864a7a3e3cb770b9e34c20a8cb750b9e34ba00fc01f02a24ab23e1c2070ebd0e5643b8469091e0b541ca95aa81bf037c00d417b8ad605ea3e0c42922a51b0e237954b27c500de0db8173006d19ee3f693748bf311cc11b434b8cda19ea0c6c705295504a60948a29031904a61a584a702510f860c38216869734ec094846f031a2c0c30c834b015e199c8b9805d12e612bc38288ad218231141f082511dca048c7838bec869744c41a543e78cae18240b98f5c87c3495c67c87811a610d2e69d812908de063458187f507ce17e44b9805d095e1c1405783e124ae0d2c77287c086972e2c874834a87cf2c0c36183e709c61f1a361d0bb07ce2fb43e186c317d91fe624395d68feb1fcc6bc47c797da186485b8cae8f8711bc25788af108a350c05a805d0e0a456c698957f19f11b0e02e870508de12bc4578ed102ba25cc3bb8483108a350c05a84350d8651746c18385070e14fc13682492b151f0660f878118711ede21b91648f3b47b447e478b84d613a404f852e8f070c2488f412b819a180c13e827b02b5) (q (ReplayFast.packedGroup 6 0x7fa375c63300411ba6891929a8a6b1fb41b1849b274614d435b43d587aa20c2372c59324251b26603925917e91b1624f91b88b971cac2e5469d890e0b7c06c869c86530b7c19446b78e5a0d94086938a8d6b03fc082801a860f127c113848705be03641ae8307145d1a4623686910a564f8c42181ef27c91a4685a846d0a5607d49f14683a1862e9233bc10d1de119d6249938c8cc702d48e4465b987e30944078c2c81a7356406943178bc20c5a324c19f17311856110884b275516566c892f30b2918462a986b725350c5e3d283168c1711fc301c3671b910c5e21683168bb31c6497745d396fa173c69b45cb8dd21d822ddc1e714c516e62f080d28a1b143447d45918bb219da05ec5530179163e24a86828aab05fc2c8452b8c363f7a285c41b1515014690e8050877f0efc43544f98c1620fa276c5c927f90ffe24c83fe89d71f7450740818c4a0202263c5cb22190fde1fb95ca8977124446a44b7806204a2098c06d02610c3e24f830e884711ec8c2429984ce0a62203c47b27dd0c9e206832687db1244a3743eb88f643a21dec5cd0c910ece24684ba875311dc9fa4301858e405215dc48f0922306201cc6190071096630d846d0721072e0b28b988343102c090418b84da3bc20b4c46b1eb10556241812081db11ac4a740d385761e846d440c78c7e19cc07680d3018e03f40e9825881db18fc3398075077a074c07e805880eb12140c5823c80b3432c22a80b280a3476c188403988de0e42018c05100724c1401880390f6e0142018c03100a200e42b3835b08fe176c02291651b9218f424d835b05be1ed42c793dd0b7615147d4403180a200e42698030807301d4076805100b20da423f8039098d04b64818121a18e0682076c05901da01d44c4805081db01640288369262e00c6018816880eb01443f6805980a211fc02c80751c8a4eb40188ad5086e4c842ce8fa11f960b0415f82b91fee39747c585210a360c341858fd31fb23fec7598069024213e203ac05900ea17742b381ca80eb00c402880591b1a1b24533820d15aa38b48ed807515ce437c57a40759b1a50a477584372276205c11680e91c5a18f42f28501200e12dc03a815501da04b20aac437029a0c048e1837b02aa085c3eb819f0f2a2b1c1268ae715ea214c24b829507d508365338ec880b3016435a805900a211fc10680590062014423f8ad51f420ea41d984c51f96127415f86631cb90ece0288059006210cc85d85d2875301640288ddd2376241a0d0d32f0341016602c85670bb6072e90387ab2999016602c8051006211fc2f08dc9275a0ea202cc63d00a212dc1d98567008a176c02c850107c6481c3d287b10f560fb4a1081cb09d621942cc43ed8062014425f83e30c7a545c415944f15a90166a1580588767014425b94290bc20ecc331807487671784a148031278a4e3c1d4cae7112a2b5457a82951f2d0cee3ef902c857714042aa85010c7a3bc415d916911f90cc606f88f8863719bc74740ed8dfa1b143a3873281d703b407586e484c715b413142bb8a0223c2045c1cd0115098e3d385b8839718f48b681cb049100c60288263260a00c2106d313275900c62f0803083772c742e78be4806306ec1318031041906ee13180510062132402884370866098c23f80312aee18f42808e2d2852401c8ed9571098e44eca108455051e142c38e831a82ab1dbc1d98792824323248948690806300c42b38121240e1eb4a66408f92120aec1d44031866204840aa863d00a2098c28086eb200e0fb4a14871d0062023c096c52100da473c29e408f84c6023c07d4031a85203a40288263066204840aa86eb07da14041b490bb08fe04b401893130a5500c6280808328523bac89d863d200e1bac38e847f094e0cec7f48031011f0c2c276403183c6020c2ce81bb1c8208640cd838f0846225c44e9195080e13e4047803120750ceea149207119e0cea295d4211f963e847ec92bd1ea10fb69d6942b0f4a1264340867482ab18f4028842d086612d421b87c50f7205543ba805104c611fc6ee949310c105367e0814d0582542a0a6cf8105723e62090c05104c604843ec87a529c20cc41b4814d1f963fdc1608fa0829b1404a14852d01d2020c096412f825e053416082c720210a6e1f6829b1d0e0b0c82e412186620144131842d086610dca70852b0ace0482295c63d00a21404803843708660cc4131865b28521c74439852d00da215a0a6c14d20850cc6028849d04c611fc26280510c7e12748b691bb0662159c2958e611e42011c2cc87af240d14ae31f916d0396159c2808249240e13ac40a433180a210b431f849d22da072c8dd8433045211fc1988f21008e1404803838d29262184301433180a210cc216863f093a45b40e591bb04c611fc19844ed9cba3acc0938fe4866318fc11485010492401c1c6949310c2196c29584ed0051098e2f080510662098a2dfc35b05be11fc99a911a8663126c26982df08fe459421687b5240e1844479426380a21fb485d847f285203a41318331227618f428090070b7e020c0368e2f01461c1421b8a6729c21c54430812d1236154c42745bfa8520cc4280826300a21fb423f8e2d0a5a1ec437588cf11790cc60288d8d0c7e098ca14847f0a02045c803833102623bec0518319008e0b8c43085248663127403a4263a852098c03680510b7e) (ReplayFast.packedGroup 6 0xba446b8b4c85d3252c46b82e908262cda174c48d08de1864a928ee3115e22d43bb884510ee22ac70c87050c322aa41748b1f277220145a280b5096e456c7578b7085d30ba4a8e8b4485d3190423782d5276218b408bc53f016a033c17b827305d2045c282854a91af190c30c90b3116a22ac46b44678c5a18fc124853f08ce152a4a5cce319fe21a42379525116a22ac4a547578c861d5a4a5c6190c862d5446bc8570eaf018c072434381ba1c6c85083428eab47d4024804302711d2e31095b7231255b4402473786fa124cab245b78c5216da386c97b20261b6c78f8e6f1cd51c2680f8f611e3e39bc84c95cd1cfd00b60168cfc8d6347ec4ad402d805a0d9c65986b1005a4dcc5f887092bc231e2384c02d06c23372358c02d06da34fa1d5cdb90f0205b41d5402d805a34a231bd12d09d61c722cac62922b6475429d43b583624d044b44397837255ca016c02d19f90dfe2489155115a22bc86082510c6e093a16bc491052f188456840c3a69a250409d402d805a030c85d82970816106420d9533166a4f040df81350bea086a14bc0c306ba0a5c2478cdc852f12c445790c7108a0a5c06187f317e2462450e87051f16039ea9e9038818700b4898829706e100b6444802d05ae11a41ae894b115e26f485d80dd218e2fc41cb8d34805b222423484af115e431c6dc802d111211a4061402d911211a425788af218e36e414b87f306fe036c1da802d22f630ea016c29706e20dfc31680db045e222423484af115e431c6dc88ad2182047c111898d021a080c29d91d51de255a4127825122f631ac652888b10ee1c2c01680e6876b18b467d8d331ad62de44d985670bb616547c5437f9a7e222423484af115e431c6dc884517e21b64a098d432ac2329216bc46908320dfc3168d9a805b0b5c01640c3932610641bf89c518d500b61d18bf9006a00b406143978c52019ca09429799fa34a414b822906ca0dac1cb8c4f190a106424789bd194a18a4085864109d6153c3a5826d09de14e21cbcc7908de0d9420c8275129622bc43b90c71b72271c16a947305f202d4382915b1a690b3e25083b4852f34a41b2836b08de222414b8c4f17fa088c167840b13262cd41bf80db0c5a35ac1018d6f0eaa1d5c2fa890a86ff2e74abc84ae859f315c16a89bd129631ac45688af0c52227c43b90c701ce1a2438283970406436c5ce429786d632cc20c8889137a0d941b5846f129622cc43788af10ee22b443f8735023e09d44e382d528e6039c05a87050e121c349ce8297059e456c61d42cf84462634ad5837f0ab6235c39b4297852e0cbc35882ce938f0d9466e49c59ad62cd24ddd4fb05f126de07388ae8587112c0ad42c1858626dc16082cb1ce926de83182bf1d190b0e8528e850586416a4d8cf131e0207b471a49939362264c632495f981a257c610409d813a025c00d49b3988e39a469c49b1883a107c67449a9a71e4b7c09d49a781aa4b1a311c62323e9064e00681928d67018435980f6934b01ec10d49a18142050a4cec367123926669df821f01f90fce1f982129327106c62e497f8942194c12b897f027d26260858256930f47ec78f81388adb043431e856c838f10bc0e3498599ba345c14a8c7892ff0724177497ba0da3d84809456d9de2184c2b6827092df042c320896e92eb042c320853f12df153c028854a802735cc0e781c905de1cbc29d84e90025258e250810b0c82095c2a781cf0392152c17780510a7d257e13a8bfc92b7363c44185408d13522c34482f69297253c66e481f9506345a118c845072a08c2061c81f01850c9e0d18326927b029404d893c929309d463149458202247a3d3c35d05be1e9a4a0c107003524fe04a821a814b355ca068455036e06f413d80a52699071e0e390e2927b503408581b7037a029409c48fb88da23ea497c01504351e9e00e87a6925b17bc4d7492797fa104c6144923812a006a490c43500af028402b491f82ea061400d491b833e543a484c2e1269909a62f194e284cf099c134889e920f204c00547638fda269a38cc6ed0e321d8a438c78110e123a623d88e885e712148c6817905e6090a47dd54708324a022c7c40d0b1d23e69d6945491e7042c09f408d88ea023246ac40b0fa9233e0a387509193102c62a48bd8c4645fa44ec619282d01d603a80fc91331864ad848978e164a6c439d1ed17f10c1e074830690d711f4989486586fa0f92222c48304521284214838326963f141e3949329220efc0eb844490bf07fc60048578c624ffa429c48f14350f9624983e4909f217c258484ba2aa316241fc2bb143505a66088169185920ae2e68390902b11ac2348c908f4f128c3d3468d8a1634c2222c68d15dd0e8e2348275291611141d147d99a0e07fc633402f894210a41c19491090608a4a4981d7113207240e7819f22ae02240fd815d26960f143c78fcd050600bc6e546f588521bd21f2c41707c907fe0d481fe8e27127438947b9890237223d6c3630d091eae21691648d671acc41346038902180a3d3c1091caa50123c9cccb186e1dd624b9416850f186456841cd8f4a127c113848508520c3c1c191af0f82075491a8029039a09e49cd828700360f1c17283be8d231dbc45745bb88da186c31984910d22192c1c885bb05fd1dbe863929a8e5711ac37c471584ea1c2c80d46fd8aa64ed20ffc089082e)))) (q (q (ReplayFast.packedGroup 6 0x25ac68c81ff18f515469dc929b16111446321851f04ca0392174c78f088908be1f18031045e32d46548add168a154c1d6422f8a2208bc5be9255155108be1178b0916024a6c8858752845f00c430d822f28a6495417493b9276e1ddc6958d370e0a211c2fd816711ce160426d84330a7a533ca1445118ba6495444a43e38b220f8a1f7c61b004a018c1f7812908f614446b48903108a431c6a187e7016a1c148ad85510aca1c4c5b4456588f6186c6b48903218e1f943bb8845206605744828841217e34845808c6f12d607fc6874551968a42fc65445118c8617342e485110a3e1c4c2b945118a3e2cf21f7c1290c62147c13293b7160242fc55442658b9a17245b840a58d1e1db2012c025014a32e2012c025037a0994052802502962f2a132c0a5004a14441328b5519e642fc67c42658c82042c2a5854f0d9e11b4114863704c9073e0aa8902814b00940de8025014a073c0498bbe839f02940128511039e15441f784a1021619044b7854b12c626242a786cf2766072439982ef0e0214f49a684e905190fbe54c83ee8aa31e3c314861b094e08a4321810b0c8225bc2a584eb12ea258c2a795090d9e1ea405a8a9911fa1fcc402858711a911062a885cd0b9e33320becbf702fa055c93941cf8aca042ca818725088219042a584a1085226240e481cf0de60bbc2e287d70fa6146402645c5841e51340eb4565969a33044158cd88aa32d1c2e48b488a271ca4275826d023a13bca844511804a042ca1443ef969a33042a88cd2868f4b741f2432f83760cbc5688b0e865f06ec2e78ad117510b8e236861b091e0b8ca6e8dab22e215ec59e8ad116dd0b8e30d848f11ca119c2e6815115a2328a170c46b28e5074e1b586ee81fb104c5d040a5865e009407e84831aae02942298185050610d41e240fd865e123c01281d321762c7c30c80fd17da215c415890307de2f5207ed0bb0a662f5420a8e190e0a03f408585b881fb46bc06e848306d637d42ec845b05c60b843458029068e1b3c07e41d3865e123c288802481fb18fc241831f134e115433e81d30b8a15bc07e451181ba186c24184a70c86042c320854f0a961b3c28a87f312de25d4399853d0c0a0b8c28994dd1b961ddc288921d0b721b343e8451581ba1c6c1b5853d0a2a04f21a3c0dd0e360dac79f8e930dce1ec43de83470051115e30c85c90a2e2c5a197c025037a0cba199c999030a26640e0809b042906f6085940d036e06f41778456865f00940498025065e042ca818bb10e42455445688b510fe22ac58f861910ae2fb42998bd50cea2e82197c46f04cb1904085848f023e091c2a78721065e186c24782d522aa36ac45688af10fe159442291e91b7e029c01a8264865f186c2578dab115e21146df80b5168a059c8bd8ca884cb0cbc19982650d6515961108149113d0ea630c846722e211ac55742e985aa0ea2012c2e9004a19142b284b70c621b1c56f861908de123c8b885c921762ba428f8ab08d8f32e42a9848f22e9159617480250c8a159456c894b15bd159601282e90c8a1b1c63e92550ac91b1e247861915a23242322c645096e00c424183fb0d8d20de24687db8c3611b470946c78c621cd425386430fe62a640b8861908de384c4e246458e6a129c267c3750c8652c2012c02505d2133c65c456589c62eca267c4cf07f6143e25b8a9908de186431891710a1e0172267cae7099e04a43188c871dca2efc9db8b6b0a1f1724382925719a5133e30c8533099e2a6464390b7177d00964bd84b7004a18c4247861908de01748b887050b92495c6794171886a17bc3c7876916c21f6c3ea83870d8d00964d982e912f6009425b8483086a18c4175848f03c6186423791710b92235c8aa88af108a1864247863108de45c42e494dd00ba1a3c45a88ad044236ac6c18dbf06f602ec05b889f05b61c3c492892b110e20dc452856502e10b263208435045206244a8933d0bde1e3c31481910b2e13aca3b90350f3619148b4850f059125ee4bd8aed12f626ce58482e91dca26ca4e2c63122e2172458049b3891e0174382861908de12bc45a88ab115e211455d8dbf016a456c5808eaf1327018c094497b92f6264c27182e89327129c9008fed115e21145e593b9192125ee17484a70c86546c772846f1fda22bc45a88451156018c09484ed11ae186c85c90b51952057493048d797ce1fd60c4926085d31fd455482e90fea2d34247855311ae256e8ba84b691af123c46b494b8d22455246bc28716891fd6174861911ae252c56f87f515ae12dc415885715c2240c1f7c3ef08891fd630c864315a24a6c3fa89570a6622ac42b80e492971864247915515a222d44558857096e2b7246bc2e90aa6235c4a584b71056356c48190c7140e1ddc66084451971252e46b82e9017a321a46bc2e90aa602f439a84a70452123c8aa9175116a04a425b88ab06ea29ec32187f309ae380c46047578f1e52ca233c61b20410c4612484670a9e152c38b831085d30ba43ab8b4d22aa22bc45a90c711562d5423786190c8614cc07284ed0a2e2dc23abc75705d232e430c86430a66039442b890d116e496462c475785d218643219155116a22ac42b93c501c90ba61748b7d05d234641748cdf0c86129c3f9882b096e0dd458494f318f50ba61748b5f153211bc30c8a6d0ead20ae318848d08de186420a882a85d3) (q (ReplayFast.packedGroup 6 0x25406840e5886211f41278251033e03a410983f3012a026c22d835081a732e45a6800f01a630641d680e5070a1734220851f177103961d68c1901ca1fb4219847d094e4dcc12f8619282e122c26243ad80c603965a68c1901ca0e142e780e5177e147c66943858c3218cc3258dc719820dce481847d0dea2efa0fdc36702410396319864326e607ec2e685cf01ca12dc7078cd115c6008464041fb8c324dcc319864b120a21040cb84b728f206940ae81fb15ce022462c41978c66065a069cb4d001e034c1b98c19070a332a1b9cd9906e6018c2204373983218645658cca81a7003c0698c19075a0dcc1c2c5bb177d0dce319838509060dca1d6c5cd0b9e0eb42dd8bb90d322eda1d6ccc50d32330a1b9c633176a18641b986f5233d0e1630c88090709034e00783ad13f6306431983d30b8e11042e78cc30922402c06943d38c6618643258903218e332c44c83bd8e0a080a1d6c64328050e16664929b18fd0dce319864b121a22dc6e38cbb24b2314a188c1b10d810b26382912c832f2b9c643802119bd045e235802f8c2e47e2012c6191595003e01781bd004a003c0178cb919962b9c2fe8cdf01f6186c6c681290c62154c3268903022e10c423e83d31b061c1422d88d90cb903ee7728bbe805f0094007802f1aaa332a017c00f197200bc07d800f169a2b9c338847d032e00c425b85cd0592240c4828841177e1bd418841978c86065c2e685cf01ca2efc1f18cd124aa32020cbc19706e6240c42293b9190d0dce327855319bd0c4666081ff18b10b263278553177a4fec66b4197977a18445d140fb801e00bc2fe8cb8805f003c0128cca801f003c6aa80fa801f00bc576800f004a00bc0cb8ced19fe317c2a994d90dc219ac67142b58ee60e320cbc641001e03ec24e90cb22da06dc32e81110bea1bcc19093cc81f700bc0128cec811f2e940108bc8801f00bc007808f21762d5425b8aed0b9a33fc2a980fb01de17ac84040fb97960eb4679408f805e0094676800f011e19c41648641093a190ca8b916d022203ec67f81970b9a039428084fc832f3f6c2a98aec81f70b2432185e10c32039442b8903108a431c15a408f86221f243e5802f001e00946768671059208a41b98c5f1ec203ec047851b0a42522494295750a79023e3218d51011e24642e6819711820392188c00f06e63eda164ca9d16a62ce492a8b10856b32442a88bca83bb136478f8e6a81f71ec43e4850d22c64584094807b0b9a16a2007c025005e33b43b18025005e33b407d842d0fda127411486e10de6317c00781dc81f700940178ced0fda0ad407d8c5e856b19048b189810a91003e139828905161c2400780110cda12e41c682b480ef01dc9dd42b5a06a4abc14540fb81f63c7c379812e81f703ec7b0829a8507154c2e4802684df2f7469290bf1a3d063630c855307a6193438289031fc252aa043cd43282602d40c6402f805e06f4012802f010e10d4137849d27220ad408b83fb0dc20a0c56a42b59b1a04a431884350c36045c15a85530c9a240c863865d26ba517215ac11707f61b8424e93910bfa10d463d82838cba517414187bd029909be017802504de2bec6958553010e10d430d9255194200c49e1864d105e240a137c025005e021c15a84b7090610d41648d211d5e240c4228d831a86116c1c38385016a1c6ca2488d904dd0ad60438afb194211dc16a93b9017e212443d82f704e625446908afb2772211448184351d5e04a4a298777079639ec15a917c810f021c24e93911b1a04a4882843103c617f4772837307f61b845d08bd5052a19740c2945d05061e3c3df87bd17ce172482b8f2b201a0c0483041178bfa12741b99104810f3b945ef402f804a021c0178d5501262f7a017c087004a00bc08b8b68828b1f4c8178e7a822f00bc3218bdf2762051408b80e5235e19cc31f8310822f547430c88571206431c65082d508f227d43f387770e0a240c43b862d2762190408b414595f634ac0a280311c1e328469085cf0c21051657d8d2b0aa6186409493c30b9a215c010890519422104a3c8d8502ba34841de8777088a1f62017c02f028914562e48b16828b11f43218b1f155217f46cc861916fa154c0a285150c62099432341459206431c94d90bb168900be017847d04862aec0188bb107c6259430888c6805f12740a281291576186442b8905108217342998bb1174200bc29845338c6200842fe8bf28a6307fc5ea451584860392288cab925362aba121c62d258615fc12143efa18e211423d8d4320661f9c0d9c0b502ba1c147454087810e00940d98d5516d106ce043802503650c4e0318572845f08a43208513159d06ce114822f0bfa042c3208acf0a961c8428985151a4206cc85f8d811a4e210c299887f1a0e19d4633422f845235540858641159e152c367822f0c6e348485f85b91a4d08be5678d2b03664a6c38589571ece203405a8d810b2a34820d9cd55194103be92b831322f5021e01283ef045e144430281291ad2240c422808710b22aa2043c61b1ad2240c42290c7120a21042c8890d0c6208842b28b69132a2dc423d8d4320661f943f38563283600d405b815d02c61ddc3be87790e0e25ac442853116be2cdc3938743053a021c07781b309ea1ffa302c22f0a2204a46b489030bb321147c28d428b232df46958b0908f640cc3f2815d0eee) (ReplayFast.packedGroup 6 0x2dd405a88e52826336c69742198c3618cc374864a83f718cc094937317d62eac58c83ad253602d44ab88ab22f625e45f0403180c606040fd83fb0061039648188451202430423b83af046a02d4072403181f614ac0fd8ee50f3200c4319826d04320cd630c843f160109b630c826d17e62c24319855f050909b624b8633087e2aec2af833484332bfc5f2875b194d07ee2958219030207ec1b680fb092e135c2e38433235e1fb4468826d0b29135e30c93e701d210cc3f6855083f703ec34c85fb092e10cc9b9863308fa50a471680e90e4209444288855110247a426b81fb12c917ee30c869926e6047c24b82ff033e17ec5be8b1f132a0c422fdc6190c66371c3438bd511ca343a2d8c61b0c2e2f9a10cc0fb00c608622a8d1af0c7a3bc42a5855104d908661f18619092e16c444a821927cd16c6369843f0ba514ae0c0800f0b6214aa2f1c931253516c61fd85b08b730d9c06e8143121216d604d89228b63018c77280310ae916462299410870b178c1c280a113420504191821a8a57060407d800f0b2214aa2cac75f0ec21b9c08e45918fda10cc23e8b2f26263004616841711f114ae29593730c3215fe6258b2f172215fc2e785908aff15fc2c8c699187d15fe6c0816711ca211c42685fb11ce25642c0929b2826136c6088705207114ae018852b0aeb312c5638b9124aa3042295c0311c1e312c59783a9987e30442e783a8875b0b543ce929a8753184456341d388da18cc24791552b6e22bc1f590c1108a0eb4328419d892e18cc1d44181830203ec0ce852b1a4e04a40e983d388de1864170cd890a2d074e01287c705c20f4c0e942e18c66125c0cb80250f8e10d42e3857505c201342228a070eee547a170c46f095e3aac45783eb04e64bdc43b82e1194515d63e384350c322eac6c489f50eee0284026951e8acb2f842e78b188abf11ec48b45518dda4fe42d888d08a6718f48d785670bb618a40228791023a00a413688fe833b03ec007852b025230c42378619091e45549a294dd115e22d438288451156080c5c58dbf016a456c61c80af033914c606e836b134114ae0318180865f19fc10187dd05c738b438b826c830303ec007818102520b8c6928c430c66123c1978beb0b762dd421a852b195a455402e83eb0e0a44b4697452b88de18cc24782d522aa3aac45783eb04e621dc69786290d110cbe237861913f63b940a891f885c7060409480fb001e311424b8d270a5600942e382e3086a2fb42368dab095e057445690c124d21942171c619092e0094319811f05c60bac19785bb13160dfa197cb190b9e01741648be085c7125c23784af115a4304328863304a222bc422802505c615d419785bb13160d42197cad117550b8e171832e8a57125c0cb450f8c8606ee28f8572832f0ef402e4181801e03ec0c08d2b1896065c0dd44418c6622b41b9d0c1066b094410cc0e9285106ee0dd87990c6645545f983eb1a6d06ee1f18633091e2ab48aa81bb0a560fac5b74197832e0862170c0b505c1086601883751b6208620c0c0fb001e11040c0863306e50866321867f0fe614c20c0c533043e179419a86430fe618f43cc85e5086a087c01883750a1e380c7009075090a18b40c085510c2609143d285b5061208647b680712b2230b2287c619091e00c41ba9155115e431c2878fab1b562b444b9857b1811154610f84850c5a4ec40c08245019e0c2406f88228a67190c3f98531032e1a6461f9155115e2cbc4898b908a6300c496b450fa5362e02286cb0b21de2c8222dcac10fad110600780fb186e110434c845b043e13f62f2833488b7125c3198197285203a412888f510a1065e8d782030cfe065c38e860f0f423e4a222c94d12ae4304406824f123640ca220c00f01f630dc30c8afb087f154c40343118c36125c31982ff27ce192c02f80f31206431c1884373892e50a471680e90e42094442a90c1110222b421f43358a020284a148527020e04042204311a1de170a0cbc2032aea38b2090c0dd134103ee0688cb881a7392c3e5855e81a3034c00780d101f64c9407d847d086a306466f86331dca2efc0cb860b06ce03746608121092a214412880e9027d065e3198619096e2b9c2a9864d12020dcc8609239198103ee64380fb032e3ce434b8ae6832f0c445df40fb886a306407d8335032d0ece4d780a102ba192410d40e582ba039219acc8719be43bc4ab85f514f226ba188c47d086a060433d8335239109862a9831081a3034c00783b30906332c15d84fd04c2034466083830ed2334a068c0d3001e0ecc66582bb09fa111413080d10f32334a222c2610906523c28783830ed22edc27f8ae284c311146b68bbf0c6611bc13040d1892218cc21a900b0ca2094491c819f01d233345fb81890bde1e3c0c880d10431111621084b687e7402c91c43b381a60e6c27e80d3199611141d9845b19a5070e1c1848503024e1c0e183f288b73364210c46f0c3240921d9c5e50842299c6698633177e33041f583b31095111606984fd199611bc30c8cd3088a4094094444580c6332c248846f0c3211140cb850d204a116a286c6190922111423786330bca10841308bbe89fb003c60c445b99ae2b44641444599022b44668444189d2006a1fdc0a108620e14a1485e3030a040449743d3814201321d6c35104a10e162f189ae86a3017c467823481a3))) (q (ReplayFast.packedGroup 6 0x6c3ca94ef26c505461558b7d055605442e5857f0c3209bc5f58bdd0922505a137c6190b7609bc692878f0b9a4fec6e3890307de34122bfc1d302a2172c05782ab0c322e3c61a8c4311ca20ac9fd8c3d185615fc48145cb855605441c780910a1e18cc2fe8baf17ba11e42e587a50f82067c5cf841f07d917f631985bb11ca1a6468f450f83a6312a155c2ab0c3205440e98b2f0a1e2c547f58b0e8a1f2d1416b8b688557054415585fd0a1e18145d38bab0922402c352450f8c32074c05785bb11ca143c64e8c9b0b9a4fec3c78dc712060fbc649450f8c324a6c4ab88ab0a1e192a2bfc78f07df10a41f742ab82a215fc1558bb10c0b4a6c4ac88b721862f7a155c6330b763284472861903a64a6c4a689572182203445590330c9605740f487570d5105460a88b7d02a2074c23e82ab189618645f98d3d0b9a4fec6e389030dea3462155c15103a6312c3198bf311ca1a6469b415182a20aac5bb8b45163e4a6c3858f6712ae02d4455917b09da2dc2155c433071e024423e849b0c15054623e85fd055605446578bb10b9a4fec30c8dc712061bd464c4151855617f431986192536255c45588570c9605445f642ab8bfa18cc1558bb111ca1a6465442aba35e17f4319838f0122126c23e860f07060c3c3d2860500521f7c91a82ab00421c2c0048ad48c1f1a64319929b129a255c86088ab146225e4687460b868a1302302c7a5070610cc23e878d1582234c2ed91588bfb074c30c857f015e304494d8957115625e442b8c390a3e2e2a2bfc1d30c3215fc2ba45fb892218cc0d186f9082a21d423585cd0ff9172e31985bb092234643958bae884b25e442b8c38820b12ec9f040ff892212545ab40b385ca03fc06580b2813b02740a08143020a0bba155c38306c2126c23e8425055636bc41445ad821a50a22cac3e302510d16a1483451c5914ae31e86be898b0e0c3629035078d130e187878d0f0e09e4230811d040e1c0a22bc5eb298d111eaa08902887f172c08e86950f850ef623b861b0469008e08484a304520d7416f84830046037498889a2870f0d7416f848327d5074e1c7913101210516152823c8123074c04880e501f6003c1de8a150fda10cc23e859d09924c4c2628369070e114c3c78fc5282205141fdc66d0cd21ea21c3cb7109da24048608387165d0ef600780fb01ca02440e983bd023e4dcc1ea8b2f16fa265458f826506210ef659783fb077a210c48084ed16e21a4c46e815d0c3240cc54a843f16390fee5978387218224042768b7107cb36641eac51f163d0ef6860945915510e1e91c89c1153d0b866a98e4683a7039407d83fb0122003c072847d03a64ddc1c1843308fa167430c88571206360c1708b91070610cca48849908fa089ca3c949303ae15c2170c8571206431c625929b1821074e048800f01f60394219847d0b3a076c0e987ed10320b841c38c2d0c32215c4558903092606a46088b911b420b5423c8d8306f6111a1c3c78f0fda10cc23e8e79031e3b9c1e58453070e130c7ab93430cd21ea43e942e18b3a076c616861910ae240447589030c62124c0d48c3f182216b46d08f7105aa11e41ea41d38c32215c48190c71202224423e8c4b03a630b40d4929b182236145c88d8306f60f9460041d38b9a186442b8905187e30b442090bf17224dcc42f8ac6837730f494d8c08825b30ac94d8c0481230b840dd80e501f60ef422b878f012210a446e81d309064d2c0ae848f1b562c7a048c0e501f606ec17083bd025a115c04886310a5636640d0851f16250686241846f247206c45548b1f10a20fb41b581a08a5703ec07281bb05c20ef422b8d9903a718644ca8b4503a62c7a22bc26500490ef60dd800f165d0b865b481bb81ca03ec007861910ae243445b915507f630da096c0e501f6003c09681bb16d20ef41708223091e18c401285c90c3211bc8aa900b115e487c1278845218e26341a8845685c32c2c30c852b08da0b822a8d0c70a2d0ef65b48d990a56123c01285c9012201741de8aa28a57123c3188619164e14362378ea6837706ec30c88cd10ad06ee85d86190eea215c5c38903217e11ec42290c70d5e30ba0c0cb2524722d5a096c0e50c6203ec0078181025a06ec247846f095e22b445788b52182211486388ab09da1434111921f049e03d40d6852b13221d4458e452b891e11bc25788b5115613b445788450c322b444c68351161d14362868b2c837716743218b15164a2d9c4c18619087e06ec188412d8c321dd4096418183020fec0c084970c62167426b84211b320a1e5b782871679135e3218b671676457c2a9861925362a844ab89fb115615cc32543fb8c321dd20c0c181164a2c844a58b2c83031864096c8571206243486388b722aa30d494d8c0681cb06040728031142a04a2072c00f030200c4072812d096e08661b38120825b12dc1b38c450c6611f40fd861917da10cc09681518a3e1f1a096c12d0c95039600780fb030200c462281510862125c31981fb0252186410c8cad17d6039432585c70765086665781fb0c3210c423e826d17d9054600780fb030200c40a88c4483f74dcc09441518c6607ec0a88b3f11ca147c651415188fa086421983fb0a3e05421fdc61b04db11dc16a8497044643bc4a6895512ae227c43d880d06f6244447782348433186c319864b120621148638219075e) (q (ReplayFast.packedGroup 6 0x431c81990db0af632a213cc4ff0af232820ebc02117c9060608e818103ad0956296869f04e1075e0eb8633047700845f941d7823e018c09485c917cd060608e81d70af218649d58845120618cc9da8553023e06040948eaf1a6d060601291af043e2dac38282e710c214040c08e8883af18649d588450c664ed448184ff023e075c09480630aa634aa0ebceaf1a4104760e6811f226204742bc8574823b047c08e861922622e4408f8025275630fc42285c9115e04a40e98105275200840318c3483a71e9426a411da2622e4430c9131023a15e40e992551895074e2bc8025086a44c46048c0f0aa6193c4818845218e40cc0b4815d0afa1ddc1e58d910bea3f3a08ed131004a07349dc93b7108a18c445781290bca4ea49f08fab091a0de408e8c2c839b44c460841a19ad213b45d44181813e0954a144169a1b627d45c040ff83620fb204ec09d06363a1a04ec09d2a7e40a204ec2c50cde410a026c643009a1fca012c025013a120c1c7809105be37d404e838f012200941ae8643296202741c784d30121009604e838f0122190c26980250476527c7c88ddc804b074c1c78091013a134c25b812d01fe36645b885c909da24048608181004a2cba07fc09d071e0244269812d03a62cbc07f8b1302d22a7a07fc12d013a03fc1c7809103a612dc24184d306be075c5978631034205a458f40ff871e024404e84d3096e18c409681d3217618640e680ff04f22d5c550826116cd09e630c863104f213fc1f78b1c84f30fcc54f41d783022c548848850839b2cb45928a97164620dc585416989fe2da2096c09d09060e3c04882df03a6134c0b4835f1bea0f64a4f84b70b9a073409684bb1139073604e838f01220b7c24181691bea12dc1af949f09a6074c0e64169813a0e3c04884d30c861fcca4e8643071e024404e84d30fe6074c0eb81690b3a06940ffc1db1ea1075e04e838f0122134c0e98169039b18c42e68c3709762ab20b4c09d096e0e3c048809d06ba190c26994b0825b18643198dc70c961bdc5e6409d813a0f940b4812d02fb09943e3411da35e10a418784c30f4a234c08e87d50fae1134376874d078104b6031812c82d30274096838f012215e40e98b2f004a2da204ec12d071e02440b485c70b9a173c0eb809d1b3205f4319849108de1be40318485044e3424094849f070610a426180db0de648d42e287d682fb173c0e98c3e813b075c0b485cf0b9a171c096838f012211bc0ff86330b76124437c81cd0f1e05f4299809d025107365e781cd17c107fe2e785cd03a630fc34c8c44813b02cc1b2809c83af05a40eb812d0c8607fc6cc831283ff075c0b48bdf0b9e07ee28f8d20839b1bcc21484c3253905a61c7809102d218cc0e685bb0922186412d80391b8e4e5c17f890d0816107c074819f116e2e847709527054a507c8618c98839b05a431981d7025a0e3c04886191b8e192c48088eb03f636647708485044e341c6908429039a130c24f84c51a4e0b940d282a512760aa43ca91ac83f705a431981d703f6186432589030bb22f7a0fdcbdf11ca34820b4c38f0122074c09681d7186e07fc77081791b324ec430c8c3f02d2215c0258c4482d3074c6088485044e18641c780911202240c48688eb218e22dc4fa81690eee127c1c18429039a131462282e503f6006a0ffc12d03a607fc137c51f172107fe0e98b91187e239403180ae83f70aa49b191ad033e2a3a0ebc12d071e15e4048415197222b1c9d58c10825b0544096863303f636640eb826f09ae124414381ff08422dd2137c1d702a207ec096838f0122073407f81ff16ce2d0c22090c283ff04b40a88d9903ae024c0ff41d782a2190c0e981fb1dc205e40ae8d99025a4ec42428227071e02441378619084a0d3c68c849f070610a491a8279098a0b9400d82a926c646b46ce87f303ae1bc414d8c7a869f04b40fd864303a605446cc8ee102ba09bc30c842502f24ec42428227071e024421d849f070610a491a8279098a0b9400d82a926c646b40cf8d9d0fe6075c378829b18a20d3c633443b8c3218cc21d885712f2342221dc90112064304863929b192a1a9464944258c8617ec2b98dc684df05440fd8d99025a0e3c04881cd0c3209bc68c8a311b8e43042e788ad2166347a137c38f012205440968d99039a024c13743ef88de384a1d4c5cf23f107ee0fd8b7d02a204b40fd93730c662d140108aa883ff18cc1d481ff22be2d121d4c63304b6240c863929b168907ee096815103a60ea40fd85cd034a109430c941710ae371c21d89011206346447590c711ba1f9469b877707dd10960a883a903f6173409681d30c32505c42b8dc70876240448188eb218e4a6c3f28777084a237464c4425834a32644b58ca9151e15c21f7c93b0dba25aa1d4c15126e604b41c780911c1e073413786191a32174c6e3426f8c3209bc64c82ab8c66008457a426f8346371c36081ff8aa62252096c50f03a62cbc0e98151025a366430c81ff015e1094481890d218e22dc94d86c883ff074c1c78091039a304494d895712b222ac45b8105185e4ea44bc412d8a1e074c597815126e64ec40e9838f0122186415581fb0b9a215c4808903120a23ac863884125362afc137812d03fe2fd2137c631093610cc24282270706237491a826f03750aae9b981d31c1e0ea2137c27912d613146f7857105ca) (ReplayFast.packedGroup 6 0x348424e8d31195218c49db86fd0b8e06c469b426d84aa186c10f826d04d20b7665490b919a509b612a821f04d2186c65490b7091a50e46874269843e06f4580425597ce087e10f91312afe003a10fc21f04aa36345ef4255a262003c5f6824f92ce13b210fd131001e3b6c0e9c48f177d026e250809a83631bcc3c541aba78a04a2013c553004d03060608ba6813706fc10d951101360e24330419d9a4e05462e4911281fb4a6c69240eb81fa2f52026c619071e03ac007804d02a20094072863101a20674325839b0361067648688b722aa30da0a8c19d009a0e3c07580e5001e00940a88f39073606ac0d8c5c9187d06ae318864b03430b744814151804a0e6c1c780eb01ca05442e4804d001e30fa0a8c0251dca0e3c07580e50c62192c4818845009a003c0a8419d809a0e3c075800f182101360128ee50c320132060d29b17b901360d0838f01d6034424b80e5004a078c0d581b107a2067406085c9009a074c9a284dd17cd074e012839b17ad01361c780eb01ca172406884970c6200940f1847b049e436c94d877703a600941cd84351a3e547c050804c818318c4325890d116e45545ef86310c96240c86388451202125c17f81ad27ce03cc16a847b16b20b9406090db0ef2087a0cec1ab03420e3c07580d1004a03940ce839b0b92125c580945906364304adb8bd6833b1b4c0ce8afa83630e3c07580e501a206840d581b10b9200940f1835108f60e6c12a81d3a2aa43f418741b1892e18c417f864b0362243445b91551a0d06ae0d0838f004a03ac07280d108fa06ac1c1876903a6171c2e4826d1e722f9c23e802507061da4134426d88fa0e3c01283830ed203ac06880e504da2f9c1c7802501d6034424b843501ca18c41d9426d866a2bfc18d8be483a711f41c780d1092e009421a80e50c621b4c17f864b033e240c340896103a61bd455d41d39c8a1ecc49f8862835706841c780eb01ca034401281ab0b92074c1cd8f3917ce09a618d8b0083a70e3c07580e5035617242e381a1004a10d4068839b08fa125c318802517ce0c6c13683b315fd06ae1c780eb01a2125c07280250da60bfc0d881ab1e722bd20d5c38f01d60394318864b1206034424b82ff036209a40d0c38f01d60094072859d03420e6c0d541a183a606841c780eb01a2125c07286310a8632820d0c383071e009407580e50b3a11f43b483c1035606821e0c47d12061bd45d841d3871e03ac07280d1004a0e6c24b859d03a632621a8c02507362f9a12ac2551a010b9623d82e4869f154c5f9431b8eb25162189cb8f00422aaa127c94d12ae4304406824e861f186424886332b6e0b949f2424f849e0b96860822304a2099c1a840eb804a0e6c0754269a18e4a6c68c4255892a06c45218d2083a706c40d582fe839b11bc56e8e13196903ae0758ee50049070e21381c2835732a42e48cae820b09a45f640eb820a07340828bb1020a03ac4088ca881d7041401281ab01d6041456e41aba6de328208ec47b108a431ca7a8234820b44c40d58b910356047430c810503a60954172825a84ab009421a84772262240c42290c7075e3bdc0b487e7016a05743bb870504a90b96317936683a706ac0759131158d04160d5811d01d644c40128ac726de30dc16e88af120635a462281d302090b7686382aba536312a0d5c11d0c320094155847903564dbc8fc8bde8357047430c80eb03560aac23c857923f22aca155c11d0c3218cc3258903218e21140128477075e3bdc05a815d13ea1f9c3bb870504f310d412ac9dd0795087e319864b1206240411182ff27ce263444f805f120d06ae08e86190c66192c48190c701d6009423c929b035614449b791f917b906ae23c86330c96240c42290c70fce47e477b815d075e0bc44fa87772536240401281ab26de34aa0d5c22315f210d423e896b1b065194579411d81d618648988025023a06ac5c48aab0b924dbc5c58b8703a6028425d8ad104f22e3a0d5c11d226230fc89880eb023a171c01285c9158e4dbc0d580af18620fac33393e08357009405091af0cee140412a94be823b04745f381ab023a172415580250b8e087c5f642ab8b92264a154c29b17b109e637982788357009408e80eb0c322aec9b78bdf09222b445f285c90b5a2faa08ec0eb0356047214dc6f3014209e62808e88835718cc30c81ab04f21244adb90c10ca2094423b838f004a078c5388351108a0a1e45793e084f315e469041ab804a18cc2e385c907d606ac86185791a4e087e05086f31d12087c28480b3279a006a0d5c0631605060631983eb218504760758181023a34dc16b8d20823b172408e810d03560b5ca148d26835718cc1f5855f0b9206ac8618d24835704342e38d2b0ca2067ca71418181d600949b78b01023b009421a86330b8e1724581821f03a62c24877870b05563d9c24a80b5088a1cbc19040eb84f22ec413c811d0c6618640c0864b1206047c27f80eb025206ac5438ca0835718cc3258901218248e464c40eb823a13fc13c86190302009421a832503a6328423e86330c96240c8638845282611ec6a18d83017602dc1bd8c990c66192c48189010446125417f93e7131a227c0d580eb05b909e608e86330c320604325890d116e4edc86182790af22f7a13cc181023a18cc9db861117e5060608e861903022ec413c8633196a154c3268903108a))))) (q (q (q (ReplayFast.packedGroup 6 0xa1430c8db913ea332c6908777030617bc2cb859904aa15a4277820702dd03060148d2b018206c401493a90041030601481bb15f500a600080c1079e00a408b84910c6606ec0e640c1836206ec01480c103423044248846f286e18cc23794190922094407484af115e431c10f82371b7232a211bc04d191603ec27683db0251087e2488633039b18640e641a1805206c448688b72732240c863804d180636e460440c1805206ec56e4029818218cc24890c3115a430412880e9037600a4a1481288053030486188af218e11ac01486190a2d00a606081a1218622d445584ed115a430491c8633092209440748651033e11aca0c80010c5a008402e87051a1e334c69b853905ce10bc24f872d09ce1e7c71580288343030424881bb000218645688b0903420f3c58041a18376013457680c109221e044b940c1834206c406083e3187d03060d080c1000206c4057821f079e30fa10fc26f22be312a0d0c23103760684031821e834303040dd81b10c2e190c3f981a1046e09be2a98c4a846f312c56885e309761b6c23141a182520684276423183620cd2060c1bb018107ee20783a483770004061cb5b089a27dc0b9948101b64d3419080c2815b013494d87e503761e046114001800202b428f81fa841f176442841fb809a0496690957f19d9032e24b8cca815b2f7c000c1fb015a0494319800101d2124412890c1115a0c0c27f80cb009a2b6420c8ac883f70494319800101d2124412890c12b6d04960d88c110362032c056804d041e2b1a065c0ad0002032c31980e9092209442368491286d03d6abf8c12819702b400081b11822043430d81b1009a0aec9f088af108a36fc05a8c2507de18a42c4853e815b0e24319800101d2124412890c1115a01343418469095d00060008ca1036200049d480cb015a03d49db9429025217240fd40f5815a000457d40cb836200045c3804d015a2acc06580f5176a0dbc86940f5974e2f04559872d07b6562c5cb86b101ea09d47668005024a3922065c1b100022e1c3198ba7015a2acc0108bdc8003000406584ff03620134608820f89fe11b430d80bf275642dc9d28849088621ec17b84891849032e056800101962b740268aed0922186c86188af1b5621140b68dbf032b3e1458040cb815a03060d88ac680032ec430c8389015a030486188ad2182194445a88ab0c6611aca0c80cb092201348b88bcb177e0f6c09484ed1506169c5f38bd50002083c92b40cb976203041c4861908d612443198e1317e5030655d80ad818202b405084e50bda45ec92b852f0a4e032c3a387f701f903060ca8bdf0182065628f80ac81832fcc056851f018211045d841818a3e2e3a08bc1b1182103f62f691350a0a0652060c0ad036209ba056c0ad1a42045c05685c90182013411840c1822e172405682a9030202b442d81b101822f5c68f8c9b2bba013467285f9016a0d42060c0c10b9208dc026829b109a2564a1480fd19390a6eaa3942919cd08dea148bd88183216c08f804d07ca030452a8bd71a3e0c4466140c18c66192c48190c7108a0134060954719d643bc6444181815a348408b80ad009a17240c08231a85255fc67341818b9216b45ec4117815a216c02681b1076503d65d383e7178102b61c88117046e02b4222846d0c36013464591f90b920a6c64640ad846e0604abf846d092218cc111811f015a334c8aa88ad115e29346d590c10462094405c80f50e6a29c43a788e30ab102b61b28491044601340568d0f085e57a46378259883228ca056c46d0159060611b804d030233ca07fc40d01fd08de5d88be7087601345e541178722045c18d8259046e1116abf8ca8815b0df4056423787220c6c08b825908da186c24886330446047c86188ad115e36ac860884502d605843288251046e02d44c6802b064a0d460508371027909660268cf304b201342e4942919f10966236861b092218cc12c82ff0c96102c0cf8903108a4a6411a431b87220c6c1a88ba90b9250a45d5435187220d445f284418d22430a1a8c31b107a0d4221dc9b921850d460268bc30b9250a45e2431b83620c6c1a844258de60284476875d0a6e04f21c8c1b107220cd21f7c2bb1b5605b461f40c18c66192c48190c701810f9e52b8b9687cb2e1c1e0cc1b2afe30ba18dc6190635045e2e381b1009a045c42d83b3a752192c48188450d85045e2e381170722186423491f8872306c41c4957f187d0e260d88b90822f171c0d883350c661244233804d1786045c5d2431b892218cc234864b0722243420c88b706350d460268bc3174a045c5c14335809a309218dc49127c22e4a187c42f2bb6127c1cb801a85cb06fcaa1426d8bde18a4114863f0382159c2de9215105a1f7c2d941b184da06c4114864109d6144c2a4850324ad0b76a52800e8587193448688b713562e82156c5d9115d09ee28f8aba847708ec5d8426da26206c431481bd0bde133c21b865d030e13c410e80410a7509a632b8177042d09560c384f12569026e2478466803b007404d41b7938633e204dc42f013502b6206874a807700440bf80ad0075043e86b81bf085e0954300817f055a08fa01bd481006e06dc087827a806f128c32b916d02e600dc30482c28363138c0d84255a1ae06fc1f3421f849e04a20d8c21f04aa186c0d88d8d226209a416e8d208363095410f826d04d2) (ReplayFast.packedGroup 6 0x39ca3340f581ea03ea11ac00101ba45ea118c63101ca00c400080492afe0ec2115c43502a90836239890321a224320fdc61b0182246c17f4049809230920e6cc25039a18c407241cd986e0aec556414388d24d6a075c37d081e0832018c0010a6200c2042cba101d61064a4f8bca806300c4000847f06ce050c04280d9047a195409c817302ef03244a04143800200c40bb814317a905c606f81fa828700040188143086e0d9c0e6817102ee2e84207829529d641120e6c171177d050e000803102ee2f540b88231000200c41b3847f086e130422a8453019203742dc831f0632050c09f80190e0a5554074891f01ca25a41e488510eee1f820b8c001006211fc0e640d58ade0cc2018c001217608ac01880d50c32124423484af115e537486387810a2e2f9a06ac1bd172100c65e5823101aa00c406a80e50002120c32187f302e210845f3410581ba087a06ac6430fe6000411a810d0192035408280df17d908d60008483092218cc2ce81710c3214345f34231800201245c8422b800242ec5ef421f86ba4a4208ec6210239083624a83b4840f11cc1d541d78c3a4daa0e3c3432bd1032e24880ca838735b40e140d581aa0e1a018c59d00610606240824282ef11fc4ce416f8c6655a20b4c35d0d3905661ae8328825f03ec65b409985d60262096c1e3025902461c7809081cb0e3c072411782b20ad2068c38f01a103260648908803f08ac00f40498f4e003a000c0010a3e0122000c001009236545d880998092147c00080490132365408b812f1b821ddc3c287ed0c3227d44a690c113822efc1b1843e825f026408b8001009218cc6ca823a822f045c00080491b2a2aea08bc001086e01242f680a1125a086c0bb84e522f6149c03e82ee813b11dc42290c7075e29143f34099836200040248d95022e05bc118804d0bda014c0c08619086e1fb46e086f30cca1ddc0b48957101a4ee455e8275025e027436a809922ce0d8c80f418196fe10dc3f686f304ea199436f812f013a407c5c2914301320d8c24c83f921f105be0eb81178092147c08b8001009236540d8816e822f00040248d950362060400080491b2a06c4026843701420bb44968177038e045c28f8b82838f0d8435a814082a30c84867801a822f2e4460c95e1180101260248ca90092045c0dc81510002071c2408617009a10dc3f6827f2a6e2b747e58f8b040e1724094820d1f420ae462842078da6321a0ebcf39000106e60248cb502a2012408b81b90c66185c41a8adc82a3054402481c7837255fc5d840ad815a4e220dcc04d1921066e239819a82a34dcc00041178092045a02bc1b91ee9012602b8001009a054424080490fda54dc7c581b999e609d46374049809206c402b83b1004234da024c05700922c020a8c057009200040d8804d044a05440dc869717cd06e631981d70dfa34da0a8cb890d2e2e2461e83b10df9015e02b80011b8217d43f6804d086e1bcc48586ab0eee185c02484a703c611e43f2895311ce264c30b85c90ac6428c856903f0602160a02bc1b90002015c024804d086e17d40a881c7040e04a20e3c6330042093c67f4151800210dc0e38151160607862fa820682a327cc0a841c7809a2bb20dcc00100ae01240d884370bea08c40dc81e1038e081e40d81ba83c336e44aa887b12a622343c0847109022ffc13a862d223e12cc05a815d06ae0bda0e3c617025202bc14141bba902447c067881683732b143c08db90e16254c44681b9157a0574331889680af01240dd81c700ae55fc0dd81c70c6608ea02bc633009a015c37e8cfe838f01340248224837701240d8804d184a55fc0b7c16f062506e623c8abd04ea0d5c4dd419b8c2e05b4060416f8c6615d2047d2f31e3e087202bc08f156101260008f3900024dcc02b8049040e0004026843703762f9c0e38d0d18da09d42078f7701623c7c7b0944e815b11340f040578092081c00084370376015c0ae957f0c2e2f541d08ba08093087c1038471015a00040d8804d02de18642e3804882df2f9c2e48bec80930284319843702de015c10d815d033e06e40cd8049046a210c860824d01d204ea10fc1b1015a30fc2e48c44840f00040268bcb19fe10dc0e3d29b12ae20341de815d00ad02b60008f390159030631984470c9502b60009373015a03040ddc0a1038d03061038633037602b42f28001086e186410f83610182192c35d8fbe8183088c5df8be717aa125c060421f815a000421b8384840f06ec30c80ad000206c410f8a67040d087e21b861909364e242259401040f2e4461f8c2d180205b41d041bb8c3201341188633037507ee21b90e283c3043498141cd886e4e22056c00126e6000479c80ad039a18cc30c81e12afe192c48190c7253634da0f0cbe70c664e9a060c37d08e236e43c0894d12a6227c44682d501822e520e6c0ad0c66186402681bb8c96240c863929b19fd02b60568001086e06c402b815d188a054461f40ad800210dc30c81b1009a2e0c60f8c1d08ee158c05680570bea02844a6895302ba086c47588e70b02067c26d84f30b5506860b6815082df10dc02b85f501424d5c10d814f03c10306238827503f500a620c83a2800300040148ca08003000403180c08003000406083cf037604a40008029018201340d881bb02de13b4690416f9206431c48090c115f64ea43168c3719da)) (q (ReplayFast.packedGroup 6 0x2efa0e6c16301f6021c0018b4d10ba03446694163810e000c04881cd0402000c28f863311ca18643ba849702c633cc3c48373108508060018b55009355fc02441cd8c32125c0438003012207343ba820117962fb442e83e317cd080630c937304061c14116867904020f8c693422d8c324d1467642018c32217433c8d20839b186424b8003163e4dcc1018b690e0a4d120b1ccf91a6205f40cd40d181b645ea043c0d1183203440438163039a0244100822d046b2cbc612885d0a3e30fa116caab16162e0c42e8b890fda2dfc0448e5d099a52248bd42018c320734068820101222cbc6128c3705763ab2100c16301a22e420e6c00102c603440438b91039a30fc10084cd186d080615d89732b9e36aa0e6c001096e034404384ed0b92093c48181cd184a0da421b815482c70344043816301222cbc612885d02f630fa0b1c0d102c604ac61f4163800212dc068808709da243445b9155264a30da068c08701a2058c1008235046e04a425b8507045a37743a493d0846f03ec5df8393169908d611a8163040208dc068422d8a0e3bc46de822d288108de4e088510c5208dc09485670c321b4c11885c711d108de30c877507a908d60b1827b01a108060688087032b00040c4c71b24ad058e068817b010d0396283812881a30344072811d81ce2efa072c16301a2186404389c10da6214442280e517ce13fc9dc8d21099a32a2072d0c70b92173c07284b7000204746dc8b1082c70344319822516022aec026848301ca157c276923912061bd457a40d1810e03440b180fb19a6093c42e84b700022d320b1c0cd0c321b4c031817c81a32c040668091155221745764087810e312c0b180d1010e0f8c62241638c6203440c48553010e058c612804d004a361430c8b910c9a240c86390db0eee4fa20b1c0870312154c0b18b2f072617345c8864f12062414863884105563044a3c815d040230020b1c0870c6203440c4855302562e4430d864d1206211486395d10949034606884b70002039404382b681a30624043819501a2013424180250c62154c61f84ed0b92240c4868845218e22dc8aa8c371dca10c45c88d831b8a350c819941307061df43bc80bb016e058c3838c2d053a17d4a75905e832b021c61f824f184906265638087832a03440728235046e270442890c1108a431c48084ed004a013469b81891b0a17b42729135010e2fca11bcb09046b06540688939004a1fd406880e5004a25b458085c90622033455d4195846a065466f823719a6154c07d847509ba44aa11bc55301f618cc30b8824846b06544e0885110ee08d467f82370c36185c5f98d3705b2495c8bd8cb50e0a02d4238936c846f270442888450da606e41f1917b1a7a02d42e685f916fa04ac5f941b99a6e174c0dc85c9096d08d649c819484630f8c5f6419595ce2bb45848231096e000456e8aa9075a21740ca42318c32093c3ba8b011552000489e827a841b1234106422b8c32154c13b864c80cf186424880670cf105fe30c841b0682215a00bc017000104ae89e8000819b42ec0004059896e000200bc12b02e6155402c8017019904ae3fc826b08a6121c11e812b09650166320817f02e61554124805882f71bcc56684e50bd605ec2928073061245ea01dd3bf1016070401d4219a3f64bcc12241fba756551c6544045845218a419d80450ace176c41682a30b25074e16a8614828f11cc1c782732a7a3aa40a341cfa3f64bcc11f419781be4e5400d4147aa76129209ec10d07b504262b18870820b0d94086872d084903d692b8be68073106c24780388047000c04d800f16aa008c026409b8296026a065c6290025017e084836112fd00ae015805f01ea04b40659373020a33b2065c02b00be03d42e686310c32192c48190c7108a2404860812d0b3a04146768bcb184a0db44728d43282638441a18cf3016a1c140748c912a1204f417a80ca820b173431886190c962404860812d0d4a309207ac05f05b9032e6c7800480bf11d401586190b9a18c43258903218e1f9c382820300bd02762e686310c96243445b883f0f25017e23a861900561734318864b1206431c3f38705013a017c1b687ed22ed017e1c9805e813b355430c802b0b9a18c4325890d116e0e4ca528bdf03a6286a02fcbdf1cd22e42015c003004a2d54001802b26e6017a015c003004a2d540018b690056000c012863108d2026c04e836507b22cbc5a281c7166e09d412c8419203e1f343da901d07d9027615d81968137000c02fc24f163e012628f8b708057052c001802500560d94084899f028204fc4bf8601008203745a28b1f0522186c04e88af16d221a4258403180062d32015c6310b3a000c5b48b4d163e026c28f817c8007000410c8001020a000c0248031046a02842fa80cb1a42049423d80e5086a17240fd400380921244018846d0c66186c1108099023e402c328825100be36ac2578147115a22bc133884506fe170c6df80030055039e07d957f19a501260de8049186d017616487e6809300c423681bd000201741ae82bb095e22d445580e707de0122073c05d00020d740de82bb0b1244b2024c04901ca13b461f405d80020414000893d0062017411a8c2f00020f040728435039e13b202ec001127a08d41188031000203d402e9155115e0fac1158c1c80bb123c0008031071e455402e88af0e0a) (q (ReplayFast.packedGroup 6 0x10645d040ff8c362aa44628af481cb2aa42dd8ac680b318c41c98aa9276e2d12017c11d001e039c01780570252039402c8633109a256443395290cb500be073801701fe00bc092411d81ce047400b80ff1ad209dc092411d81ce003c02b812901ca0164319884d12b2219cad980bc81ff039c0078001002e03ee1ad847f0dee35a2073c02717ce21741278017163d039625b8017004e186c3258903108a1e24252954707ea4edc59e40e3804e003c89880d0805f11a401385b10c6200bc246889a81a347e45c840578726015a05dc02717be2bec65080bb276d03361a78aba8177003c89893a880b312dc00b80270b621e240fd8aa880af06845b84031801e2724000402f804e2f540d08d0e804f015c0688057004e00c4096800f005e17342e785ad19dd00be85d805900ae009c018812d0296309440a802f19e5016602b9373004e00c40968cec80af016402b817b0175015e0188027025a3094066800f006202ec1ec8027025a015a066c031004e04b461280bb001e00c4013812d19da33cc24083630c2e173c6e383d719c502ee0138031025a02ec6128cff0dd642ec64840bb804e00c40968aec80af33cc40a86170751009e02b817b004d015e0078027294a015c05e8030804f009c06d917b0175009e05d83e3025200c40bf8026817b217461f40bb8062009c20d80bb1a6e42ec30c8355195102ee42e803080cf04b442740578062015c06d80270c5a019a02bc0270062003c02b80999cd2012c09440578132036c8bd80568133015c01880271cd2165202bc0310c66009c20d846927c622d445589791cd2129c316805701b6019a02bc0310c5a04b425b8379039e015c65440918112398a043c41d1eed009e0078027141600c4013885d02f63482013c08726e600c442e81e30122009c12f84b703020f8c010cd3719520ec4010402788ea00c442e86190c62173442b90bb1206431c3f3870524ae186469b8027195102469b9803103c62c04584809926e6186401888572176240c3b78adc810f00c442e8d2103c6021c048809987c6097a048cd2b15f6186401886310b9a009c85d8ca0810f00c442e80d11a4100c60668031165e0166898800e806303340128b55006218cc30c805916d2124441d8a411b722df40bd8b7080b300c406686330c5a00945aa800f090201645a2802116fa0d8c3f68b37043257ba02cc0cd004a2d5423a8031001e0b7c1ec835b1c162df43828553225501266168d5f180100e6690819d19d900c6018800326e6003c5b4803916ee270c59784910c3201245a28ad1027a2df2024c00f0c5a089c0ac8169206a15b201cc031000600945aa937316d211a40078631004600ac5978b7d01fe12445af861920162b448c88307168900c60668aa8802f000400184b6801f003c02480870452005c11780e4802f005c01c811c801f003c0f18017007208da007c00f009200e40ca8b4c801f003c01c80870062047c25b81b1169900c601c803100b1003e00b8039010e003c66981a1177d005e024817b002e00e4043800f10ba334a00bc087002e00e45a640598072016454d4049810e00e466f8049177e024411b8cd907c6039a048c039010e01245df861b001e000400184b715ce18c40d0855319a6193448188451f0a17e2024c00f0296005c5738b4d0ce2332c20d84f70b9a173c66c83e319a500e601c8091023e021c007804910ba026425b812907c62f9c654925500c634da04cc049010e00e4007847510ba18641c9885717ce15444814039810e19c401c817b010e003c024885d0c32348442988b51156215c0318d3080730124043800f10ba024404c811f07c604a431885cd007234ac01082d91941026608f8d211a6e123c05e855312b632a2048c0910132021c007804910ba02ec25381e31aaa0f8c12f8393157502ee6aa8b0081230264043800f0092217430c8091017608bc043800f0092186442e80bb010e25bc92b40bb9a420b445f34099810e19c404c8049010e003c0a583e315f602760bf81288133021c007804910ba052c58040918c322aec1688afa80d70f8c5bb404980d6021c007809d00922c7a035c087001e0e3c000806b08fe024499b85ef0c5211fc24e82290c821974275916d030e038c27882e50a8251fc18240918132000c043806b000211fc00784b7049e18c423a8619013a0e3c5f38c6f086e4c9499b8d370aa619341dd89030e0a108c185953d0a82180486b80911a1d0266043806b001e000c21b94d915aa2bd4048c6e12b8d01ae043800f08ea186404e80bb01f63fb445790c70a2e123c4b9877f0ef611d47f688af108a000c00084b70c6218648b89345116e22b47098091049e0264538806b17cd03ee001838f04f6089205dc087001e000c00084b7049e02746908189010e003c0018001096e093c69086290bde2f7c1108a5d15f618c423a86191a56154c32683bb12061c1c42288e91a8640cc2b0818d0ad602ec05b8161114613c43cd88a100aa1d12035c2211b56350c0b58161073202dc0938123113e0b6c38789250e821c8c44382a109ea17fc2d0806a813b021c04e812b07a619c45b4409d810e003c0668b71049e36e45bb8959030222dc8aa8b688123123c41c408781f6021c0018091184a2cbc30c885d187e0f8c6228393013a4dcc5c840fb82c603ec0438003169a217466981cd0a3e) (ReplayFast.packedGroup 6 0x222402b8bfd083226f40bd8c3a80af18d402b90c3115a22bc86090c7232236e407480012a4e1cb42a687f701fa34d202bc00107b232ca026c001005e181c000800f160a42ec56d804d0eee1e0457e8183257d0136000810f158612446cb804988322b4a007ca29001d001e0008006801f003c01cc0010062001c0114031800233f2013cdb915f9003e271802726b2000462480310bde003c8f8800100723372007c0310bde461c0008039001e129c3038ae4807300c42f7800f007247c4018800f007244f425383750306437405a8475004212441118f0d095e22bc1ca8adc807318d423a9419004500c65148001001e00c441e8cce8063003c018863508ea5062018ca290002003c57e8ae51b72256445b814315a5003e0079359004d003e013802f09021fb4989800e802f000400b402f800234a2013ca29000231240008cdd0002008c0138d950c0d009e000802301e218d423a90bb004a10dc0158db9129a43044b48d170932009a015c0011a69009e0008497044625344ac90c110fe094c0cf832d11520b5465940258002181a011c001160d008631a9418802f252464b401380020a4a007c001160e312466e898518f2345c07880ea800717bc0174001801e44c40008025001e01340d38483002600841af910910a222bca4f8003009230da001c001004a005c001804d001e069c91c8af509fe341a010c01300020134012800f034e190c00180170c621fcc6ee8ddf21da00845638c4b186e12ec3ed402180020134012800f034e190c00187f31bba377c87680130c32005c01084bb09fe0fcc57a40218002009400b8003009a003c0d38afb1a56098468340138c32000401280170c62003c02681a7004e2e445ef849108de20ec44c870522e2172407a40018002008c0098535001d004e000800f0042008c0158013036d008e01880390002000c009800f19fe2d5402b89c30046257467c40578026000401c800f006233b402b85ad19f1015e0018b55105642fc67180cb19e500c601080390002000c0098cff16aa309431988e519e6008c48193fb07c633e2011c0390026003c42290c71a864a6ca0980b509963242010c0390002000c0098ced16aa16ec6124001804200040118013004e003c5768bcb16aa32449dc884512061cb49fd8e2d19f100860108001002612dc01c80e50062172428f8b4e8003008c00780010ee200e4011800f0002004c5768ced09fe44fc61240398026009c5e5402380460084009802715da2f2c67f8b5524aa3244018c4b70b9a0392011c0170c620084007800106b611fc30c8013004e2bb45e58cff2212154c1db4021804e004c0078aed179633b427f91311849004e011851f0026008401885ad001d00c6001817c8047004c01080310b9a008c23a86190a2e255443d83e3004e2e6c92b917b0e0a02d406e8bf9175500c60098021004611d430c8003004e145c586895510f6495c8bd8705016a03745fc8b0e8047000c013800f0b5a008a010c0310026015cabf803900b212dc09480630a3e003ca94802080b3147c1324039802600c401c8057804e259458f85cd0b2900c6018861b0026005c3188001001e015c02c835b08fe442413f89030c9a154c28f81b880b300c428f80570062004c00b85c90c6200040078d2109fe08ac61f913f0371015e0188039804e147c11240318026005c2e4800f0002009c5f381890f6e009c5ef8619002e18c406682c2805f10bc04e40238aca173428a4013802600bc00780310c36008c3c488451206192c317899f015e0f8c05e4023805e004c001800f165e026c4e18b76802718cc009802f0006009c01c861b08e6066c060864b02ca240c5b880230c52101c5bb4039963e29a45ea4013805e003c018861b007218a4009800300d6008e30d8003001e00ac6b4802316fa240c5978845218e0c742fc941321de2da405a870522362d1201cc03108e6186c0178003001e015c02c8165018202f402f89e50d1a00e2009c789108a240c32583e3002602ba02cc00316e22ddc0cd89e5165d00c6017802701ce08c423a86190006009c58f802b10ae2fcc48190c70fce4a6c382912d176100be0178031010a009c03380bb0c36039402c81290ace176c31488e91206192c3198045046902ee0428027001e2c7c5ea8abb082211d405d84b702522ec42ed861117e60d8c3f690908177186442b81a91206241486388410fca4a340fe4067805e00c404280d10c36038c25b81290176159c2ed886901fe18a447493a5115e019c5a240e3872635a45af820d16d10346013847517be18640714085810a186c00b8d691206211425290c72a96287486d8777073217bc0a38f7e810b005c3188001004e003c5ea86190c96243445b881d0f6e2f7a018c02f010a00c4068861b01ca016409485670bb618a49ed88e9078608d2072c00f01f612da068c085004e003c55d842d01a212dc5d8861117e60d8c4a340d1885a009c55d800f0c6245943d6823a806300c4042409d837e0f841344085805e021404e80d101ca12dc09480bb278a13fc11a40e5872635a413b8b6881a32aa457d80e5072606aa04ec02f010a005c6b48903085e17bcaa58fbe810b009c23a8bdf0c32021458f80d1278a0272042c02717be003c00080170c62096c486842f0bde22dc08e835f004e003c04284b0823b2f7c32187f32146)))) (q (q (ReplayFast.packedGroup 6 0x3bbc2cd91f724160fdc1fe8501008e13e4232860d0d7224520bfc007048e022413f8129034a05fc3e4814d23fe0cfc19e86e282ff078c0bf899b23ea409c0ef417f83c638fc17691f6824b078c113805b1dfa01c4039806f029a1ec43e484050b820a0483c812880b7078c6a591ff136a393c3e4914500b60fdc71f411381560d8401140fb88ee21f417e403386c612fc219801280230d8c1b0835b006612fc25c827f0486126c219818908f203ec004903504e60a241459537035600443368113085a10dc1c6825101d6119444782c280670d8c1ad81b923f63d849798f1f040a09fc25e95370066084c092817f01c633fc05f82c102da570406f4125a5a6084c78f92f31ec209cc3858125036257040be82070f0238f40b682cb1e750b0674c8e9705963882109c0fd0e16050a019c36306b606e478f8f611106084c07e8363040a09fc1ad81b9110612f49798f1f05ba0b4c01942139cae3f0c1658ff28067220c6e68f1f25e63d8481a814304a60b0410980b1066e00ca169d5371e3e3d8444182d30582495407f42d391063734a9b8f1f25e640d4058833700664954109818c840b0d6c1b18361040a090e0c4870b048508160dc8361035603ec1ad92d31e3e4bcc7b08883206a0b040588337040a42a479e839f215d08166e684bd05ba00cc10980ea837309cc1b1836106b6126c0dc80070486062438584791b9a08140898d99044a18743f3895510f60bec17c80b505a60efc8e4420586c2001c1b1824306b606240dc8d9104e61c2ca09895510f654d417d41b9800e0d8c1ad82e70d4e0d2c23083610e0a11f410281d9047a52148989385001a40d407d811303720024a09830107fe25340748251218225a41a28b028603126c1a582e708c20d641ff88c285ff024c016404f809e26d48b091fe85ef3c3c72782edaa465512028c639236601442a742e78cd2509a0f8ca031c7e07c478042e185ce0b840fb81f51c650b9e7218f6f03e63c1216ec2dd097e3eba11bc237101e04ba172c0430082472216ecfc31cae07c478b42dbaafe080a168c45d005d0b0e1be81652b0d0af61e580b513b90aee0b481a502790ade0ed82811e9a0af47a142b58412043c1008295068d0aae21a8048830b103c103412182420374064802d055606140ba85b502ee04ea155c92100590aa623793468547247c4904095812a459a150c41f083a105c017803110d608aa14ec635034a0e2a05ec4552aae02f2000c00128650a6e0009580852700044c2402d800200b2148c001124d0a1600083e8850700042ae42818002310213fc001050109ee000953284ef0004444426f800256ea135c0012b5909a6000956e84cb000480c4261800239b212fc00126a9096e000931884b30004688425580022caa129c001168109460008af0849f000460b424d80022d2a124c0010aad09160008a888487000458242418002175211dc0010ba108e60008d2c846f000465f423580022f4a118c00119c108b60008d028457000468b422580022bf210ac001187508360008b6c84130004685420380023472100c001199d07f60008be883f7000469141d7800234ea0e6c001171907160008c28837f000461041bd800230ca0dcc001158506de0008b648363000464741ab80022baa0d3c00116a106860008cf0833b0004674419b80022d720cbc00116f506560008b78831b000458d418980022b6a0c3c001192d060e0008c0c8303000464f417f800232c20bec001194905a60008b3482c700046384159800231720a8c00118ad050e0008c4e827b00045fe412d8002318a095c00118c904960008bac824700045ed411d80022f1a08cc00117c5044e0008ab6821f000463540ff80022e7207ec00118ed03ee0008ad281eb00042ad40eb80022a9a073c001177503960008cc681c700045f740df800234ca068c0011a7d03362f38598819748fc11c40c188de107c9f140bd88923de205dc00117e2345c67e865f1a6902ae0008cdc810b17bc9ab4049805e00045148cfd000228a402481bd005a02ac0358085013502ae00087350fe62fc4000842f1112188456880bb021a32cca9880aa81770004444862115a2047c04d816f15120dfc66e409b80023122042c0011a76163c68b406b80022fc2024c001145234fc000802d19fa31e429881c72b7232ca01dd0451286419a013c001015e42ec01b81290bca2bac56d803b158612440248b05290201ac05d8027010a2b94716894d1d3a0b54390887f2abd01260008037025201244de8d9728da2bf2024c001009102160008aeb15e21034042406b8bca060ca3585670482492c04d844b019e01ac10493930b6e1ebc0398932815f02bc01b81290bca461a05dc62d07b60464089852b08be065a057c0010c0e00dc4c9409d800233f46dc8d348137520410a8f5b019e037a042c00115d62bdc57e9355137901ae0c1924b0bba206c10b81c5061101660008c9f2ba633a202bc00112bd009e000802715d500de7728a29000233f40078037093619ec0008057006e365402c805f0c5a447c96180b502ba0134033840f10f2075c3858d3280cf00046858d191b721c2c439405f800232ca02cc00f0f6e00da02bc00f006e1204722842b0c5a447ca4080cf25860c3c0b987b302a101360008c78806f0004007803718920004017881f0002003c087802f009a) (q (ReplayFast.packedGroup 6 0x134370865d013e513c3e4821d001a013a04fc09f0cb90626314828482ff048406c417782ee05e6090802282ef4c9413f415788de11e40c0414d829a0674236811c829b11a42398122802f005c118413b883a022417b41399c9a0bb4786413782ca02fc78692931d4104d61be827b26d100161b080050fde57b2002c7ab009a0d846b88135085a00147f490750f6604e409b81968273023c7d68f76826f0d846b88005026a10b47f481dd07fa13247d687b31eee4bcc8fb40c7818e06c209ac13506c2102c2649165000a35c43d98031011e0134adc805e826b102c1b084c922ca126c7288d710fda018c0cb841d006104960df813d083a0952056d0930e724252002c42d06c202b41b08005099103560d382530e2a0652063c70b19fd00161b080c701aa127c7288d712712112c227845108fe1004201834d130e02cc09281350eaa04dc0028139027606c467f870b1f5e3dd4a038fac827710747bb8f0f04ea05945d84139834e56e41294005930e1d340a0813f0082229c7d68004826f1fb40314135862a0e5c2da8138824b04fc177815701fb189453740e3a0de406c163909281ab127c99c40c786924862031c14302d203fc0ac952d01f90116017848f0155010e03180430ce200940714043a78a035402280e3018e010c0319131026a09fc1f180e7041a082414d8125097e4eb4ae3810e826b55fc0c6880f0469039e1268237040103560638030808b031c0219131278a035408e81a7025e08c40ce848f082a26b402281a081ab010c9e280c701aa06340db819b0cbe011410640d5a78a44c406380e7026a0f8c06a413584b643ca073c043278a44c406380e6824b0f8cacb40eb82ce0682073c0e7046a10e407f93ad2b8d038e075814b026a03ac6aa802f0216358c0638043024a029c071818d03360654117840d06fa4da410640e3814e43cc0718235101e08bc08c413581d63554017810b1ac609a2092c0a7023a08c40d38cff082a123411789ad034103ae02180eb018e06ac9e2825107c6203c11240c781b2031c6aa802f0216358c0218269014e01ac0cb822b01a210544d6822f00550366003802281ab067416d812280874efc06c81c10bca086c10b80430222035413e40d9838203648154107852a04ba07bc235046223ec10440d98f6a179432c87b526f2018c062c27f0045029e0538d55005d029e06c848f018a0a5c053805e818b01ac04980c481bf024c07340d9a26202aa064c48f05aa26dc07640c5805a355489880a70e6a1fcc4b7909d01531c2c02f40a79aaa1cd43f980011f6d01ce0d3841902d10186883800180c217c40004061805a01cc030836b06ce062402e80c908521fcc1508fca80bb3bfc24180d9047a05e40bb805c80e72a4c0c490bb00c201cc54980c880e70d74a7580dd0002029c054841706ba53ac85d80dd00c200042e3817f06d60d9c016848300e603148968629061a462c29d858d0b16161c1e683cb08be1f3c3e69087056e3e2a039c07301cd03160928417018a06f4101847b053d031620b846d095222b4457887f11222114a1882150402037c0d1829523120ad439c8f9481530d74a7590bb01ba0184000817f06ce029c1328125045a08d48c489ad0e0a44b410440a7a356379c3e6830d0f920532039c2951f1e1f347d040618002042c32080dd0a96146409d405d80e604ea000d187015204d409b808302fe0dac1ae836705d6047c0c48001048e224ca06826525be1fcc0cf805d1d663e8476f84b100c2029c45880f71082209c0fc88210189017696f80e502563ee4116400186ce02a409b8135005a01cc0c4835d0192017407280e7083e00043109345135a1c14896820081930d9c1ae812b01fe041c0008621268a059c382912d021d01761b380a9019206f424b8367026e04d401680730246188423d8189037207ec3f4829d10a2080c863805c837304d4a1440c9815204dc09a802d00e606241ae841f000206e4064850103fa46244d68705225a08e2064c54b0c7a075a039c4830192366c11e82a500e623c20dcc35d0002107c85d9259115a22bc86090c70fd207344d69413059208520c4c17f032d05162488ed6820f04ac07f80011dad02a60549187005902a68c380a881a707dc7a540a9890603240bf836b06ba0d9c06e813b021606240838145015210a43f98e5d1fe23e847e581f7057e05a2054c1b902ba06240748265024a45040f083b903ca034c095812d015204f20f2c18d1dae06da0f0cf470502560c7f4902a837306e40ef81968373062421487f3037107564d881d503ca07cc7a541d59ca607a471f41b99e3639747f88fa103e609340b48295033506268b182330a5905fe09091870be60482092c25f01ca125c0de41138ace15bc0cc408788fa2002038c7bd1cf5019e2489437243d011e02f91f3196900cea7e89a5118500460558113009a0d6c02f804706c600cc1b08007002233fc0d39255023a016e01b81e1025100461b180d1008e00cc00882751eee103c02d925500d5016e0cb83631b2a016ca54806680b70d8401b862d02524b0c0b981d50f05011e24d835b06c20d8c008803304fe12f40238007226206fc02b8086808f022413f8247008e352402d404784fe078c0448247024a05fc2f080072912011c3d887bd0a3614842e08e610b320a12023c1e30bc2091c0a6833700e2) (ReplayFast.packedGroup 6 0x3ae8e48e670331037e2648071220900de01b8128812308ec88b84de810b46a41244079a3b2006a02bc8512182055445688c88073393c7df81ed1e8d007e1b6801f0fe2008a016cd911d76076488a401f8fe2003e00f836d001e0da402f802d007211d4008807900d5011e96f82af00f656f4042821a801f004400781290c5a4b0c0b98437037500e6023804c803f00e431692c306d200e4240802d071e18b410c867100220d8c1b6815d003e05a4129825501e2015c379817b0ff61dac0da40578ce20954111827500220b5423a840b0e6e10b40cd401f86da00e4338802d071e0d8c048876b10061fec0ae8369090218b410c801101be015c25f84b5223e237c3c191d3013603c47138d771d8a007c48781ed0e220a9c76c851d0a71037e01c8671005a0e3c008836d083a1044092810f025a125c30e878107e20c5c094405780ae03c4769409182f600e202bc13d00ae024201cc02d08ea00441b480df01fe050c0b480390442188416a911d1086211c97f88e7025a03ac08787812b5e0c5c0b140eb81fe0da40a180bf0c42004416a84dd01f5037e06f8047805a09d41b48735008d037e0168475071e00441b4836d2bd23df406f8e492912548caa28f0922f603aa03cc0bf00f1037e09380df01fe01e40a140df8112094c0c68079a8e6514488e403981fe05940b4402d86da00e200dc07901a20db4017800100f203441b68157005a006c1b280ed01be123c25788af108a0bfc0359431032d037e0a880e5049a107c06f932d286103b603c80d106ca02ac016807901a20db400080ed02ba05d47728157091e12bc4578845206601aa076c07901a20db40178001005a006c30e807901a20db40ab8ee502320b541b280ed0322109c022813300d5064616a8ee502ae08d4116848f086a04ca076c119000201e4068836d003600b4076817580f2072406840ed89263b940ab861d02ea03fc20982a9137e03b421a87050eee22bc1e5887704e63644a9a947282eb187421a849305aa055c099d345095e537438288af0eee0af406541198002017a03cc0010152000402f8133014e098409982ff0002046400d861d0fce25340c880a7005a09bc16a889f06f601e44ab880d00d64cec0cb407988fa18743f3895510f64db405a891104e6254c4738431078a0f1c026873f0eee05d40ae872100f2136c2c284fd0ac6075a03cc53b1b46562c03c894483230c9439a81b88267000400d82ff002204cc053824f037a07340c190ef12ae2034a188255016600b421a81910db20a441c19327054506460538277037904ce00082ff0232006c30e802d02661244aac934515a25374457870517621ddc42281451b7e50c40ae80b504f2094a099c011005d048e0a1812b027a0b5c07f411988f611e45d8401b803601d61f1802a803706cc09180d1014e00b4000815700360e6c1018ee50231006e0d980750246034405382650502076c0998265037200b43c78bf71e8e3d4405987cd0f96064400d8097106506ce008802d086611f409180d1014e0004130802b1b321e3c13781b304e60f1c1bd805f03c201aa03ac12301a200b40008075002200ac6cc847d070610a43c783c704e606ce0358eb900bd01d6016812301a2029c0008075005e034408c839b00d606cc248813d0306095420f9072823305f408c82d70429048e016800106da0d940f480751126048a0d9c46f095e22bc422878f085218849a290330366350a0e1c035120d048e02281c3040607ec0de8123073606dc1078d5c838711bc02284af00560ab403540f783ae026c05587e9032d01d601680011b32070c03a8203021e08340ab841f01ed07a601681e91b3200aa0f4c001005a07a41cd802a83d30724015800106da055c1b2826504b612ac45790c700d6188428b41c986da00ba099c20d01ef080c10a8a77047101d6250865305e618048b690cb039204cc03a40278422461c21780270142008a013c437023e00bc205804d0046009c0f48007046a11b413484a9115e176407b40278046001c01341e98046129c003814d00d60884018804d0816008c041837d096222cc43788af218e2114456848d231238c48198d43143a227c37d816b02c202dc14c82cc804f129c013400f864a003a057c11f015d064e000832a803300640c941e7933647d20f2c61d0c4204620f0c47b12fa43ba0e0c78d08b506e61b8800106ed06ae2d485a50b463daa0d0cf650b52169c83e40ada10a02b4842873b0e7a426a0cac5290a8a1d820bbc19502ee07c20cac2e11e6a07a40f68e3882ff15ac270916882ef079c0f781eb1c7505b631c936680e703bc03981b6822b0fec08a40cb90ee2114065411d9ce6415208bc031005605b403540ef81de107c20e819c81df04ac20d815881d703ac0c681a702da0832075c29b01d6047204cc007006203bc08f809881df027c055811f083611a453b81290922286c45690c101e20c9c125822b033e1e94815409f800e00c2027c1770242008c0bf804d009e027c08b8011097e0d6c115809b052a03c40779456822f42ec04f804f009a05fc23f819509360b7c04d8437045600c40358189081e44246fe8dff10a2119491c8117210e075a0cac09f045602ac0268121004605fc027809f086e026c14a80f11dea03be2078030813f42ec23f891d02fe03bc142404fa9b225c41ad8177097e))) (q (ReplayFast.packedGroup 6 0x77c01c814f1336001c075813d03b60f44078807c818b19c400a811f006e03143dc81da818b3d1405fd1d9023e005401b8021011204a433882ba80fb4774191950100fa3b3c9158ed48177476408f8015006e008404481290bd603640ac84c7021d00562f094290176447c067815f0902237c00a8338817702ec24088df02be476408f80d90225007e00f84bf018902ee88f80cf0902237c04181708073020c01c81eb01a5021604284fa8127006c008801f0bad020614081fe8007000c21680930ce20204027802105d20324011809f017204ec0264081800619c4035805f0102029c92a8022803b01ac879809e8007039ca52801d0176000c011846f008a12bc45780f3108a447402f40bb81ce08bc049400381ce024c0208003033a08bc06c4003803a039c0498003036e01ac1d3884910f644c411780e500d6055c0c08023017e13749b6401d81ce024c250871b0c8224d48b681110eca0a32001c003012617bc00e88bf01ce00dc02b82d08007000c04985ef003a036445f8037029a01ac01180bb017e017a05dcd43108a22bc424887b0c420114018802f0156017c254843d03a5000e00180938176024c073c0d1014e1fcc06240bb8126034405380d90ce20a12049c0ff023e002400786848013008c04f80e7012602ec0048041040601ac9e281290ae60422073c0e7005503ce020806a81cf024c28581968177002406c8093005e44c411580e726fa00aa049c0d90062036401180af012601ac05d8203026a08b205dc09301b2008c05780ba8127040406c8023015e01ac049861f01fa067409790b901e5024e03582030402079485c809281fb008c05780fc820350e4004c0d900120a1207ed57f00d500260178023015e026c0118099001103ce02b81b08127015c0be4041a54e010404980d88083052c02040e182d2069c13a825280ef06ac0d0404181e64a9c081810b0ce210e425080410c5a0404ac2897701fa3d6c25980e108960a3416781d50c121eec0ad840900ee0c2207ed2a70206042c3388439094201040809585004603f412b8e9101c2474a07ec0fd09d2054a07ed2a70206042c338843909420104080862d2176073c29787cd018a06541b7833d1c960132020d2a7004601047ad80fd00da166a085c62d2176073c33892a701e603bc07c8f7681e742ec95380f2820719c408180af004504063e586f30189010609880411e42095a07ed0cb04ae180411f8e611d2103e602f804d04ea00c2079c671004602bc316825302d2073c0d382750a8e3dd2065c5370a5102e607c806a816b006c7d740ad8eba02b4068408b88924c2a03ccf1f25da0454975401b9526006a02ac079256100d63d291ac801701ac02b810b001603643108277071e11b41e88221048a017c04d81d72b6e05bc86091910d4a453400081af035a109c01a80ab22aa0b5407994dd028a22bc44f877701961d9c0e14035803602d2005c0d90036001c0858277071e01ac2368035052e56dc068800b050d00d602b805e80170884133862107a2211486390331a86436c3f3815d006a02e417a82f10eee022c7ba889f04c605243b38381102622ec46d800b1b3e03d402a907722a21ab4080818a80af015c07e810b9126036207fc893004503f64498023004a1c6c92b828480af015c07e827700d611b42578145115e176408b40fd84ee01ac23681bf2afe30fc07dc5d9294d015e02b848300d60364090813d04aa496437a88ae80af01ac06c80dd043e036400d812104ee015c010804d01ee107c1f189ad005503e60b2809e81db0c9400884d0819b355401140c9814e1d8c06840a588fe008c00d8dc88103034400f868480cf09d43864051814e014423d81e30502006c03381c501020a1461f81672676263c42287050e1622bc0c190b301ba41040de813d049e4eb42198a5a8103029c0f183e30501019e0d1822a80a308d40d181cc809757b4016c2810dad00a686d9413223a0292010c02100122cbc08d8b4d0052012c58f402980122cbc9538196804303ec0cb80210fd62df2010c009165e065c31d90cb08b2440c95c82290e6a153c07e8051230e3aec90e85ae80030004014819700122cbc31291cb216218ec0768b692572432c12e845309422d6c43485e90bbe22f4436400180422df40048b2f22622d340768b6900022d142358197129e22bc863802904ba2d6c8778b1e805300240858b2e804300245978081032d00060048b2f00020374479400981da2da40048b45032e11bcaac88af218e3e9c58f94e90e0a56c430e82d916e100260148b7d00122d340768b69166e11ac0cb8067163e00b4554802101f22dda033c009169a012e0768b690b3e065a016c0ed16d2065c06d809316aa10649af80c8805300245a680ed16d22cdc38582d70c562c7c554809316aa1064064400981da2da459b846b05d612440cb802900962df41bc870b05ae2b449f08009163e17dc30e88af218a2dc4863863901d213ac3f1802d0a9e1ddcadc827116aa13bc0c780cc809703b45b4846b032e18e4a9580e90096019c5bb4029832e03b45b4849100522c7c16b816d16f902d6310846b092255649a288af0e0a21145ac80b505ea14f46bf8f74805303b45b48b3705d6065c31280db01263d6c0e78b5502ba09d47ba836516fa1c2c15988af10ee222c01440fba356065a076d1d9032d) (q (ReplayFast.packedGroup 6 0x13243de83c90f621f2497a804f0a36000404b91410b8200d201ec01b296100de01c80370012001c0524037803a004401b803d0f96004a01ec0370012004423f802d000e008c00d806101ba02f201bc011000e008c00d8087086601c42644035800e008c00d83dd00ee096200bc01d0fe5002601692ed000e008c00d8039006e00d47f48f7500121f2c3e487bd002e037c07c4017800e008c00d8dff1bfa00b49768f7500d6020c00e8017243210141ff819f00c603844cb8030802f00b400e80d1000e008c00d80171ec60f74028819a802f000403781db22820f2ca6d8284801300b497680070046006c7ba80351fd200dc01c907526421f143e7842d08660024142801729b623dc08e4035805a4bb4003802300363dd401a94070a3600f482a909f211241fc35e8069010900f601685230a42001c011851b00361ef43d8803d2092411c825905120a6168c01f8577012100d601692ed000e008c00d8f75081600e400e8041006a0ae482a87bd20a20e74063847d1cf61302020c02d25da001c011801b1eea413c01ec2b9009900ee0039373004500e600e800e806f00b431680070046036c290853a805b00b40264035800e007406880230e16064c0a1402d800e008c00d803d1f1a3e8c15f8e4c804b006c0a0401d803a001c0118343004a00440038023004a007402e8057005d0076012801d000e008c00d802d0022013401b91af006a00e48b1803b0082374436882e3015901062f0852c8077006c37382331ba2050201ac7a508520e0c01d86f3006a39ac22492eb0bc2070201bc04d005a009400e80110852001c011801b006e00ec3798e6b0142002c017403b9b22458c01d8529205e00348b0403b9be24baa01bc04d005a009400e80110852001c01187350002006c7ba8037058e0b1401d91630de639f4841907b1ba253fc36890970ec203d446d88e1232a44846a38f691b3a0f2c79987bf211607d42d18240807700940038023003601340168011007310a437984d8806f00b401280110852001c011801b1f4500b6012801d000e008c008802d004a01cc01c8037004a00740038023003606040ce95b900ce363c4418f1f1ec249f42974039804a002a01bc0250256002c00e8025000e0044011802d94ce030c0244029a6e601aa013c001013600c40b781ca804b001c011801b262e001c01181c70686013402f8031000e008c00d95b8803b001c01186b7000e008c082800700460014005800700460014017401580364a42005c00f0002026c0cb804d018222bc863846f083e29dc0eb801100160f7c04e400b8022001c011832f0015004600380230036003c35b94eb05263e32007c7f30029002600080808007001c0bc40018012003c00080150f9a001c0118003003609947d14009800e008c000801b0f46082ca064001800e008c0048d5500010026008843500110006003802300220104035847b22620114205802f095a22bc00089ad0bb200aa008c01d000e008c898800900220114001801b008201ac23d8025004e013426c8e6b008601e40aa88af095a00ba013d12f25be14b2012c01d000e008c05380d1000644c400d802513524cfc89792df01961d72012c007004600240088003003a006c1328333009a24dc26c812100f100760038023014e1bcc0684015800e008c00d8fb68023006c85e40098012001c01180a706860342004c041000e008c007800900860122004c007004644c4007800304f6029c00d843920d2002438680e1002200eca5c82831de900260048158802344c4001804100d6188402c801704b63ab40838158801f001c066400980060104035862108f608848988143025a05440b482d52b29001e0088009001e4c8c0088009002a003c00387ed0e32009200ac015004202e4003809f00d60044004800f023e04dc09c8089028500560088009001e4c8c004811f003a00541728026802b0044004800f002a3932013c0a300da01bc2f094e2803b0044004800f0fda19c40254009805e004408f80090e6a001c01c803704f611bc25488ad115e2114863809f003a088c04c8267004217bc057806b0c4240cc6a1911d02d6058405b941321b628743478777073220c40a386fb08461c3c01389251c923f543a0401d813e00dc008873508de00e4003827b095222bc8638845115a224408f8009048a026c115804100d6007411090331a864474a0990db004209b4046816b016e1a3c3bd81290df600b43cb8028806f016c057806b007200da02dc0030022008404c809a807309dc0018268806f11bc008811f01f60022016c845206608840b0808d144222e437d80650e1e24a43a240258022003c38d919d03a20a3c045401180220084012802d004a10dc08f805b00d500b602780d124aa017a00fc0f91ee900460128037003e00b4008809b000e078c05c8f0d000612743118ee880230044016801f013e01ac08f803702520e9c42188910136000c11581a910ca0132016c007003e027c05c806b023e00dc09481e3048e069401680110c4228da016cf4503ce3c3200fc03703c619c400f8039005900de01b87a503c601f405c806b0c7a001c142818928be159c2ed87770dc901f60128039803e1ee201bc007006208ac4078074803f007c2f88627003f42ec0494015823e19c404191d9002a00dc0108089017602fc0628011003e) (ReplayFast.packedGroup 5 0x3230e0002001c5f1000300e4007800700464dcc14283e30006078c00084a700150006017800d0006078c0008007004600140048843218203da004c009001a001c011860300d6003c00183a700610036006800303c60004008828104d6003c00180070046009c014400f803a003c219800700464dcc035800901ba004c001801d01a2000400d8061027e4bd4229848b01d2014400b80150279005e0048483288e092a00ac0030002001c011801b049e516c0e2401381da00dc004c01d01a202a400980070046043400181e30012007400d8017002a036c01a8011086657a49c580630e620504a7e9192802b001c01180150025005e00380230026043400d813f000e008c00d8013002e00d47418010802f001c011801d002e0b9c00d8013021a000c00480d100320d4c838854d00fe03bc00288c280330074003802301b60a1406b8017002602cc086910f00321a8c0bf84568033001c011810d0049005e00380b50045004e01c803b00d6017c00e80d10006078c00090ef0e1625344c790c102ce01d407b400d8002026a001c0210006001c061802280070034010842f0026005c0018009003a034400080070046006c091907521320b2c0508e7e802701ac00e80d1000e008c002804f00aa00c4055805f2bc20132006c00d004201ac003802300260064008804f26de007c00480070046006c09681870462077405895b8803f001c011801b005617bc029801e805703e40268031030a00aa00cc4370021004e0038023002610dc1554013800e008c0908011009a0024003802300364c8400982b125be4dfc0238669043611f488287bf0b21003600480070046006c0088021086e179400694e1009a004e0508e6a801b00340038023003a004402785e5086e002400d936f011e01340ee80e305ce00ca006c01d0022013c05480d0801300b400486cb003a001c011801b0072003424c8005085a459ca158e51007a006400986cb2856374401f8020807b232c3d88680801b00e400480070046006c97c9333093600f47d98041010e0032020c01d000e008c00d869b0dfe1c7a006c0090d96230c006803d205e01ec7e3802d003a034400380230036006403180d5007e01447a8403f8f921f2c0bb403d80121b2c461800d25f200e4003802309a603742df4037800e008c00d949f002100b60038023005a04340168233001100b600486cb000e008c00d802d012a0502016c02d006b001c0118005003a00f2016c0090d96004401684370f9200ca016c0070046004400d9320801300b401b86a1007210cc00380230036021c22980090906)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38632 : (runProg 6 (evenMask 217) (s38632,get4 s38632 0) p38632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h62 h63 h64 h80 h84 h100 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u103 (R u102 (R u100 Z2057 100) 102) 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s38632 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3324,(R (R Z7486 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z591 u16 16),(R (R (R Z4311 u63 63) u84 84) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1408,(R (R (R Z5207 u63 63) u84 84) u127 127),Z1408,Z1408⟩,⟨(R u109 Z2313 109),(R (R Z6490 u24 24) u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z139,Z3540,(R (R Z7660 u24 24) u104 104),Z139⟩,⟨Z908,(R (R Z4691 u63 63) u127 127),Z908,Z908⟩,⟨(R u93 Z1529 93),Z5424,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2518 113),Z6832,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3758,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1122,(R (R Z4888 u63 63) u127 127),Z1122,Z1122⟩,⟨(R u103 (R u100 Z1796 100) 103),Z5656,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R u113 Z2720 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z497,Z4074,Z497,Z497⟩,⟨Z1278,Z5058,Z1278,Z1278⟩,⟨Z2158,Z6158,Z2158,Z2158⟩,⟨(R u62 Z2965 62),(R (R Z7405 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3373,Z7512,(R u65 Z29 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4398,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1437 u60 60),Z5242,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6714,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u100 Z185 100),Z3591,(R (R Z7687 u24 24) u64 64),(R u100 Z185 100)⟩,⟨Z955,Z4740,Z955,Z955⟩,⟨(R u93 Z1591 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2552 113),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z354,Z3799,Z354,Z354⟩,⟨Z1146,Z4922,Z1146,Z1146⟩,⟨(R u100 Z1860 100),(R (R Z5737 u63 63) u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2787,Z7205,Z2787,Z2787⟩⟩,⟨⟨Z515,(R Z4126 u84 84),Z515,Z515⟩,⟨Z1327,(R (R (R Z5087 u63 63) u84 84) u127 127),Z1327,Z1327⟩,⟨Z2193,(R Z6289 u64 64),Z2193,Z2193⟩,⟨(R u124 Z3033 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3434,Z7555,(R u65 Z62 65)⟩,⟨(R Z720 u80 80),Z4470,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1473 29),Z5298,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6766,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z264,Z3637,Z264,Z264⟩,⟨Z998,Z4777,Z998,Z998⟩,⟨(R Z1653 u80 80),(R (R Z5531 u63 63) u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2590 49),Z6957,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3855,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1182,Z4961,Z1182,Z1182⟩,⟨(R u102 (R Z1975 u101 101) 102),Z5954,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7293 u16 16) u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z545,Z4174,Z545,Z545⟩,⟨Z1352,Z5116,Z1352,Z1352⟩,⟨Z2239,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2239,Z2239⟩,⟨(R u124 Z3091 124),(R (R Z7438 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,Z7612,(R u1 Z100 1)⟩,⟨Z830,(R (R Z4551 u63 63) u127 127),Z830,Z830⟩,⟨(R u93 Z1496 93),(R Z5357 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2494 49),(R Z6794 u24 24),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3692,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1076 93),Z4814,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5593,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2652 u36 36) u60 60),Z7082,(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩⟩,⟨⟨Z465,Z3980,Z465,Z465⟩,⟨Z1235,Z5005,Z1235,Z1235⟩,⟨Z2083,(R Z6028 u64 64),Z2083,Z2083⟩,⟨(R Z2891 u104 104),Z7323,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z564,(R (R Z4250 u63 63) u127 127),Z564,Z564⟩,⟨Z1375,Z5172,Z1375,Z1375⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6350,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R (R Z7464 u16 16) u80 80) u104 104),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3331,Z7490,(R u1 Z12 1)⟩,⟨Z599,Z4322,Z599,Z599⟩,⟨Z1412,Z5215,Z1412,Z1412⟩,⟨(R u109 Z2318 109),Z6520,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z158,Z3563,(R (R (R Z7666 u24 24) u64 64) u104 104),Z158⟩,⟨(R Z930 u84 84),(R (R Z4705 u63 63) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1552 u126 126),Z5432,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2524 49),Z6863,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z334,Z3762,Z334,Z334⟩,⟨Z1132,(R (R Z4900 u63 63) u127 127),Z1132,Z1132⟩,⟨(R u100 Z1800 100),Z5687,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u62 Z2743 62),(R (R Z7188 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z501,Z4096,Z501,Z501⟩,⟨(R u93 Z1292 93),Z5066,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2170,Z6206,Z2170,Z2170⟩,⟨Z2982,(R (R Z7409 u16 16) u80 80),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3385,(R Z7521 u64 64),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4420 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1443 124),Z5253,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6734,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3596,(R Z7726 u64 64),(R u1 Z200 1)⟩,⟨Z979,(R (R Z4750 u63 63) u127 127),Z979,Z979⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5493 u63 63) u127 127),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2556 113),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3813,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1161,Z4931,Z1161,Z1161⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5746 u63 63) u127 127),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u103 Z2819 103),Z7213,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z522,Z4134,Z522,Z522⟩,⟨Z1332,Z5095,Z1332,Z1332⟩,⟨Z2209,(R (R Z6298 u16 16) u80 80),Z2209,Z2209⟩,⟨(R Z3051 u127 127),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u104 104),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3455,(R Z7569 u24 24),(R u65 Z66 65)⟩,⟨Z741,Z4492,Z741,Z741⟩,⟨(R u93 Z1484 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2457 u16 16),(R (R Z6779 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z276,Z3644,Z276,Z276⟩,⟨Z1005,(R Z4784 u84 84),Z1005,Z1005⟩,⟨(R Z1657 u80 80),Z5538,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2604 113),Z7057,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3866,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1187,Z4973,Z1187,Z1187⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R Z5970 u16 16) u80 80),(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨Z2868,(R (R Z7298 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z550,(R (R Z4188 u63 63) u127 127),Z550,Z550⟩,⟨Z1356,Z5123,Z1356,Z1356⟩,⟨Z2243,(R (R Z6326 u16 16) u80 80),Z2243,Z2243⟩,⟨(R u124 Z3095 124),(R (R Z7442 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3503,(R (R Z7635 u24 24) u104 104),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4652,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1501 29),(R Z5397 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),(R Z6805 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z300,Z3715,Z300,Z300⟩,⟨Z1091,Z4831,Z1091,Z1091⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5603,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u100 Z2660 100),Z7088,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z475,Z4028,Z475,Z475⟩,⟨Z1242,(R (R Z5011 u63 63) u127 127),Z1242,Z1242⟩,⟨(R u109 Z2115 109),Z6062,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2908 49),(R Z7337 u24 24),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z569,(R Z4258 u84 84),Z569,Z569⟩,⟨Z1383,Z5178,Z1383,Z1383⟩,⟨(R u124 Z2280 124),Z6378,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7469 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3340,(R Z7500 u64 64),(R u65 Z21 65)⟩,⟨Z611,Z4346,Z611,Z611⟩,⟨Z1416,(R (R Z5221 u63 63) u127 127),Z1416,Z1416⟩,⟨(R u109 Z2324 109),Z6562,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z166 u36 36),Z3572,(R (R Z7672 u24 24) u64 64),(R Z166 u36 36)⟩,⟨Z934,(R (R Z4718 u63 63) u127 127),Z934,Z934⟩,⟨(R u29 Z1556 29),(R (R Z5442 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2528 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3767,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1136,Z4908,Z1136,Z1136⟩,⟨(R u100 Z1846 100),Z5693,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u102 Z2763 102),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z505,Z4105,Z505,Z505⟩,⟨Z1309,(R (R Z5072 u63 63) u127 127),Z1309,Z1309⟩,⟨Z2182,(R (R Z6234 u16 16) u80 80),Z2182,Z2182⟩,⟨Z2992,(R (R Z7413 u16 16) u80 80),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3408,Z7527,(R u1 Z38 1)⟩,⟨(R Z692 u16 16),Z4442,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1451,Z5262,Z1451,Z1451⟩,⟨(R u45 Z2383 45),(R Z6747 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3616,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z984 u84 84),Z4755,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5499,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2576 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z380,Z3827,Z380,Z380⟩,⟨(R Z1171 u24 24),(R Z4940 u84 84),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z5842 u63 63) u127 127),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u103 Z2832 103),(R Z7231 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z531,Z4142,Z531,Z531⟩,⟨Z1341,(R (R Z5101 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2223,(R (R (R Z6304 u16 16) u24 24) u80 80),Z2223,Z2223⟩,⟨(R u124 Z3083 124),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,(R Z7575 u24 24),(R u65 Z70 65)⟩,⟨(R Z748 u16 16),(R (R Z4511 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1488 93),(R (R (R Z5326 u63 63) u84 84) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R (R Z6785 u16 16) u80 80) u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u102 Z283 102),Z3651,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1014 u24 24),(R Z4793 u84 84),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5568,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2614 113),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3875,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1196,Z4986,Z1196,Z1196⟩,⟨(R u103 (R Z2029 u101 101) 103),(R Z5984 u24 24),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z2875,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z556,Z4206,Z556,Z556⟩,⟨Z1360,Z5132,Z1360,Z1360⟩,⟨(R (R Z2263 u36 36) u60 60),(R (R Z6334 u16 16) u80 80),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u124 Z3099 124),(R (R Z7451 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3521,(R Z7639 u24 24),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4669 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1505 29),(R Z5403 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2510 113),Z6811,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z308,Z3729,Z308,Z308⟩,⟨Z1105,Z4844,Z1105,Z1105⟩,⟨(R u102 Z1756 102),Z5633,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u124 (R u100 Z2668 100) 124),(R Z7094 u64 64),(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩⟩,⟨⟨Z483,(R (R Z4048 u63 63) u127 127),Z483,Z483⟩,⟨(R Z1249 u84 84),(R (R Z5041 u63 63) u127 127),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u109 Z2128 109),Z6094,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2933 113),(R Z7352 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z579,(R Z4286 u84 84),Z579,Z579⟩,⟨Z1394,(R (R Z5186 u63 63) u127 127),Z1394,Z1394⟩,⟨(R u124 (R u100 Z2285 100) 124),(R Z6404 u24 24),(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨Z3310,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3355,(R Z7506 u24 24),(R u65 Z25 65)⟩,⟨Z615,(R (R Z4367 u63 63) u127 127),Z615,Z615⟩,⟨Z1424,(R (R Z5234 u63 63) u127 127),Z1424,Z1424⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6630,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u100 Z176 100),Z3582,(R (R Z7677 u24 24) u64 64),(R u100 Z176 100)⟩,⟨Z944,(R Z4735 u84 84),Z944,Z944⟩,⟨(R u93 Z1580 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2532 49),Z6911,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3793,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1142,Z4915,Z1142,Z1142⟩,⟨(R u100 Z1853 100),(R (R Z5704 u63 63) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2773,(R (R Z7200 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z509,(R (R Z4119 u63 63) u127 127),Z509,Z509⟩,⟨Z1317,(R Z5081 u84 84),Z1317,Z1317⟩,⟨Z2186,Z6266,Z2186,Z2186⟩,⟨(R (R Z3021 u60 60) u63 63),(R (R Z7417 u16 16) u80 80),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3422,Z7533,(R u1 Z42 1)⟩,⟨Z696,Z4454,Z696,Z696⟩,⟨(R Z1460 u84 84),Z5292,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6753,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z255,Z3620,Z255,Z255⟩,⟨Z991,Z4764,Z991,Z991⟩,⟨Z1643,(R (R Z5520 u63 63) u127 127),Z1643,Z1643⟩,⟨(R u49 Z2586 49),Z6949,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3843,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1177,Z4953,Z1177,Z1177⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),Z5853,(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,⟨Z2843,(R Z7265 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z541,Z4164,Z541,Z541⟩,⟨Z1347,Z5109,Z1347,Z1347⟩,⟨Z2235,(R (R Z6310 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u124 Z3087 124),(R (R Z7434 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3467,Z7582,(R u1 Z90 1)⟩,⟨(R Z772 u80 80),Z4534,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1492 93),(R (R (R Z5339 u63 63) u84 84) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6790 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z287,Z3670,Z287,Z287⟩,⟨(R u29 Z1056 29),Z4800,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5576 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2626,(R (R Z7075 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z452 65),Z3879,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1200,Z4995,Z1200,Z1200⟩,⟨(R (R (R Z2053 u36 36) u38 38) u39 39),Z6006,(R (R (R Z2053 u36 36) u38 38) u39 39),(R (R (R Z2053 u36 36) u38 38) u39 39)⟩,⟨Z2884,Z7311,Z2884,Z2884⟩⟩,⟨⟨Z560,Z4231,Z560,Z560⟩,⟨Z1368,Z5142,Z1368,Z1368⟩,⟨(R u100 Z2270 100),(R (R Z6344 u16 16) u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u124 Z3103 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3530,(R Z7653 u24 24),(R u65 Z127 65)⟩,⟨Z901,Z4676,Z901,Z901⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R Z5411 u63 63) u84 84) u127 127),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2514 113),(R Z6818 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3735,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1117 u24 24),Z4855,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R Z5642 u63 63) u127 127),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u49 Z2687 49),(R Z7112 u24 24),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z491,(R Z4058 u84 84),Z491,Z491⟩,⟨(R Z1253 u84 84),Z5047,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2151,Z6114,Z2151,Z2151⟩,⟨(R u62 Z2952 62),(R (R Z7401 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4294 u84 84),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1401,(R Z5197 u84 84),Z1401,Z1401⟩,⟨(R u45 Z2301 45),Z6436,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3319,(R (R Z7481 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3325,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z4 1)⟩,⟨Z593,(R (R (R Z4312 u63 63) u84 84) u127 127),Z593,Z593⟩,⟨Z1409,Z5209,Z1409,Z1409⟩,⟨(R u109 Z2314 109),(R (R Z6492 u24 24) u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z141,Z3542,(R (R Z7661 u24 24) u104 104),Z141⟩,⟨Z926,(R (R Z4692 u63 63) u127 127),Z926,Z926⟩,⟨(R u93 Z1531 93),Z5425,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2519 113),Z6833,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z331,Z3759,Z331,Z331⟩,⟨Z1124,(R (R Z4893 u63 63) u127 127),Z1124,Z1124⟩,⟨(R u103 (R u100 Z1797 100) 103),Z5658,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R Z2731 u101 101),Z7174,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z498,Z4077,Z498,Z498⟩,⟨(R u93 Z1281 93),Z5060,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2159,Z6170,Z2159,Z2159⟩,⟨(R Z2970 u60 60),(R (R Z7406 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3375,Z7515,(R u65 Z30 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4402,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1439 u60 60),Z5243,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2356 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3593,(R Z7717 u64 64),(R Z188 u84 84)⟩,⟨Z959,Z4744,Z959,Z959⟩,⟨(R u93 Z1593 93),Z5488,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2553 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z357,Z3800,Z357,Z357⟩,⟨Z1147,Z4925,Z1147,Z1147⟩,⟨(R u100 Z1864 100),Z5738,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2810 u39 39),Z7208,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z518,(R Z4128 u84 84),Z518,Z518⟩,⟨Z1328,Z5088,Z1328,Z1328⟩,⟨Z2197,(R (R Z6293 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u124 Z3034 124),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3451,(R Z7556 u64 64),(R u65 Z63 65)⟩,⟨(R Z721 u80 80),Z4486,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1474 29),Z5299,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2435,Z6768,Z2435,Z2435⟩⟩,⟨⟨(R Z269 u38 38),Z3639,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z999,Z4779,Z999,Z999⟩,⟨Z1654,Z5535,Z1654,Z1654⟩,⟨(R u49 Z2591 49),(R Z6958 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3856,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1183,Z4962,Z1183,Z1183⟩,⟨(R u103 Z2021 103),Z5958,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7294 u16 16) u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z546,Z4176,Z546,Z546⟩,⟨Z1353,Z5120,Z1353,Z1353⟩,⟨Z2240,(R (R Z6321 u16 16) u80 80),Z2240,Z2240⟩,⟨(R u124 Z3092 124),(R (R Z7439 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3498,Z7618,(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4552 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1497 93),(R Z5358 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2496 49),Z6795,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3696,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1077 93),Z4819,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1736 u36 36),(R (R Z5597 u63 63) u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2653 u36 36) u60 60),Z7084,(R (R Z2653 u36 36) u60 60),(R (R Z2653 u36 36) u60 60)⟩⟩,⟨⟨Z466,(R Z3986 u84 84),Z466,Z466⟩,⟨Z1236,Z5006,Z1236,Z1236⟩,⟨(R u45 Z2084 45),Z6034,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2892 u104 104),(R Z7332 u24 24),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z565,(R (R Z4251 u63 63) u127 127),Z565,Z565⟩,⟨Z1380,Z5173,Z1380,Z1380⟩,⟨(R u100 Z2277 100),(R Z6356 u24 24),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R (R Z7466 u16 16) u80 80) u104 104),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3335,Z7491,(R u1 Z18 1)⟩,⟨Z600,Z4328,Z600,Z600⟩,⟨Z1413,Z5216,Z1413,Z1413⟩,⟨(R u109 Z2320 109),(R Z6532 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z163 u36 36),Z3564,(R Z7667 u24 24),(R Z163 u36 36)⟩,⟨(R Z931 u84 84),(R (R Z4706 u63 63) u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1553,Z5436,Z1553,Z1553⟩,⟨(R u49 Z2525 49),Z6864,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3763,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1133,Z4904,Z1133,Z1133⟩,⟨(R u103 Z1808 103),Z5688,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u62 Z2749 62),(R (R Z7189 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z502,Z4097,Z502,Z502⟩,⟨(R u93 Z1293 93),Z5067,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2176,Z6210,Z2176,Z2176⟩,⟨(R u124 Z2986 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨Z35,Z3393,Z7524,Z35⟩,⟨(R u109 (R u93 Z663 93) 109),Z4422,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1445,Z5254,Z1445,Z1445⟩,⟨(R u109 Z2362 109),(R Z6736 u24 24),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3613,(R Z7731 u64 64),(R u1 Z207 1)⟩,⟨Z980,Z4751,Z980,Z980⟩,⟨(R (R Z1628 u24 24) u64 64),Z5494,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3814,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1167,Z4932,Z1167,Z1167⟩,⟨(R u100 Z1868 100),(R (R Z5749 u63 63) u127 127),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2820,Z7220,Z2820,Z2820⟩⟩,⟨⟨Z524,Z4136,Z524,Z524⟩,⟨Z1333,Z5096,Z1333,Z1333⟩,⟨Z2211,(R (R Z6300 u16 16) u80 80),Z2211,Z2211⟩,⟨(R u124 Z3079 124),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3456,(R Z7571 u24 24),(R u65 Z67 65)⟩,⟨(R Z745 u16 16),Z4494,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5309 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6780 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u102 Z277 102),Z3645,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1009,(R Z4787 u84 84),Z1009,Z1009⟩,⟨(R Z1658 u80 80),(R (R Z5541 u63 63) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2605 113),Z7062,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3868,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1191,Z4974,Z1191,Z1191⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R Z5972 u16 16) u80 80),(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨Z2870,(R (R Z7300 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z551,(R Z4190 u84 84),Z551,Z551⟩,⟨Z1357,(R (R Z5126 u63 63) u127 127),Z1357,Z1357⟩,⟨Z2246,(R (R Z6328 u16 16) u80 80),Z2246,Z2246⟩,⟨(R u124 Z3096 124),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨Z113,Z3505,(R Z7636 u24 24),Z113⟩,⟨(R u113 (R u65 Z866 65) 113),Z4654,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1502 29),(R Z5398 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),(R Z6806 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z302,Z3716,Z302,Z302⟩,⟨Z1095,Z4833,Z1095,Z1095⟩,⟨(R u100 Z1753 100),Z5604,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u124 (R u100 Z2662 100) 124),Z7089,(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩⟩,⟨⟨Z476,Z4032,Z476,Z476⟩,⟨Z1243,Z5036,Z1243,Z1243⟩,⟨(R u109 Z2116 109),Z6074,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2921 113),(R Z7341 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z573,(R Z4262 u84 84),Z573,Z573⟩,⟨Z1386,Z5179,Z1386,Z1386⟩,⟨(R u124 (R u100 Z2282 100) 124),Z6384,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,⟨(R u124 Z3307 124),(R (R Z7470 u16 16) u80 80),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3349,(R Z7501 u24 24),(R u65 Z22 65)⟩,⟨(R Z612 u80 80),Z4350,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1418,Z5228,Z1418,Z1418⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6578,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩⟩,⟨⟨(R Z167 u36 36),Z3574,(R Z7673 u24 24),(R Z167 u36 36)⟩,⟨Z936,(R (R Z4720 u63 63) u127 127),Z936,Z936⟩,⟨(R u29 Z1564 29),Z5443,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2529 49),Z6887,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3769,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1137,Z4909,Z1137,Z1137⟩,⟨(R u100 Z1847 100),Z5694,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2764,(R (R Z7195 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z506,Z4106,Z506,Z506⟩,⟨Z1311,(R Z5073 u84 84),Z1311,Z1311⟩,⟨Z2183,(R (R Z6236 u16 16) u80 80),Z2183,Z2183⟩,⟨(R Z2997 u126 126),(R (R Z7414 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3412,Z7528,(R u1 Z39 1)⟩,⟨(R Z693 u16 16),Z4448,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u124 Z1452 124),Z5263,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2386 45),Z6748,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z244 u101 101),Z3617,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R Z985 u84 84),Z4757,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5502 u63 63) u127 127),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2577 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z382,Z3829,Z382,Z382⟩,⟨(R Z1172 u24 24),(R Z4946 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u102 Z1967 102),Z5843,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2835 u127 127),(R Z7232 u24 24),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z532,Z4144,Z532,Z532⟩,⟨Z1342,Z5102,Z1342,Z1342⟩,⟨Z2229,(R (R Z6306 u16 16) u80 80),Z2229,Z2229⟩,⟨(R u124 Z3084 124),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3463,(R Z7576 u24 24),(R u65 Z71 65)⟩,⟨Z750,(R (R Z4512 u63 63) u127 127),Z750,Z750⟩,⟨(R u93 Z1489 93),(R Z5328 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2482 u104 104),(R (R Z6786 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z284,Z3661,Z284,Z284⟩,⟨Z1042,(R Z4794 u84 84),Z1042,Z1042⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5571 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2615 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3876,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1197,Z4987,Z1197,Z1197⟩,⟨Z2050,Z5986,Z2050,Z2050⟩,⟨Z2877,Z7307,Z2877,Z2877⟩⟩,⟨⟨Z557,Z4226,Z557,Z557⟩,⟨Z1362,Z5133,Z1362,Z1362⟩,⟨(R (R Z2266 u36 36) u60 60),(R (R Z6336 u16 16) u80 80),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨(R u124 Z3100 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3524,(R Z7641 u24 24),(R u65 Z118 65)⟩,⟨Z883,(R (R Z4670 u63 63) u127 127),Z883,Z883⟩,⟨(R u29 Z1506 29),(R Z5404 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2511 113),Z6812,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z314,Z3730,Z314,Z314⟩,⟨Z1113,Z4845,Z1113,Z1113⟩,⟨Z1765,(R (R Z5637 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u124 (R u100 Z2671 100) 124),(R Z7106 u64 64),(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩⟩,⟨⟨Z486,Z4050,Z486,Z486⟩,⟨(R Z1250 u84 84),Z5042,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2133,Z6102,Z2133,Z2133⟩,⟨(R u113 Z2939 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z580,(R Z4288 u84 84),Z580,Z580⟩,⟨Z1395,(R (R Z5189 u63 63) u127 127),Z1395,Z1395⟩,⟨(R u124 Z2287 124),Z6406,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7474 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3357,(R Z7507 u24 24),(R u65 Z26 65)⟩,⟨(R Z616 u80 80),(R (R Z4368 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1425,Z5236,Z1425,Z1425⟩,⟨(R u45 Z2333 45),Z6642,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z178,Z3585,(R Z7678 u24 24),Z178⟩,⟨Z945,Z4737,Z945,Z945⟩,⟨(R u93 Z1581 93),Z5457,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),Z6918,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3794,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1143,Z4916,Z1143,Z1143⟩,⟨(R u100 Z1854 100),Z5732,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u102 Z2776 102),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z510,(R (R Z4120 u63 63) u127 127),Z510,Z510⟩,⟨Z1321,(R Z5082 u84 84),Z1321,Z1321⟩,⟨Z2188,Z6270,Z2188,Z2188⟩,⟨(R Z3023 u60 60),(R (R Z7418 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3427,(R Z7538 u64 64),(R u1 Z43 1)⟩,⟨Z714,(R (R Z4466 u63 63) u127 127),Z714,Z714⟩,⟨(R u29 Z1468 29),Z5293,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2412 109),Z6757,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z258,Z3632,Z258,Z258⟩,⟨Z992,(R (R Z4767 u63 63) u127 127),Z992,Z992⟩,⟨Z1645,Z5521,Z1645,Z1645⟩,⟨(R u49 Z2587 49),Z6950,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3847,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1179,Z4955,Z1179,Z1179⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R Z5856 u63 63) u127 127),(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,⟨Z2846,Z7280,Z2846,Z2846⟩⟩,⟨⟨Z542,Z4165,Z542,Z542⟩,⟨Z1348,Z5110,Z1348,Z1348⟩,⟨Z2236,(R (R Z6313 u16 16) u80 80),Z2236,Z2236⟩,⟨(R u124 Z3088 124),(R (R Z7435 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,Z7583,(R u1 Z91 1)⟩,⟨(R Z773 u80 80),Z4536,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1493 93),(R Z5346 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6791 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R u102 Z288 102),Z3689,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u29 Z1057 29),Z4808,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1712,Z5577,Z1712,Z1712⟩,⟨Z2628,(R (R Z7076 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z455,Z3881,Z455,Z455⟩,⟨Z1229,Z4996,Z1229,Z1229⟩,⟨(R (R Z2054 u38 38) u39 39),Z6018,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨(R Z2887 u104 104),Z7314,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z561,Z4234,Z561,Z561⟩,⟨Z1369,Z5143,Z1369,Z1369⟩,⟨(R u124 Z2271 124),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3104 124),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3531,(R Z7654 u24 24),(R u65 Z128 65)⟩,⟨Z905,Z4680,Z905,Z905⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R (R Z5414 u63 63) u84 84) u127 127),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2515 113),(R Z6822 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3739,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1118 u24 24),(R (R Z4858 u63 63) u127 127),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R Z1788 u36 36) u39 39),Z5643,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u49 Z2688 49),Z7122,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z492,(R Z4059 u84 84),Z492,Z492⟩,⟨Z1254,(R (R Z5050 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2152,Z6130,Z2152,Z2152⟩,⟨(R u62 Z2953 62),(R (R Z7402 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4296 u84 84),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1403,(R Z5202 u84 84),Z1403,Z1403⟩,⟨(R u45 Z2302 45),(R Z6448 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3320,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3326,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z5 1)⟩,⟨Z594,Z4314,Z594,Z594⟩,⟨Z1410,Z5210,Z1410,Z1410⟩,⟨(R u109 Z2316 109),Z6510,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z146,Z3553,(R (R Z7662 u24 24) u104 104),Z146⟩,⟨Z927,Z4694,Z927,Z927⟩,⟨(R u93 Z1532 93),Z5426,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2521 113),Z6834,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z332,Z3760,Z332,Z332⟩,⟨Z1125,Z4894,Z1125,Z1125⟩,⟨(R u103 (R u100 Z1798 100) 103),Z5659,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨Z2734,Z7177,Z2734,Z2734⟩⟩,⟨⟨Z499,Z4078,Z499,Z499⟩,⟨(R u93 Z1286 93),Z5061,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2161,(R (R Z6174 u16 16) u80 80),Z2161,Z2161⟩,⟨(R u124 Z2975 124),(R (R Z7407 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3382,Z7516,(R u65 Z31 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z4418 u63 63) u127 127),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1440,(R (R Z5246 u63 63) u127 127),Z1440,Z1440⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6732,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩⟩,⟨⟨Z194,Z3594,Z7718,Z194⟩,⟨Z960,Z4745,Z960,Z960⟩,⟨(R Z1604 u127 127),Z5489,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2554 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z360,Z3810,Z360,Z360⟩,⟨Z1148,Z4926,Z1148,Z1148⟩,⟨(R (R u100 Z1865 100) u104 104),Z5739,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u103 Z2816 103),Z7209,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z519,Z4130,Z519,Z519⟩,⟨Z1329,Z5089,Z1329,Z1329⟩,⟨Z2198,(R (R Z6294 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u124 Z3035 124),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3452,(R Z7567 u24 24),(R u65 Z64 65)⟩,⟨Z722,Z4488,Z722,Z722⟩,⟨(R u29 Z1477 29),(R (R Z5302 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2440,Z6770,Z2440,Z2440⟩⟩,⟨⟨(R Z270 u38 38),Z3641,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1003,Z4780,Z1003,Z1003⟩,⟨(R Z1655 u80 80),Z5536,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2602 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z406,Z3857,Z406,Z406⟩,⟨Z1184,(R (R Z4965 u63 63) u127 127),Z1184,Z1184⟩,⟨(R u103 Z2022 103),Z5962,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R Z7295 u16 16) u24 24) u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z547,(R (R Z4186 u63 63) u127 127),Z547,Z547⟩,⟨Z1354,Z5121,Z1354,Z1354⟩,⟨Z2241,(R (R Z6322 u16 16) u80 80),Z2241,Z2241⟩,⟨(R u124 Z3093 124),(R (R Z7440 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3500,(R Z7622 u64 64),(R u1 Z102 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4649,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1499 93),(R Z5368 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2499 49),Z6799,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3708,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u93 Z1082 93),Z4821,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 (R u100 Z1749 100) 102),Z5601,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R (R Z2654 u36 36) u60 60),Z7085,(R (R Z2654 u36 36) u60 60),(R (R Z2654 u36 36) u60 60)⟩⟩,⟨⟨Z471,Z4022,Z471,Z471⟩,⟨Z1237,Z5007,Z1237,Z1237⟩,⟨(R u45 Z2096 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u49 Z2895 49),(R Z7334 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z567,(R (R Z4252 u63 63) u127 127),Z567,Z567⟩,⟨Z1381,Z5174,Z1381,Z1381⟩,⟨(R u124 Z2278 124),Z6358,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3337,Z7494,(R u65 Z19 65)⟩,⟨Z605,Z4342,Z605,Z605⟩,⟨Z1414,Z5217,Z1414,Z1414⟩,⟨(R u109 Z2321 109),Z6542,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z164 u36 36),Z3566,(R Z7668 u24 24),(R Z164 u36 36)⟩,⟨(R Z932 u84 84),(R (R Z4707 u63 63) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1554 29),Z5437,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2526 49),Z6869,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3764,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1134,(R Z4905 u84 84),Z1134,Z1134⟩,⟨(R u103 Z1809 103),Z5689,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u62 Z2752 62),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z503,Z4100,Z503,Z503⟩,⟨Z1304,Z5068,Z1304,Z1304⟩,⟨Z2177,Z6222,Z2177,Z2177⟩,⟨(R u124 Z2987 124),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3395,Z7525,(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4426,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1446 124),(R (R Z5257 u63 63) u127 127),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6737,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3614,(R Z7822 u64 64),(R u65 Z221 65)⟩,⟨Z981,(R Z4752 u84 84),Z981,Z981⟩,⟨(R (R Z1629 u16 16) u64 64),Z5495,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3818,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1169 u24 24),Z4933,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R u100 Z1869 100) u104 104),Z5838,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u103 Z2823 103),Z7224,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z525,Z4138,Z525,Z525⟩,⟨Z1335,Z5097,Z1335,Z1335⟩,⟨Z2212,(R (R (R Z6301 u16 16) u24 24) u80 80),Z2212,Z2212⟩,⟨(R u124 Z3080 124),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,(R Z7572 u24 24),(R u65 Z68 65)⟩,⟨(R Z746 u16 16),Z4496,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1486 93),(R Z5321 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z6781 u16 16) u24 24) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z281,Z3647,Z281,Z281⟩,⟨(R Z1010 u24 24),(R Z4788 u84 84),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5566,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2612 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z429,Z3873,Z429,Z429⟩,⟨Z1193,(R (R Z4978 u63 63) u127 127),Z1193,Z1193⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),Z5974,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨Z2871,(R (R Z7301 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z554,Z4194,Z554,Z554⟩,⟨Z1358,Z5127,Z1358,Z1358⟩,⟨Z2249,(R (R Z6330 u16 16) u80 80),Z2249,Z2249⟩,⟨(R u124 Z3097 124),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3506,(R Z7637 u24 24),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4656,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1503 29),(R Z5399 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2508 113),Z6807,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z305,Z3725,Z305,Z305⟩,⟨Z1101,(R (R Z4837 u63 63) u127 127),Z1101,Z1101⟩,⟨(R u100 Z1754 100),(R (R Z5607 u63 63) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u124 Z2665 124),Z7090,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z478,(R (R Z4045 u63 63) u127 127),Z478,Z478⟩,⟨Z1247,Z5037,Z1247,Z1247⟩,⟨(R u109 Z2121 109),Z6078,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2927 113),(R (R Z7342 u24 24) u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z574,(R Z4266 u84 84),Z574,Z574⟩,⟨Z1388,(R (R Z5182 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u100 Z2283 100),Z6388,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u124 Z3308 124),(R (R Z7471 u16 16) u80 80),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,(R Z7503 u24 24),(R u65 Z23 65)⟩,⟨(R Z613 u80 80),Z4352,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1419,Z5229,Z1419,Z1419⟩,⟨Z2329,(R Z6606 u104 104),Z2329,Z2329⟩⟩,⟨⟨Z172,Z3575,(R Z7674 u24 24),Z172⟩,⟨Z941,Z4733,Z941,Z941⟩,⟨(R u29 Z1565 29),Z5448,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2530 49),Z6903,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z343,Z3773,Z343,Z343⟩,⟨Z1139,Z4910,Z1139,Z1139⟩,⟨(R u100 Z1848 100),(R (R Z5697 u63 63) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u102 Z2770 102),(R (R Z7196 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z507,(R (R Z4117 u63 63) u127 127),Z507,Z507⟩,⟨Z1315,(R Z5074 u84 84),Z1315,Z1315⟩,⟨Z2184,Z6238,Z2184,Z2184⟩,⟨Z2999,(R (R (R Z7415 u16 16) u80 80) u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3413,Z7529,(R u1 Z40 1)⟩,⟨(R Z694 u16 16),Z4450,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u124 Z1455 124),Z5264,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2395 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z247,Z3618,Z247,Z247⟩,⟨(R Z986 u84 84),Z4761,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1637,(R (R Z5505 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u49 Z2578 49),Z6946,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z385,Z3830,Z385,Z385⟩,⟨(R Z1173 u24 24),(R Z4947 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u102 Z1968 102),(R (R Z5846 u63 63) u127 127),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2840,Z7241,Z2840,Z2840⟩⟩,⟨⟨Z536,Z4148,Z536,Z536⟩,⟨Z1344,Z5104,Z1344,Z1344⟩,⟨Z2231,(R (R Z6308 u16 16) u80 80),Z2231,Z2231⟩,⟨(R u124 Z3085 124),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨Z88,Z3464,(R (R Z7577 u24 24) u64 64),Z88⟩,⟨Z767,Z4525,Z767,Z767⟩,⟨(R u93 Z1490 93),(R Z5329 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6787 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z285,Z3665,Z285,Z285⟩,⟨(R u29 Z1044 29),(R (R (R Z4798 u63 63) u84 84) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5572,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2616 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3877,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1198,(R (R Z4990 u63 63) u127 127),Z1198,Z1198⟩,⟨(R (R (R Z2051 u36 36) u38 38) u39 39),Z5990,(R (R (R Z2051 u36 36) u38 38) u39 39),(R (R (R Z2051 u36 36) u38 38) u39 39)⟩,⟨Z2879,Z7309,Z2879,Z2879⟩⟩,⟨⟨Z558,Z4229,Z558,Z558⟩,⟨Z1364,(R (R Z5137 u63 63) u127 127),Z1364,Z1364⟩,⟨(R (R Z2267 u36 36) u60 60),(R (R Z6341 u16 16) u80 80),(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨(R u124 Z3101 124),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3527,(R (R Z7642 u24 24) u64 64),(R u65 Z125 65)⟩,⟨Z894,(R (R Z4671 u63 63) u127 127),Z894,Z894⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R (R Z5407 u63 63) u84 84) u127 127),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2512 113),Z6813,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z317,Z3732,Z317,Z317⟩,⟨Z1114,(R (R Z4848 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1785,Z5638,Z1785,Z1785⟩,⟨Z2681,(R Z7107 u24 24),Z2681,Z2681⟩⟩,⟨⟨Z488,Z4052,Z488,Z488⟩,⟨Z1251,Z5043,Z1251,Z1251⟩,⟨Z2136,(R (R Z6110 u16 16) u80 80),Z2136,Z2136⟩,⟨Z2942,(R (R (R Z7399 u16 16) u24 24) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z581,(R Z4290 u84 84),Z581,Z581⟩,⟨Z1396,(R Z5193 u84 84),Z1396,Z1396⟩,⟨(R u124 (R u100 Z2288 100) 124),Z6426,(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,⟨Z3317,(R (R Z7477 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3359,(R Z7510 u24 24),(R u65 Z27 65)⟩,⟨(R Z617 u80 80),Z4370,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1427,Z5240,Z1427,Z1427⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6666,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u100 Z180 100),Z3586,(R (R Z7681 u24 24) u64 64),(R u100 Z180 100)⟩,⟨Z953,Z4738,Z953,Z953⟩,⟨(R u93 Z1582 93),Z5458,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2550 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z347,Z3795,Z347,Z347⟩,⟨Z1144,Z4917,Z1144,Z1144⟩,⟨(R u100 Z1858 100),Z5733,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u102 Z2779 102),Z7202,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z511,Z4122,Z511,Z511⟩,⟨Z1322,(R Z5083 u84 84),Z1322,Z1322⟩,⟨Z2189,Z6282,Z2189,Z2189⟩,⟨(R u124 Z3028 124),(R (R Z7420 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3430,Z7546,(R u1 Z44 1)⟩,⟨(R Z718 u80 80),(R (R Z4467 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1469 29),Z5294,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6761,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z259,Z3633,Z259,Z259⟩,⟨Z993,(R Z4768 u84 84),Z993,Z993⟩,⟨Z1647,Z5526,Z1647,Z1647⟩,⟨(R u49 Z2588 49),Z6952,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z402 u104 104),Z3848,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1180,Z4959,Z1180,Z1180⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R Z5859 u63 63) u127 127),(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨Z2852,(R Z7286 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z543,Z4168,Z543,Z543⟩,⟨Z1349,Z5111,Z1349,Z1349⟩,⟨Z2237,(R (R Z6314 u16 16) u80 80),Z2237,Z2237⟩,⟨(R u124 Z3089 124),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3489,(R Z7587 u64 64),(R u1 Z92 1)⟩,⟨(R Z774 u80 80),(R (R Z4549 u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1494 93),(R Z5347 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3690,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1065,(R (R Z4812 u63 63) u127 127),Z1065,Z1065⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5580 u63 63) u127 127),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2649 u36 36) u60 60),(R (R Z7080 u16 16) u80 80),(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩⟩,⟨⟨Z459,Z3947,Z459,Z459⟩,⟨Z1230,Z4997,Z1230,Z1230⟩,⟨(R (R Z2055 u36 36) u39 39),Z6022,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨(R Z2889 u104 104),Z7318,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z562,Z4236,Z562,Z562⟩,⟨Z1370,Z5144,Z1370,Z1370⟩,⟨Z2272,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2272,Z2272⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3533,(R Z7658 u24 24),(R u65 Z129 65)⟩,⟨Z906,(R (R Z4689 u63 63) u127 127),Z906,Z906⟩,⟨(R u93 Z1527 93),Z5418,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2516 113),(R Z6823 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z328,Z3741,Z328,Z328⟩,⟨(R Z1119 u24 24),Z4884,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1789 u36 36),(R (R Z5646 u63 63) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2708 113),(R Z7127 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z495,Z4062,Z495,Z495⟩,⟨(R u29 Z1255 29),(R (R Z5053 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,Z6142,Z2156,Z2156⟩,⟨(R u62 Z2963 62),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4298 u84 84),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1406,(R Z5203 u84 84),Z1406,Z1406⟩,⟨(R u45 Z2305 45),(R Z6450 u24 24),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3321,(R (R Z7484 u16 16) u80 80),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3327,(R Z7489 u24 24),(R u1 Z9 1)⟩,⟨Z595,Z4318,Z595,Z595⟩,⟨Z1411,Z5211,Z1411,Z1411⟩,⟨(R u109 Z2317 109),Z6516,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z147,Z3559,(R (R Z7663 u24 24) u104 104),Z147⟩,⟨Z929,Z4696,Z929,Z929⟩,⟨(R u93 Z1534 93),(R (R Z5430 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2523 49),(R Z6838 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3761,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1128,(R (R Z4897 u63 63) u127 127),Z1128,Z1128⟩,⟨(R u100 Z1799 100),(R (R Z5662 u63 63) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u62 Z2736 62),Z7181,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z500,Z4094,Z500,Z500⟩,⟨(R u93 Z1287 93),Z5062,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2164,Z6194,Z2164,Z2164⟩,⟨(R u124 Z2976 124),(R (R Z7408 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3384,Z7520,(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4419 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1442,Z5252,Z1442,Z1442⟩,⟨(R u109 Z2359 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3595,(R Z7722 u64 64),(R u1 Z195 1)⟩,⟨Z962,Z4746,Z962,Z962⟩,⟨Z1606,Z5490,Z1606,Z1606⟩,⟨(R u113 Z2555 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z366,Z3811,Z366,Z366⟩,⟨Z1160,Z4930,Z1160,Z1160⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z5742 u63 63) u127 127),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2817,Z7212,Z2817,Z2817⟩⟩,⟨⟨Z520,Z4132,Z520,Z520⟩,⟨Z1330,Z5091,Z1330,Z1330⟩,⟨Z2199,(R (R Z6296 u16 16) u80 80),Z2199,Z2199⟩,⟨Z3041,(R (R (R Z7425 u16 16) u24 24) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3454,(R Z7568 u24 24),(R u65 Z65 65)⟩,⟨Z724,Z4490,Z724,Z724⟩,⟨(R (R u29 Z1483 29) u61 61),Z5303,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2456 u64 64),Z6772,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z275,Z3642,Z275,Z275⟩,⟨Z1004,(R (R Z4783 u63 63) u127 127),Z1004,Z1004⟩,⟨(R Z1656 u80 80),Z5537,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2603 113),Z7054,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3861,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1186,Z4972,Z1186,Z1186⟩,⟨(R u103 Z2023 103),Z5966,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2867,(R (R Z7296 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z548,(R (R Z4187 u63 63) u127 127),Z548,Z548⟩,⟨Z1355,Z5122,Z1355,Z1355⟩,⟨Z2242,(R (R Z6324 u16 16) u80 80),Z2242,Z2242⟩,⟨(R u124 Z3094 124),(R (R Z7441 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3501,(R Z7634 u24 24),(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4650,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1500,(R (R (R Z5372 u63 63) u84 84) u127 127),Z1500,Z1500⟩,⟨(R u49 Z2505 49),Z6800,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z294,Z3710,Z294,Z294⟩,⟨(R u93 Z1083 93),(R (R Z4825 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5602,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u124 Z2659 124),Z7086,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z472,Z4024,Z472,Z472⟩,⟨Z1241,Z5008,Z1241,Z1241⟩,⟨(R u109 Z2110 109),(R (R Z6044 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2902 49),(R Z7336 u24 24),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z568,(R Z4254 u84 84),Z568,Z568⟩,⟨Z1382,(R (R Z5177 u63 63) u127 127),Z1382,Z1382⟩,⟨(R u100 Z2279 100),Z6362,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7468 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,Z7495,(R u65 Z20 65)⟩,⟨Z606,Z4345,Z606,Z606⟩,⟨Z1415,Z5218,Z1415,Z1415⟩,⟨(R u109 Z2323 109),Z6558,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z165 u36 36),Z3568,(R Z7671 u24 24),(R Z165 u36 36)⟩,⟨(R Z933 u84 84),(R (R Z4708 u63 63) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1555 29),Z5438,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2527 49),(R Z6873 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z340,Z3765,Z340,Z340⟩,⟨Z1135,Z4906,Z1135,Z1135⟩,⟨(R u103 Z1810 103),(R (R Z5692 u63 63) u127 127),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2757 u38 38),(R (R Z7191 u16 16) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z504,Z4104,Z504,Z504⟩,⟨Z1307,Z5069,Z1307,Z1307⟩,⟨Z2179,Z6226,Z2179,Z2179⟩,⟨(R u124 Z2988 124),(R (R Z7412 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3399,Z7526,(R u1 Z37 1)⟩,⟨Z671,Z4428,Z671,Z671⟩,⟨(R u124 Z1449 124),Z5261,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2382,Z6742,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z226 65),Z3615,(R Z7847 u64 64),(R u65 Z226 65)⟩,⟨(R Z983 u84 84),Z4753,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5498 u63 63) u127 127),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2574,(R (R Z6941 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3823,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1170 u24 24),(R (R Z4936 u63 63) u127 127),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R u100 Z1870 100) u104 104),Z5839,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u103 Z2829 103),(R Z7227 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z530,Z4140,Z530,Z530⟩,⟨Z1336,Z5098,Z1336,Z1336⟩,⟨Z2219,(R (R (R Z6302 u16 16) u24 24) u80 80),Z2219,Z2219⟩,⟨(R u124 Z3082 124),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,(R Z7573 u24 24),(R u65 Z69 65)⟩,⟨(R Z747 u16 16),(R (R Z4510 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5322 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6782 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u102 Z282 102),Z3649,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1011 u24 24),(R Z4792 u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5567,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2613 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3874,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1195,Z4984,Z1195,Z1195⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z5978,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨Z2873,(R (R Z7305 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z555,Z4198,Z555,Z555⟩,⟨Z1359,Z5131,Z1359,Z1359⟩,⟨Z2255,(R (R Z6332 u16 16) u80 80),Z2255,Z2255⟩,⟨(R u124 Z3098 124),(R (R Z7446 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3512,(R Z7638 u24 24),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4660,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R (R Z5402 u63 63) u84 84) u127 127),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2509 113),Z6809,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z306,Z3726,Z306,Z306⟩,⟨Z1102,Z4843,Z1102,Z1102⟩,⟨(R u102 Z1755 102),Z5632,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u100 Z2666 100),Z7093,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z481,(R (R Z4046 u63 63) u127 127),Z481,Z481⟩,⟨(R Z1248 u84 84),Z5038,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u109 Z2122 109),Z6090,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2928 113),Z7346,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z575,(R Z4270 u84 84),Z575,Z575⟩,⟨Z1391,Z5183,Z1391,Z1391⟩,⟨(R u124 Z2284 124),(R Z6400 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3309 124),(R (R Z7472 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,(R Z7505 u24 24),(R u65 Z24 65)⟩,⟨(R Z614 u80 80),(R (R Z4366 u63 63) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1421,Z5230,Z1421,Z1421⟩,⟨(R u45 Z2330 45),(R Z6608 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u100 Z174 100),Z3581,(R Z7676 u24 24),(R u100 Z174 100)⟩,⟨Z943,Z4734,Z943,Z943⟩,⟨(R u29 Z1567 29),Z5449,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2531 49),Z6906,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3774,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1140,Z4914,Z1140,Z1140⟩,⟨(R u100 Z1852 100),(R (R Z5701 u63 63) u127 127),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u102 Z2772 102),(R (R Z7197 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z508,(R (R Z4118 u63 63) u127 127),Z508,Z508⟩,⟨Z1316,(R Z5077 u84 84),Z1316,Z1316⟩,⟨Z2185,Z6254,Z2185,Z2185⟩,⟨Z3019,(R (R Z7416 u16 16) u80 80),Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,(R Z7530 u64 64),(R u1 Z41 1)⟩,⟨(R Z695 u16 16),Z4452,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u124 Z1458 124),(R (R Z5267 u63 63) u127 127),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2409 109),(R Z6752 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z249,Z3619,Z249,Z249⟩,⟨Z988,Z4763,Z988,Z988⟩,⟨Z1641,Z5516,Z1641,Z1641⟩,⟨(R u49 Z2579 49),Z6948,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z391,Z3832,Z391,Z391⟩,⟨Z1175,(R (R (R Z4951 u63 63) u84 84) u127 127),Z1175,Z1175⟩,⟨(R u102 Z1969 102),(R (R Z5849 u63 63) u127 127),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2841,Z7245,Z2841,Z2841⟩⟩,⟨⟨Z539,Z4162,Z539,Z539⟩,⟨Z1346,Z5108,Z1346,Z1346⟩,⟨Z2232,(R (R Z6309 u16 16) u80 80),Z2232,Z2232⟩,⟨(R u124 Z3086 124),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,Z7581,(R u1 Z89 1)⟩,⟨(R Z771 u80 80),Z4530,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1491 93),(R Z5335 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6788 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R u102 Z286 102),Z3668,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u29 Z1050 29),Z4799,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5573,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2617 113),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3878,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1199,Z4991,Z1199,Z1199⟩,⟨(R (R (R Z2052 u36 36) u38 38) u39 39),Z6002,(R (R (R Z2052 u36 36) u38 38) u39 39),(R (R (R Z2052 u36 36) u38 38) u39 39)⟩,⟨Z2881,Z7310,Z2881,Z2881⟩⟩,⟨⟨Z559,Z4230,Z559,Z559⟩,⟨Z1365,Z5141,Z1365,Z1365⟩,⟨(R (R Z2268 u36 36) u60 60),(R (R Z6342 u16 16) u80 80),(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨(R u124 Z3102 124),(R (R Z7459 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3528,(R (R Z7644 u24 24) u104 104),(R u65 Z126 65)⟩,⟨Z897,(R (R Z4672 u63 63) u127 127),Z897,Z897⟩,⟨(R u29 Z1508 29),(R Z5408 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2513 113),(R Z6817 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3733,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R Z1116 u24 24),Z4854,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R Z1786 u36 36) u39 39),Z5639,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u49 Z2682 49),(R Z7111 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z489,Z4054,Z489,Z489⟩,⟨(R Z1252 u84 84),(R (R Z5046 u63 63) u127 127),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2150,(R (R Z6112 u16 16) u80 80),Z2150,Z2150⟩,⟨Z2946,(R (R Z7400 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z585,(R Z4292 u84 84),Z585,Z585⟩,⟨Z1400,(R Z5194 u84 84),Z1400,Z1400⟩,⟨(R u45 Z2297 45),Z6432,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3318,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3372,(R (R Z7511 u24 24) u64 64),(R u65 Z28 65)⟩,⟨Z618,Z4374,Z618,Z618⟩,⟨Z1430,Z5241,Z1430,Z1430⟩,⟨(R u45 Z2336 45),(R Z6688 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u100 Z182 100),Z3589,(R (R Z7684 u24 24) u64 64),(R u100 Z182 100)⟩,⟨Z954,Z4739,Z954,Z954⟩,⟨(R u93 Z1590 93),Z5459,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2551 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z353,Z3797,Z353,Z353⟩,⟨Z1145,(R (R Z4920 u63 63) u127 127),Z1145,Z1145⟩,⟨(R u100 Z1859 100),Z5734,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2782 u126 126),Z7204,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z512,Z4124,Z512,Z512⟩,⟨Z1323,(R Z5084 u84 84),Z1323,Z1323⟩,⟨Z2191,Z6286,Z2191,Z2191⟩,⟨(R u124 Z3029 124),(R (R Z7421 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3433,(R Z7551 u64 64),(R u1 Z45 1)⟩,⟨(R Z719 u80 80),(R (R Z4468 u63 63) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z5297 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2421 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z261,Z3635,Z261,Z261⟩,⟨Z997,Z4769,Z997,Z997⟩,⟨Z1650,Z5527,Z1650,Z1650⟩,⟨(R u49 Z2589 49),Z6953,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3854,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1181,Z4960,Z1181,Z1181⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R Z5865 u63 63) u127 127),(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7291 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z544,Z4172,Z544,Z544⟩,⟨Z1350,(R (R Z5114 u63 63) u127 127),Z1350,Z1350⟩,⟨Z2238,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2238,Z2238⟩,⟨(R u124 Z3090 124),(R (R Z7437 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3493,(R Z7605 u104 104),(R u1 Z99 1)⟩,⟨Z776,(R (R Z4550 u63 63) u127 127),Z776,Z776⟩,⟨(R u93 Z1495 93),(R (R (R Z5351 u63 63) u84 84) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2492 49),Z6793,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z290,Z3691,Z290,Z290⟩,⟨(R u93 Z1070 93),Z4813,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5583 u63 63) u127 127),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2651 u36 36),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨Z460,Z3974,Z460,Z460⟩,⟨Z1231,(R (R Z5001 u63 63) u127 127),Z1231,Z1231⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6026 u64 64),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R Z2890 u104 104),(R Z7320 u24 24),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z563,Z4240,Z563,Z563⟩,⟨Z1374,(R (R Z5147 u63 63) u127 127),Z1374,Z1374⟩,⟨(R u124 Z2274 124),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,(R (R Z7659 u24 24) u64 64),(R u65 Z130 65)⟩,⟨Z907,(R (R Z4690 u63 63) u127 127),Z907,Z907⟩,⟨(R u93 Z1528 93),Z5420,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2517 113),(R (R Z6828 u24 24) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z329,Z3756,Z329,Z329⟩,⟨(R Z1121 u24 24),Z4885,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1791 u39 39),(R (R Z5649 u63 63) u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2714 113),(R Z7162 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z496,Z4070,Z496,Z496⟩,⟨(R u29 Z1261 29),(R Z5057 u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2157,Z6146,Z2157,Z2157⟩,⟨(R u62 Z2964 62),(R (R Z7404 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4310 u63 63) u84 84) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1407,(R Z5204 u84 84),Z1407,Z1407⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6452 u24 24),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3323,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38632 ok38632)
