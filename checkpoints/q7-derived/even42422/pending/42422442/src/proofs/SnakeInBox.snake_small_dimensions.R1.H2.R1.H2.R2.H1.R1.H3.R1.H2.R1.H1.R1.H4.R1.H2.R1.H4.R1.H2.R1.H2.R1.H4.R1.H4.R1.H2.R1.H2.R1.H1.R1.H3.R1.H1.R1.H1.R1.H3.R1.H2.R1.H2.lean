import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s24818 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 7526956208386795044880) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959783715618958) (lf 8855301941074556616748) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544200349672429731908) (lf 8560081958509419560968) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3473717)) (node (node (lf 25840603750407) (lf 112159850332176) (lf 25840603750407) (lf 25840603750407)) (node (lf 9076653869361651925142) (lf 123156980039726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338079) (lf 91270471270436) (lf 6510338079) (lf 6510338079)) (lf 3211631)) (node (node (lf 118208171532423) (lf 7379562404179991855128) (lf 118208171532423) (lf 118208171532423)) (node (lf 11806492703664705601592) (lf 8855355989767643299894) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13355992209000575352874) (lf 747687706687225892) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 107212987596830)) (node (node (lf 2617548809) (lf 8264961087021922041886) (lf 2617548809) (lf 2617548809)) (node (lf 110514274869385) (lf 8855401037858544992332) (lf 110514274869385) (lf 110514274869385)) (lf 2023641) (lf 1080969474624847936))) (node (node (node (lf 1543626759) (lf 6420241635954756255760) (lf 1543626759) (lf 1543626759)) (node (lf 35737416605713) (lf 131952938975276) (lf 35737416605713) (lf 35737416605713)) (node (lf 122610110881991) (lf 8560226073697495678984) (lf 122610110881991) (lf 122610110881991)) (lf 3506497)) (node (node (lf 26939175854089) (lf 711652307498156056) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953526455) (lf 1008906378532012084) (lf 12953526455) (lf 12953526455)) (node (lf 70925010280529) (lf 135251071254566) (lf 70925010280529) (lf 70925010280529)) (lf 3506559)) (node (node (lf 12416393367) (lf 9371864807339775852568) (lf 12416393367) (lf 12416393367)) (node (lf 1728707) (lf 109964048269376) (lf 1728707) (lf 1728707)) (node (lf 69826572574767) (lf 8560118003799113007142) (lf 69826572574767) (lf 69826572574767)) (lf 11544059948)) (node (node (lf 7046832137) (lf 9371846796239801221150) (lf 7046832137) (lf 7046832137)) (node (lf 8560262142083443769480) (lf 13153894427) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140204243271902) (lf 13691805772))) (node (node (node (lf 40133852274697) (lf 95667175669776) (lf 40133852274697) (lf 40133852274697)) (node (lf 864788446912544912) (lf 963865983540690990) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287332425) (lf 9530507278) (lf 53332287332425) (lf 53332287332425)) (lf 3457357)) (node (node (lf 1237139) (lf 7895981166252251250712) (lf 1237139) (lf 1237139)) (node (lf 1564843) (lf 963882476215304244) (lf 1564843) (lf 1564843)) (node (lf 1925315) (lf 130854232637496) (lf 1925315) (lf 1925315)) (lf 963849490866397200)) (node (node (lf 104464276177038) (lf 94568603549726) (lf 104464276177038) (lf 104464276177038)) (node (lf 127007083520135) (lf 139650862661696) (lf 127007083520135) (lf 127007083520135)) (node (lf 62129856913489) (lf 1071953476928258096) (lf 62129856913489) (lf 62129856913489)) (lf 100059182432291)) (node (node (lf 1351106279510458404) (lf 8855401012569777553438) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027432133) (lf 7231799291609604079624) (lf 14027432133) (lf 14027432133)) (lf 3547567) (lf 16107044899))) (node (node (node (lf 11476787339) (lf 100065222246416) (lf 11476787339) (lf 11476787339)) (node (lf 65424633258007) (lf 8265006131814288850990) (lf 65424633258007) (lf 65424633258007)) (node (lf 761939) (lf 108861718052886) (lf 761939) (lf 761939)) (lf 3440987)) (node (node (lf 47830836371475) (lf 900803493190074392) (lf 47830836371475) (lf 47830836371475)) (node (lf 8523341855) (lf 1144037459110920244) (lf 8523341855) (lf 8523341855)) (node (lf 16577847527) (lf 127557308317776) (lf 16577847527) (lf 16577847527)) (lf 963853888912908312)) (node (node (lf 55528894275589) (lf 819741997224329246) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933166964745) (lf 117661166649416) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826975260759) (lf 936856483223175236) (lf 69826975260759) (lf 69826975260759)) (lf 963870381587324982)) (node (node (lf 61026049777679) (lf 94563637559340) (lf 61026049777679) (lf 61026049777679)) (node (lf 132505178579145) (lf 6493992579054663139336) (lf 132505178579145) (lf 132505178579145)) (lf 3440927) (lf 1008923970718318659)))) (node (node (node (node (lf 1597575) (lf 9371630615761105649680) (lf 1597575) (lf 1597575)) (node (lf 35737416622125) (lf 7896107278036934131756) (lf 35737416622125) (lf 35737416622125)) (node (lf 1531274456545771588) (lf 8560117987306438590472) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 3408183)) (node (node (lf 87420906365063) (lf 9664364560) (lf 87420906365063) (lf 87420906365063)) (node (lf 1515577) (lf 1080959575597416494) (lf 1515577) (lf 1515577)) (node (lf 15101321431) (lf 118758262374436) (lf 15101321431) (lf 15101321431)) (lf 3457393)) (node (node (lf 7896026205551489900690) (lf 7896071238244798824472) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115691389105) (lf 123157516910646) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040943819) (lf 792723702961012772) (lf 16040943819) (lf 16040943819)) (lf 1080950779504255006)) (node (node (lf 7046832167) (lf 7527136360068471586846) (lf 7046832167) (lf 7046832167)) (node (lf 128106595147913) (lf 16107044948) (lf 128106595147913) (lf 128106595147913)) (lf 16577667257) (lf 1144019866924638272))) (node (node (node (lf 9597689991) (lf 7379472327789397770256) (lf 9597689991) (lf 9597689991)) (node (lf 7583834161) (lf 1080958476085788716) (lf 7583834161) (lf 7583834161)) (node (lf 8191327264458147414166) (lf 9076842994153359736840) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195205)) (node (node (lf 1225023082331250702) (lf 86871619387416) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 516157) (lf 918839882200645684) (lf 516157) (lf 516157)) (node (lf 12987084341976450695248) (lf 108863462883376) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 878296495001272336)) (node (node (lf 12416393353) (lf 131951596797976) (lf 12416393353) (lf 12416393353)) (node (lf 55530505150469) (lf 8855337980866691924032) (lf 55530505150469) (lf 55530505150469)) (node (lf 140203907735787) (lf 1044926381605847078) (lf 140203907735787) (lf 140203907735787)) (lf 1008900885470511148)) (node (node (lf 3154485291) (lf 8855355976573503766558) (lf 3154485291) (lf 3154485291)) (node (lf 1053954476615417994) (lf 14496235547) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1148553160883421374) (lf 1008918473160097859))) (node (node (node (lf 110511187370119) (lf 8855220860888101011472) (lf 110511187370119) (lf 110511187370119)) (node (lf 1080969475564863632) (lf 7379517380278345973806) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12691792317210438467608) (lf 747675612059320334) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3424597)) (node (node (lf 14161207443) (lf 6715398552731947221016) (lf 14161207443) (lf 14161207443)) (node (lf 4362575917) (lf 688180) (lf 4362575917) (lf 4362575917)) (node (lf 6778560549) (lf 114362363281476) (lf 6778560549) (lf 6778560549)) (lf 1080953530431176720)) (node (node (lf 999903581552427150) (lf 8855211861385427648542) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1035937878814244998) (lf 1144019866924777536) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13577380161132323012656) (lf 7969876246530466807864) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 109964249595956)) (node (node (lf 11879686315) (lf 7084333445201925619756) (lf 11879686315) (lf 11879686315)) (node (lf 1712209) (lf 91268592222216) (lf 1712209) (lf 1712209)) (lf 3244303) (lf 17046986878))) (node (node (node (lf 13758505099) (lf 7379562399781945344016) (lf 13758505099) (lf 13758505099)) (node (lf 101717107957927) (lf 109962840309806) (lf 101717107957927) (lf 101717107957927)) (node (lf 680011) (lf 10067378198) (lf 680011) (lf 680011)) (lf 3408225)) (node (node (lf 87421443301523) (lf 963853888912785432) (lf 87421443301523) (lf 87421443301523)) (node (lf 17114341567) (lf 105565330604086) (lf 17114341567) (lf 17114341567)) (node (lf 16577781927) (lf 127557845188696) (lf 16577781927) (lf 16577781927)) (lf 774708756708950046)) (node (node (lf 3691372583) (lf 10603626526) (lf 3691372583) (lf 3691372583)) (node (lf 44535120437257) (lf 1080973869248577608) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826975031351) (lf 9076843027138708570180) (lf 69826975031351) (lf 69826975031351)) (lf 918839888039215168)) (node (node (lf 91277957943850287122137102) (lf 1144008871808237612) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 123709085524113) (lf 738665114269679624) (lf 123709085524113) (lf 123709085524113)) (lf 3424553) (lf 1144031961552699459)))) (node (node (node (node (lf 1335443) (lf 6715326490739862650896) (lf 1335443) (lf 1335443)) (node (lf 3288719377) (lf 918828887621337132) (lf 3288719377) (lf 3288719377)) (node (lf 48934106488855) (lf 8560172030501967134728) (lf 48934106488855) (lf 48934106488855)) (lf 3359035)) (node (node (lf 96217938911367) (lf 139647641436176) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362543159) (lf 9371909855430677545006) (lf 4362543159) (lf 4362543159)) (node (lf 14967038111) (lf 11006902308) (lf 14967038111) (lf 14967038111)) (lf 3187075)) (node (node (lf 1253401) (lf 109961363914776) (lf 1253401) (lf 1253401)) (node (lf 12953518256) (lf 1008906378532257846) (lf 12953518256) (lf 12953518256)) (node (lf 1925293) (lf 7969876235535350530084) (lf 1925293) (lf 1925293)) (lf 1144021518340046878)) (node (node (lf 3825606693) (lf 8265006123018195828766) (lf 3825606693) (lf 3825606693)) (node (lf 119310502109321) (lf 139652339056726) (lf 119310502109321) (lf 119310502109321)) (lf 15638143161) (lf 13423370312))) (node (node (node (lf 10134610055) (lf 8264916043329066860560) (lf 10134610055) (lf 10134610055)) (node (lf 97318524526737) (lf 9371909854331165917228) (lf 97318524526737) (lf 97318524526737)) (node (lf 9076798001593970114710) (lf 7969669057857863204878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260743)) (node (node (lf 14026940559) (lf 6420241640352802766872) (lf 14026940559) (lf 14026940559)) (node (lf 516147) (lf 1008911876090232884) (lf 516147) (lf 516147)) (node (lf 123709958062288) (lf 130853695766576) (lf 123709958062288) (lf 123709958062288)) (lf 864780748316999696)) (node (node (lf 972878684850667656) (lf 8855401009271242670104) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 13423386818) (lf 7896125303430559924288) (lf 13423386818) (lf 13423386818)) (node (lf 140203773485231) (lf 7305793455477668479024) (lf 140203773485231) (lf 140203773485231)) (lf 864786790262095907)) (node (node (lf 11745468587) (lf 123155906297886) (lf 11745468587) (lf 11745468587)) (node (lf 12249052440094493458500) (lf 972885277557686299) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 70926084087873) (lf 1335380))) (node (node (node (lf 109960827576454) (lf 918813493921480720) (lf 109960827576454) (lf 109960827576454)) (node (lf 12282388627) (lf 7896026214343152943150) (lf 12282388627) (lf 12282388627)) (node (lf 119311441666201) (lf 7969885230639977381902) (lf 119311441666201) (lf 119311441666201)) (lf 3359063)) (node (node (lf 17044108140563) (lf 95667712540696) (lf 17044108140563) (lf 17044108140563)) (node (lf 4362592303) (lf 17046683700) (lf 4362592303) (lf 4362592303)) (node (lf 7047274567) (lf 13154385988) (lf 7047274567) (lf 7047274567)) (lf 1143993478645571600)) (node (node (lf 1351843) (lf 7379481342685233922078) (lf 1351843) (lf 1351843)) (node (lf 44535120453701) (lf 8855446067257749012544) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194289) (lf 936849886153408568) (lf 16175194289) (lf 16175194289)) (lf 117660831105076)) (node (node (lf 1450157) (lf 8264925065921484406828) (lf 1450157) (lf 1450157)) (node (lf 62128917192781) (lf 108860778528776) (lf 62128917192781) (lf 62128917192781)) (lf 3457297) (lf 117660831105108))) (node (node (node (lf 1679505) (lf 8265006115321614434320) (lf 1679505) (lf 1679505)) (node (lf 101717107859607) (lf 9371846805035894243374) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827019) (lf 7231916392896497319958) (lf 1827019) (lf 1827019)) (lf 3514795)) (node (node (lf 100615985504407) (lf 7084369463003828371480) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819226783) (lf 9371810780636921724982) (lf 12819226783) (lf 12819226783)) (node (lf 7584161865) (lf 135255500439656) (lf 7584161865) (lf 7584161865)) (lf 864780749256523806)) (node (node (lf 127005875298439) (lf 1080950779504132126) (lf 127005875298439) (lf 127005875298439)) (node (lf 57730333810761) (lf 13690896460) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781975) (lf 8560262136579375169606) (lf 16577781975) (lf 16577781975)) (lf 13087801408)) (node (node (lf 97318524477583) (lf 7896026213243641315372) (lf 97318524477583) (lf 97318524477583)) (node (lf 1008921229187940496) (lf 7969741112153366380552) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3440941) (lf 1144046255204073539)))) (node (node (node (node (lf 4630814725) (lf 711647911599128592) (lf 4630814725) (lf 4630814725)) (node (lf 62125695688721) (lf 9371864818334892130348) (lf 62125695688721) (lf 62125695688721)) (node (lf 103367511432038939215151174) (lf 7969885227341442498568) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3375425)) (node (node (lf 783713206245908618) (lf 9371954874934276915216) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 35737953542169) (lf 918834384642424884) (lf 35737953542169) (lf 35737953542169)) (node (lf 70925010329681) (lf 114360350015526) (lf 70925010329681) (lf 70925010329681)) (lf 3383707)) (node (node (lf 1261056277933662230) (lf 112160387203096) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 680003) (lf 9371909859828724056118) (lf 680003) (lf 680003)) (node (lf 131957100478636) (lf 6789194543922755797030) (lf 131957100478636) (lf 131957100478636)) (lf 819749701120606252)) (node (node (lf 7046897701) (lf 109961766567966) (lf 7046897701) (lf 7046897701)) (node (lf 8560262142083443769540) (lf 1080981565829988436) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 2089087) (lf 963880284506996808))) (node (node (node (lf 13355901063) (lf 6715398548333900709904) (lf 13355901063) (lf 13355901063)) (node (lf 132503030849681) (lf 864786790262145070) (lf 132503030849681) (lf 132503030849681)) (node (lf 48934106603545) (lf 114358739402766) (lf 48934106603545) (lf 48934106603545)) (lf 3457353)) (node (node (lf 14026940553) (lf 7379472332187444281368) (lf 14026940553) (lf 14026940553)) (node (lf 417835) (lf 1008916274136809524) (lf 417835) (lf 417835)) (node (lf 106994141370981130044981282) (lf 108863999754296) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9664225296)) (node (node (lf 10551960965571011592206) (lf 6420241643651337650206) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12027736542807803314182) (lf 12885590080) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1080995317913796782) (lf 936845488106897456) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 11677491246)) (node (node (lf 8633859947400709554314) (lf 1008893184392724510) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495245659191222340) (lf 6124958618387998687240) (lf 1495245659191222340) (lf 1495245659191222340)) (lf 3391749) (lf 14362894422))) (node (node (node (lf 2885804043) (lf 1143993478645448720) (lf 2885804043) (lf 2885804043)) (node (lf 1387141674337476658) (lf 7527136368864564609070) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 15101272217) (lf 1071934785230585870) (lf 15101272217) (lf 15101272217)) (lf 3539287)) (node (node (lf 47830836387863) (lf 8855220865286147522584) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309023) (lf 1008923970718318644) (lf 4228309023) (lf 4228309023)) (node (lf 16040927463) (lf 130855172161606) (lf 16040927463) (lf 16040927463)) (lf 918817891968114712)) (node (node (lf 3557138469) (lf 7895990176750040891422) (lf 3557138469) (lf 3557138469)) (node (lf 48933703852103) (lf 918844280784126024) (lf 48933703852103) (lf 48933703852103)) (node (lf 132506789224625) (lf 891820486949388356) (lf 132506789224625) (lf 132506789224625)) (lf 12214362166)) (node (node (lf 61026184060967) (lf 864785690750517292) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750363153) (lf 130851011411976) (lf 53331750363153) (lf 53331750363153)) (lf 3424537) (lf 131954482479188))) (node (node (node (lf 17043571204107) (lf 109960827043856) (lf 17043571204107) (lf 17043571204107)) (node (lf 135801968418983) (lf 8855355985369596788782) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241820749) (lf 7674728322658879438870) (lf 6241820749) (lf 6241820749)) (lf 3457381)) (node (node (lf 118209782161559) (lf 7896026202248525037592) (lf 118209782161559) (lf 118209782161559)) (node (lf 1581121) (lf 112162400469046) (lf 1581121) (lf 1581121)) (node (lf 15638257865) (lf 6494001601647080685604) (lf 15638257865) (lf 15638257865)) (lf 10940039198)) (node (node (lf 1035927981061849222) (lf 7527091324072197799966) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135164195684672269221896) (lf 139651667968076) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 140204310192311) (lf 9076843033735778336848) (lf 140204310192311) (lf 140204310192311)) (lf 963877535526600768)) (node (node (lf 7010555477762724118670) (lf 105564659515436) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8855446076609772716176) (lf 7231916385199915925512) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3457327) (lf 6420151563962208682000))))) (node (node (node (node (node (lf 1138823) (lf 83572547584016) (lf 1138823) (lf 1138823)) (node (lf 8781505959233624260750) (lf 9371810775139363586092) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544200349672429731908) (lf 792708309798223880) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3506485)) (node (node (lf 9961448974183116652550) (lf 918813494458548240) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9076626847213796245654) (lf 131953073193006) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523604055) (lf 96768029491236) (lf 8523604055) (lf 8523604055)) (lf 3285391)) (node (node (lf 118209782210711) (lf 7527136356769936703512) (lf 118209782210711) (lf 118209782210711)) (node (lf 11806492703664705601584) (lf 9371864823832450269238) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1958123) (lf 6789194542823244169252) (lf 1958123) (lf 1958123)) (lf 963857187447791646)) (node (node (lf 7046750245) (lf 8855256897381701435422) (lf 7046750245) (lf 7046750245)) (node (lf 128107132035271) (lf 9371909871923351961676) (lf 128107132035271) (lf 128107132035271)) (lf 2023609) (lf 1080969471201927232))) (node (node (node (lf 4764852231) (lf 774698304234946576) (lf 4764852231) (lf 4764852231)) (node (lf 62126769446957) (lf 139649520484396) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441649815) (lf 9076734907762302648328) (lf 119311441649815) (lf 119311441649815)) (lf 3522881)) (node (node (lf 44531361898505) (lf 7084261376612771282968) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416639129) (lf 1080963973643681844) (lf 12416639129) (lf 12416639129)) (node (lf 106390194929471084095537232) (lf 11141120038) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3539327)) (node (node (lf 14563877015) (lf 10201235480) (lf 14563877015) (lf 14563877015)) (node (lf 46734412161093) (lf 900825484228100160) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826438324271) (lf 7305793449980110340134) (lf 69826438324271) (lf 69826438324271)) (lf 11543273516)) (node (node (lf 7046897673) (lf 112160789856286) (lf 7046897673) (lf 7046897673)) (node (lf 8560262142083443753096) (lf 13154345028) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 140204243271870) (lf 112155823800387))) (node (node (node (lf 4899151881) (lf 783705505637187600) (lf 4899151881) (lf 4899151881)) (node (lf 1080961229026328720) (lf 1008901980485484590) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287332377) (lf 6125057700878335901710) (lf 53332287332377) (lf 53332287332377)) (lf 3490125)) (node (node (lf 1466515) (lf 8855211858086892765208) (lf 1466515) (lf 1466515)) (node (lf 1466539) (lf 1008918473160097844) (lf 1466539) (lf 1466539)) (node (lf 1925283) (lf 135252279214136) (lf 1925283) (lf 1925283)) (lf 963877532305375248)) (node (node (lf 122056462221454) (lf 774706002963824670) (lf 122056462221454) (lf 122056462221454)) (node (lf 127008023044231) (lf 963875879145603136) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129856913457) (lf 1107982273947287600) (lf 62129856913457) (lf 62129856913457)) (lf 100066497314868)) (node (node (lf 1351112876781576234) (lf 9371909846634584522782) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 14027432133) (lf 7674521149379438624776) (lf 14027432133) (lf 14027432133)) (lf 3178761) (lf 16107462768))) (node (node (node (lf 13624270987) (lf 8264961079325340647440) (lf 13624270987) (lf 13624270987)) (node (lf 65424633159703) (lf 8855301942174068244526) (lf 65424633159703) (lf 65424633159703)) (node (lf 761931) (lf 118757322850326) (lf 761931) (lf 761931)) (lf 3473755)) (node (node (lf 30238650327047) (lf 918817891967991832) (lf 30238650327047) (lf 30238650327047)) (node (lf 12953575607) (lf 1144046255204073524) (lf 12953575607) (lf 12953575607)) (node (lf 16040911047) (lf 130855843250256) (lf 16040911047) (lf 16040911047)) (lf 963877532842246168)) (node (node (lf 11544076450) (lf 864777994169122846) (lf 11544076450) (lf 11544076450)) (node (lf 57729259986953) (lf 123158724870216) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826975260727) (lf 8560262135479863541828) (lf 69826975260727) (lf 69826975260727)) (lf 1008906378532118582)) (node (node (lf 91276186993368266130636814) (lf 963864884029063212) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 132506252353741) (lf 6789140484234552836104) (lf 132506252353741) (lf 132506252353741)) (lf 3473695) (lf 1008923977362178134)))) (node (node (node (node (lf 1204363) (lf 6346391609265000529936) (lf 1204363) (lf 1204363)) (node (lf 26941189365777) (lf 8855337969871575646252) (lf 26941189365777) (lf 26941189365777)) (node (lf 1531274456747122756) (lf 7305793433487435923464) (lf 1531274456747122756) (lf 1531274456747122756)) (lf 3424567)) (node (node (lf 96216999387271) (lf 117657408552976) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737953558581) (lf 1144009971320127534) (lf 35737953558581) (lf 35737953558581)) (node (lf 17114603743) (lf 127554355527716) (lf 17114603743) (lf 17114603743)) (lf 3482023)) (node (node (lf 7896026202252887867526) (lf 8265006119719660945432) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115624272048) (lf 131953610063926) (lf 106115624272048) (lf 106115624272048)) (node (lf 16040943787) (lf 8560118002699601379364) (lf 16040943787) (lf 16040943787)) (lf 1080971123556745246)) (node (node (lf 3825524745) (lf 105563719991326) (lf 3825524745) (lf 3825524745)) (node (lf 128107132035269) (lf 17046683732) (lf 128107132035269) (lf 128107132035269)) (lf 1908953) (lf 1144021520621748288))) (node (node (node (lf 10134560903) (lf 7527046280379342618640) (lf 10134560903) (lf 10134560903)) (node (lf 7583703057) (lf 1144008871808499756) (lf 7583703057) (lf 7583703057)) (node (lf 9076798002144061571222) (lf 1044909888931430408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162439)) (node (node (lf 10035389090457605750792) (lf 8264852997332330070040) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 499763) (lf 12885426228) (lf 499763) (lf 499763)) (node (lf 12987084341976450662480) (lf 114361021104176) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 783705503086960656)) (node (node (lf 14563877001) (lf 139648178307096) (lf 14563877001) (lf 14563877001)) (node (lf 55531042021381) (lf 9371846814931498893376) (lf 55531042021381) (lf 55531042021381)) (node (lf 140203907735783) (lf 1071947979370119206) (lf 140203907735783) (lf 140203907735783)) (lf 1080958479508570156)) (node (node (lf 3020251147) (lf 9371864810638310735902) (lf 3020251147) (lf 3020251147)) (node (lf 1679437) (lf 14496522328) (lf 1679437) (lf 1679437)) (lf 70927023743073) (lf 1080976071694614604))) (node (node (node (lf 110511187435657) (lf 9371729694952907980816) (lf 110511187435657) (lf 110511187435657)) (node (lf 3691421747) (lf 7527091332868290822190) (lf 3691421747) (lf 3691421747)) (node (lf 15101272279) (lf 7674638246268285353998) (lf 15101272279) (lf 15101272279)) (lf 3473749)) (node (node (lf 1253523) (lf 7084333434206809341976) (lf 1253523) (lf 1253523)) (node (lf 4094074925) (lf 14362001460) (lf 4094074925) (lf 4094074925)) (node (lf 1603338648727093284) (lf 118760409858116) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 1080943082922860560)) (node (node (lf 303139) (lf 9371720695450234617886) (lf 303139) (lf 303139)) (node (lf 8486466154191170060422) (lf 8265105220901695832128) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13577380161131920359472) (lf 8560172056890246201400) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 1597492)) (node (node (lf 1417387) (lf 7527055302971760164908) (lf 1417387) (lf 1417387)) (node (lf 53331750395977) (lf 96766150443016) (lf 53331750395977) (lf 53331750395977)) (lf 3293455) (lf 17046683715))) (node (node (node (lf 1417355) (lf 7527136352371890192400) (lf 1417355) (lf 1417355)) (node (lf 101717107957911) (lf 900815588623450158) (lf 101717107957911) (lf 101717107957911)) (node (lf 679963) (lf 6789140491931134230550) (lf 679963) (lf 679963)) (lf 3440993)) (node (node (lf 100615582834835) (lf 1008889885857579032) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819292335) (lf 864791189650931766) (lf 12819292335) (lf 12819292335)) (node (lf 15503777959) (lf 130856380121176) (lf 15503777959) (lf 15503777959)) (lf 86865915314206)) (node (node (lf 100617059360903) (lf 86867056164894) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745221) (lf 1144024264971288648) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114783975) (lf 1044942874280263748) (lf 17114783975) (lf 17114783975)) (lf 12885426211)) (node (node (lf 97318524510375) (lf 7084369473998944649260) (lf 97318524510375) (lf 97318524510375)) (node (lf 132505178546321) (lf 6494001586253917896712) (lf 132505178546321) (lf 132505178546321)) (lf 3309867) (lf 1144031966183538774)))) (node (node (node (node (lf 1597587) (lf 7084261372214724771856) (lf 1597587) (lf 1597587)) (node (lf 7583703087) (lf 7896125292435443646508) (lf 7583703087) (lf 7583703087)) (node (lf 65426915254295) (lf 9076680864566774104072) (lf 65426915254295) (lf 65426915254295)) (lf 3391803)) (node (node (lf 6420178585566483398790) (lf 1080943082922999824) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737953558553) (lf 8855446057362144362542) (lf 35737953558553) (lf 35737953558553)) (node (lf 17114587295) (lf 96768163708966) (lf 17114587295) (lf 17114587295)) (lf 3219847)) (node (node (lf 31337759301641) (lf 7896107267041817853976) (lf 31337759301641) (lf 31337759301641)) (node (lf 565315) (lf 1144014369366638646) (lf 565315) (lf 565315)) (node (lf 1974477) (lf 7969885242734605287460) (lf 1974477) (lf 1974477)) (lf 783720904101576748)) (node (node (lf 3288637449) (lf 8855301933377975222302) (lf 3288637449) (lf 3288637449)) (node (lf 128106595131529) (lf 131956428636256) (lf 128106595131529) (lf 128106595131529)) (lf 135255501242552) (lf 109956800512067))) (node (node (node (lf 11208351879) (lf 8855211853688846254096) (lf 11208351879) (lf 11208351879)) (node (lf 132503030849709) (lf 8855446056262632734764) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777753) (lf 9076473702282449567758) (lf 1777753) (lf 1777753)) (lf 3293511)) (node (node (lf 97316511015049) (lf 774702702281457688) (lf 97316511015049) (lf 97316511015049)) (node (lf 516139) (lf 1144019866924613684) (lf 516139) (lf 516139)) (node (lf 15101313240) (lf 135251742343216) (lf 15101313240) (lf 15101313240)) (lf 864770297789153296)) (node (node (lf 253979) (lf 9371909843336049639448) (lf 253979) (lf 253979)) (node (lf 13691822274) (lf 8265060184905422045248) (lf 13691822274) (lf 13691822274)) (node (lf 140203773452463) (lf 7969876242132420296752) (lf 140203773452463) (lf 140203773452463)) (lf 864786796906020910)) (node (node (lf 15772000427) (lf 131951999451166) (lf 15772000427) (lf 15772000427)) (node (lf 1495239061920104516) (lf 118755846742104) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3195139) (lf 688195))) (node (node (node (lf 109961364447366) (lf 9664102416) (lf 109961364447366) (lf 109961364447366)) (node (lf 100067571941522) (lf 8264961095818015064110) (lf 100067571941522) (lf 100067571941522)) (node (lf 14564384921) (lf 9076689875064563744782) (lf 14564384921) (lf 14564384921)) (lf 3408215)) (node (node (lf 30238247673875) (lf 783709903683698712) (lf 30238247673875) (lf 30238247673875)) (node (lf 4362592287) (lf 123151745450036) (lf 4362592287) (lf 4362592287)) (node (lf 7986864231) (lf 114362497499206) (lf 7986864231) (lf 7986864231)) (lf 711652308504789016)) (node (node (lf 1368227) (lf 7527055295275178770462) (lf 1368227) (lf 1368227)) (node (lf 48933166964805) (lf 9371954901322555981888) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175145169) (lf 7674737355146901635140) (lf 16175145169) (lf 16175145169)) (lf 864791188308672547)) (node (node (lf 1417381) (lf 8855220876281263800364) (lf 1417381) (lf 1417381)) (node (lf 53331750395921) (lf 114358336749576) (lf 53331750395921) (lf 53331750395921)) (lf 3490065) (lf 123151745450051))) (node (node (node (lf 1679533) (lf 8855301925681393827856) (lf 1679533) (lf 1679533)) (node (lf 135802102669479) (lf 112161863598126) (lf 135802102669479) (lf 135802102669479)) (node (lf 14899888330) (lf 7969786155846221561878) (lf 14899888330) (lf 14899888330)) (lf 3539297)) (node (node (lf 118208171548823) (lf 7527091320773662916632) (lf 118208171548823) (lf 118208171548823)) (node (lf 17114325167) (lf 109963377180726) (lf 17114325167) (lf 17114325167)) (node (lf 13282160193960349040712) (lf 15570305128) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 900806791725080606)) (node (node (lf 819750800901554310) (lf 1144001175226843166) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852041) (lf 117661435084876) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781943) (lf 1044943973791891526) (lf 16577781943) (lf 16577781943)) (lf 105564055699520)) (node (node (lf 131403519221927) (lf 8264961094718503436332) (lf 131403519221927) (lf 131403519221927)) (node (lf 1080978823225868432) (lf 8560036922513145774088) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3457325) (lf 1144046259834699888)))) (node (node (node (node (lf 1170973288927657989) (lf 8264852992934283558928) (lf 1170973288927657989) (lf 1170973288927657989)) (node (lf 4362477613) (lf 11543412780) (lf 4362477613) (lf 4362477613)) (node (lf 103366625961301253300994070) (lf 8560181037701221892104) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3408193)) (node (node (lf 783713206245908614) (lf 9372026932528314974224) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3825639449) (lf 12214255668) (lf 3825639449) (lf 3825639449)) (node (lf 53332555800657) (lf 118758396592166) (lf 53332555800657) (lf 53332555800657)) (lf 3408255)) (node (node (lf 10330573028832560988168) (lf 918817892505059352) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1614019) (lf 9371954895824997842998) (lf 1614019) (lf 1614019)) (node (lf 1957999) (lf 7674638259462424887334) (lf 1957999) (lf 1957999)) (lf 864785697394393132)) (node (node (lf 7046733833) (lf 900806792530427934) (lf 7046733833) (lf 7046733833)) (node (lf 7969930299079227113608) (lf 1144031961552699476) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 70927023792239) (lf 1144024264971190339))) (node (node (node (lf 13356032135) (lf 7084333429808762830864) (lf 13356032135) (lf 13356032135)) (node (lf 106114751766673) (lf 900815587817979950) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348809) (lf 118756785979406) (lf 53332287348809) (lf 53332287348809)) (lf 3375437)) (node (node (lf 14027202705) (lf 7527046284777389129752) (lf 14027202705) (lf 14027202705)) (node (lf 417819) (lf 1144024264971190324) (lf 417819) (lf 417819)) (node (lf 1925351) (lf 114361557975096) (lf 1925351) (lf 1925351)) (lf 13087408144)) (node (node (lf 10551960982613777399830) (lf 774706000816341022) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 98531217821732469624815622) (lf 117660629778496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1144046262788374702) (lf 9076770958549554233392) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 13087653934)) (node (node (lf 1417261) (lf 1080950779504394270) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 8559928836122088685576) (lf 114912724082885) (lf 114912724082885)) (lf 3449251) (lf 15033720928))) (node (node (node (lf 1171595) (lf 7084369458605781860368) (lf 1171595) (lf 1171595)) (node (lf 1387141674337476644) (lf 105564793733166) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 14564270233) (lf 90170020102166) (lf 14564270233) (lf 14564270233)) (lf 3277145)) (node (node (lf 30238247673863) (lf 9371729699350954491928) (lf 30238247673863) (lf 30238247673863)) (node (lf 8523341879) (lf 1080981565829988404) (lf 8523341879) (lf 8523341879)) (node (lf 16577798375) (lf 135253218738246) (lf 16577798375) (lf 16577798375)) (lf 10201096216)) (node (node (lf 29140078338053) (lf 8264925058224903012382) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729796874311) (lf 8855355999663247949896) (lf 57729796874311) (lf 57729796874311)) (node (lf 1085498367650955440) (lf 7969930296323065118788) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 13087719478)) (node (node (lf 61026184060943) (lf 900814488306352172) (lf 61026184060943) (lf 61026184060943)) (node (lf 62127843385361) (lf 135249057988616) (lf 62127843385361) (lf 62127843385361)) (lf 3490073) (lf 139646433132579))) (node (node (node (lf 17043571204103) (lf 900799095949033488) (lf 17043571204103) (lf 17043571204103)) (node (lf 135801968418967) (lf 9371864819434403758126) (lf 135801968418967) (lf 135801968418967)) (node (lf 1826911) (lf 8560172038198548529174) (lf 1826911) (lf 1826911)) (lf 3539301)) (node (node (lf 100615985488019) (lf 8264961083723387158552) (lf 100615985488019) (lf 100615985488019)) (node (lf 70922862534705) (lf 918834385179476022) (lf 70922862534705) (lf 70922862534705)) (node (lf 16175145161) (lf 6789149506826970382372) (lf 16175145161) (lf 16175145161)) (lf 10603749406)) (node (node (lf 8486322024707295297670) (lf 100066161770526) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99135754491495030974873608) (lf 963882476215369804) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 135805189939383) (lf 1044949471350030416) (lf 135805189939383) (lf 135805189939383)) (lf 1008911876090232867)) (node (node (lf 8781505959783715651750) (lf 864785692092792876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 7305703361494888349704) (lf 5839167571) (lf 5839167571)) (lf 3375413) (lf 684626311687372816))))) (node (node (node (node (node (lf 1204359) (lf 684626313834856464) (lf 1204359) (lf 1204359)) (node (lf 1450033) (lf 7527172396562072010796) (lf 1450033) (lf 1450033)) (node (lf 1531274456747122770) (lf 7231952413996934955016) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 3522869)) (node (node (lf 87420906365067) (lf 8855355968876922372112) (lf 87420906365067) (lf 87420906365067)) (node (lf 9076653869361651826838) (lf 139649654702126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376054815) (lf 101166076067876) (lf 6376054815) (lf 6376054815)) (lf 3342703)) (node (node (lf 6715326495144419672198) (lf 105563317338136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11806492703664705568816) (lf 12214501430) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1925323) (lf 7231916400593078714404) (lf 1925323) (lf 1925323)) (lf 1008893184392585246)) (node (node (lf 3825606695) (lf 9371765731446508404766) (lf 3825606695) (lf 3825606695)) (node (lf 114912455614601) (lf 9372026965513663807564) (lf 114912455614601) (lf 114912455614601)) (lf 16577798361) (lf 1080971125838446656))) (node (node (node (lf 4764917767) (lf 6715389541134645952528) (lf 4764917767) (lf 4764917767)) (node (lf 62125695672337) (lf 963864884029325356) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804250415255) (lf 936823497874341896) (lf 135804250415255) (lf 135804250415255)) (lf 3547567)) (node (node (lf 44533509398543) (lf 7379409281792660979736) (lf 44533509398543) (lf 44533509398543)) (node (lf 12953526425) (lf 1144014369366392884) (lf 12953526425) (lf 12953526425)) (node (lf 12986944728738600517712) (lf 101166881374256) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 711647910458277904)) (node (node (lf 101715094462601) (lf 117657945423896) (lf 101715094462601) (lf 101715094462601)) (node (lf 55531042086981) (lf 7896107289032050409536) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826438291503) (lf 7969876236634862157862) (lf 69826438291503) (lf 69826438291503)) (lf 13087637548)) (node (node (lf 10920940896786848186376) (lf 918821191039942686) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 7181279307) (lf 13288128539) (lf 7181279307) (lf 7181279307)) (lf 140204243140798) (lf 112163272949836))) (node (node (node (lf 79791760533807327459983364) (lf 7895990169053459496976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8855301943827497320592) (lf 1144009971319865390) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48933972287513) (lf 8560027918612425900046) (lf 48933972287513) (lf 48933972287513)) (lf 3375445)) (node (node (lf 1728659) (lf 9371720692151699734552) (lf 1728659) (lf 1728659)) (node (lf 12752142506) (lf 1080976068271767604) (lf 12752142506) (lf 12752142506)) (node (lf 128658297077922) (lf 12349079608) (lf 128658297077922) (lf 128658297077922)) (lf 1008895936393117712)) (node (node (lf 122058542669974) (lf 7895981169550786134046) (lf 122058542669974) (lf 122058542669974)) (node (lf 1035945575462789314) (lf 1008911876090396736) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 70926084153425) (lf 7305793459875714990136) (lf 70926084153425) (lf 70926084153425)) (lf 105564055535668)) (node (node (lf 1351112876781576228) (lf 9371954882630858309662) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 1712333) (lf 8559964864919107715080) (lf 1712333) (lf 1712333)) (lf 3326217) (lf 16107044931))) (node (node (node (lf 1187979) (lf 8855256889685120040976) (lf 1187979) (lf 1187979)) (node (lf 93694038668630720082395158) (lf 9371810776238875213870) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778323) (lf 130851950936086) (lf 778323) (lf 778323)) (lf 3318163)) (node (node (lf 47830836371463) (lf 10200973336) (lf 47830836371463) (lf 47830836371463)) (node (lf 12953575599) (lf 7379562420672666271798) (lf 12953575599) (lf 12953575599)) (node (lf 16040911015) (lf 135253889826896) (lf 16040911015) (lf 16040911015)) (lf 1080947480969371672)) (node (node (lf 1351842) (lf 900806791724957726) (lf 1351842) (lf 1351842)) (node (lf 48933703852101) (lf 131954818023496) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826975162455) (lf 9076770969544670511172) (lf 69826975162455) (lf 69826975162455)) (lf 900825489529700416)) (node (node (lf 91277957943850287122169894) (lf 1008900880973856812) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709085556881) (lf 7969732104954111623176) (lf 123709085556881) (lf 123709085556881)) (lf 3490079) (lf 1080981565829988419)))) (node (node (node (node (lf 1335435) (lf 6420178585559972954128) (lf 1335435) (lf 1335435)) (node (lf 62125695688749) (lf 9371846803936382615596) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 7674728314962298044424) (lf 1761367) (lf 1761367)) (lf 3506487)) (node (node (lf 96217938927759) (lf 123154966773776) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655861) (lf 8265105211006091182126) (lf 3825655861) (lf 3825655861)) (node (lf 15101321375) (lf 130852890460196) (lf 15101321375) (lf 15101321375)) (lf 3252619)) (node (node (lf 7896026205551489900678) (lf 8855301930079440338968) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953567416) (lf 139650191573046) (lf 12953567416) (lf 12953567416)) (node (lf 1974507) (lf 828752499980042276) (lf 1974507) (lf 1974507)) (lf 1144003926154002462)) (node (node (lf 7046897703) (lf 864777995511398430) (lf 7046897703) (lf 7046897703)) (node (lf 114912455598217) (lf 123159664394326) (lf 114912455598217) (lf 114912455598217)) (lf 1908921) (lf 918844280247222339))) (node (node (node (lf 11208302727) (lf 94567664025616) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446929) (lf 8265105209906579554348) (lf 62126769446929) (lf 62126769446929)) (node (lf 9076770979996205891734) (lf 82472901722126) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211591)) (node (node (lf 1225023082331250696) (lf 8855148807692109463576) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 499755) (lf 105558753935412) (lf 499755) (lf 499755)) (node (lf 12987084341976316444752) (lf 118759067680816) (lf 12987084341976316444752) (lf 12987084341976316444752)) (lf 783715955024183312)) (node (node (lf 14564139161) (lf 1080947480969510936) (lf 14564139161) (lf 14564139161)) (node (lf 97926681079912863791333380) (lf 112163071557696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132507192058031) (lf 8560118009296671146032) (lf 132507192058031) (lf 132507192058031)) (lf 1080958476085649452)) (node (node (lf 7181017131) (lf 10603888670) (lf 7181017131) (lf 7181017131)) (node (lf 44535388921925) (lf 828759092217905179) (lf 44535388921925) (lf 44535388921925)) (lf 70927023743041) (lf 1080976073842098252))) (node (node (node (lf 83572548509830) (lf 864770297587728400) (lf 83572548509830) (lf 83572548509830)) (node (lf 3557187603) (lf 100067235512366) (lf 3557187603) (lf 3557187603)) (node (lf 123709622509721) (lf 8781442890692871716878) (lf 123709622509721) (lf 123709622509721)) (lf 3490133)) (node (node (lf 1245330) (lf 7379481339386699038744) (lf 1245330) (lf 1245330)) (node (lf 1564735) (lf 15033172020) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 127556503011396) (lf 1892455) (lf 1892455)) (lf 1080971122617221136)) (node (node (lf 352291) (lf 6715398556030482104350) (lf 352291) (lf 352291)) (node (lf 1035945575395639430) (lf 8855401031261475225664) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194345) (lf 7969930289725995352120) (lf 16175194345) (lf 16175194345)) (lf 13086916660)) (node (node (lf 11879686309) (lf 95669054717996) (lf 11879686309) (lf 11879686309)) (node (lf 62127843418185) (lf 101164197019656) (lf 62127843418185) (lf 62127843418185)) (lf 3326223) (lf 17047249022))) (node (node (node (lf 1679499) (lf 105562780467216) (lf 1679499) (lf 1679499)) (node (lf 135802102669491) (lf 7896107279136445759534) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608356753915930) (lf 7231862349700968775702) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3473761)) (node (node (lf 118207768879251) (lf 1080947480969248792) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819292319) (lf 7896071254737473241142) (lf 12819292319) (lf 12819292319)) (node (lf 9076870068535266164902) (lf 135254426697816) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 107212987334686)) (node (node (lf 127005875364007) (lf 963857187447668766) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 8855401035659521736776) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114783959) (lf 7969930297422576746566) (lf 17114783959) (lf 17114783959)) (lf 12886237248)) (node (node (lf 97318524510351) (lf 7527091331768779194412) (lf 97318524510351) (lf 97318524510351)) (node (lf 132506252353681) (lf 6789149491433807593480) (lf 132506252353681) (lf 132506252353681)) (lf 3375405) (lf 1144037459110920259)))) (node (node (node (node (lf 873787397950750854) (lf 7526983229984559317008) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 35737416622097) (lf 8265060173910305767468) (lf 35737416622097) (lf 35737416622097)) (node (lf 65426781003799) (lf 882780302345797640) (lf 65426781003799) (lf 65426781003799)) (lf 3522875)) (node (node (lf 711647915559436422) (lf 1143993478645710864) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3825655833) (lf 9371954891426951331886) (lf 3825655833) (lf 3825655833)) (node (lf 1144037465621446814) (lf 101166210285606) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3416479)) (node (node (lf 48929945346057) (lf 8855337958876459368472) (lf 48929945346057) (lf 48929945346057)) (node (lf 581699) (lf 8265105215404137693238) (lf 581699) (lf 581699)) (node (lf 1974445) (lf 972867688056160292) (lf 1974445) (lf 1974445)) (lf 94568939159596)) (node (node (lf 7046832165) (lf 9371810767442782191646) (lf 7046832165) (lf 7046832165)) (node (lf 128107132035209) (lf 139653010145376) (lf 128107132035209) (lf 128107132035209)) (lf 1040507) (lf 109964249694280))) (node (node (node (lf 13355835527) (lf 9371720687753653223440) (lf 13355835527) (lf 13355835527)) (node (lf 106114751783057) (lf 9371954890327439704108) (lf 106114751783057) (lf 106114751783057)) (node (lf 53332287348821) (lf 91268994875406) (lf 53332287348821) (lf 53332287348821)) (lf 3342663)) (node (node (lf 114910844559503) (lf 6715389545532692463640) (lf 114910844559503) (lf 114910844559503)) (node (lf 516123) (lf 13422362676) (lf 516123) (lf 516123)) (node (lf 15101313232) (lf 11812208688) (lf 15101313232) (lf 15101313232)) (lf 918841536031588368)) (node (node (lf 1302559) (lf 8855446045267516456984) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 8855355995265201438784) (lf 1630279) (lf 1630279)) (node (lf 1144046262788374758) (lf 7969885249331675054128) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 900827139535339566)) (node (node (lf 11745452171) (lf 139648580960286) (lf 11745452171) (lf 11745452171)) (node (lf 1495245659191222346) (lf 78074452492296) (lf 1495245659191222346) (lf 1495245659191222346)) (lf 3219847) (lf 1597524))) (node (node (node (lf 109961364504713) (lf 79170474770448) (lf 109961364504713) (lf 109961364504713)) (node (lf 11363464596172608782372) (lf 9371765740242601426990) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 15101272265) (lf 936826796409225230) (lf 15101272265) (lf 15101272265)) (lf 3424599)) (node (node (lf 17044108140551) (lf 7895990173451506008088) (lf 17044108140551) (lf 17044108140551)) (node (lf 8523358271) (lf 131948912214068) (lf 8523358271) (lf 8523358271)) (node (lf 7449927751) (lf 118760544075846) (lf 7449927751) (lf 7449927751)) (lf 774702703288090648)) (node (node (lf 1400995) (lf 95668115193886) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 9372026958916594040896) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145137) (lf 7969885260326791331908) (lf 16175145137) (lf 16175145137)) (lf 864791194952532022)) (node (node (lf 1433647) (lf 9371729710346070769708) (lf 1433647) (lf 1433647)) (node (lf 62127843418129) (lf 118756383326216) (lf 62127843418129) (lf 62127843418129)) (lf 3375385) (lf 123158389325908))) (node (node (node (lf 112161729937546) (lf 9371810759746200797200) (lf 112161729937546) (lf 112161729937546)) (node (lf 135802102669463) (lf 918829987132964910) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321749) (lf 792716006379618326) (lf 6510321749) (lf 6510321749)) (lf 3195235)) (node (node (lf 100615582834823) (lf 100065759117336) (lf 100615582834823) (lf 100615582834823)) (node (lf 17114325151) (lf 7896107283534492270646) (lf 17114325151) (lf 17114325151)) (node (lf 16175145191) (lf 135255903092846) (lf 16175145191) (lf 16175145191)) (lf 900827138461597726)) (node (node (lf 1035927981531652258) (lf 7084369466302363254814) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729796874249) (lf 123158993305676) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577650871) (lf 8560262142076933308496) (lf 16577650871) (lf 16577650871)) (lf 105558753960000)) (node (node (lf 131403519221903) (lf 9371765739143089799212) (lf 131403519221903) (lf 131403519221903)) (node (lf 1080987069898653840) (lf 747672313524437000) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3506477) (lf 5829855753602429288464)))) (node (node (node (node (lf 1105927) (lf 8855148803294062952464) (lf 1105927) (lf 1105927)) (node (lf 3288702993) (lf 117659287601196) (lf 3288702993) (lf 3288702993)) (node (lf 103367511432038939215151126) (lf 891787501600555016) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3440961)) (node (node (lf 783713206178758790) (lf 6346391613663047041048) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362543129) (lf 100061195714612) (lf 4362543129) (lf 4362543129)) (node (lf 70925010313305) (lf 127554489745446) (lf 70925010313305) (lf 70925010313305)) (lf 3441023)) (node (node (lf 1261056277933662216) (lf 7896125281440327368728) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 1630403) (lf 9372026953419035902006) (lf 1630403) (lf 1630403)) (node (lf 69826572574827) (lf 8560081975002093977638) (lf 69826572574827) (lf 69826572574827)) (lf 864785690951942188)) (node (node (lf 3825606665) (lf 7896107270340352737310) (lf 3825606665) (lf 3825606665)) (node (lf 8560226109437932765320) (lf 1144046255204073556) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 115457138711704186634616894) (lf 1144024269602144328))) (node (node (node (lf 1122313) (lf 7379481334988652527632) (lf 1122313) (lf 1122313)) (node (lf 132504104607917) (lf 918829986595897390) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287348761) (lf 130851414065166) (lf 53332287348761) (lf 53332287348761)) (lf 3391821)) (node (node (lf 114910844559497) (lf 94568200896536) (lf 114910844559497) (lf 114910844559497)) (node (lf 94905178124558540946620442) (lf 13690830900) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1892547) (lf 118759604551736) (lf 1892547) (lf 1892547)) (lf 79170474893328)) (node (node (lf 10551960982613777399822) (lf 7084324430306089467934) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 127008023060679) (lf 123158187999296) (lf 127008023060679) (lf 127008023060679)) (node (lf 1144046262788341934) (lf 972874285125926960) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 1080959579020197934)) (node (node (lf 26941055131685) (lf 1144001175227105310) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432139) (lf 82472499068936) (lf 14027432139) (lf 14027432139)) (lf 3482023) (lf 15033172035))) (node (node (node (lf 1400971) (lf 7379517363785671557136) (lf 1400971) (lf 1400971)) (node (lf 31339772796967) (lf 864786791604420654) (lf 31339772796967) (lf 31339772796967)) (node (lf 1008925627905540248) (lf 96767089967126) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3359067)) (node (node (lf 47832447000599) (lf 819738698689445912) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243487) (lf 1144031961552699444) (lf 4228243487) (lf 4228243487)) (node (lf 15638257863) (lf 13288603718) (lf 15638257863) (lf 15638257863)) (lf 83568521404440)) (node (node (lf 55528894341157) (lf 8855220868584682405918) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453641) (lf 9371864833728054919240) (lf 44535120453641) (lf 44535120453641)) (node (lf 7718199347) (lf 8560226106682844512324) (lf 7718199347) (lf 7718199347)) (lf 100061195821110)) (node (node (lf 61026049810471) (lf 918828887084269612) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192721) (lf 9127854088) (lf 62128917192721) (lf 62128917192721)) (lf 3359007) (lf 139646433132611))) (node (node (node (lf 25840603766799) (lf 8855337954478412857360) (lf 25840603766799) (lf 25840603766799)) (node (lf 7010591510958326464662) (lf 11677630510) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338135) (lf 8560226081394077073430) (lf 6510338135) (lf 6510338135)) (lf 3309929)) (node (node (lf 118208171532435) (lf 8855256894083166552088) (lf 118208171532435) (lf 118208171532435)) (node (lf 11806208975238779568176) (lf 7896125297933001785398) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 131957033582792) (lf 7969741127546529169444) (lf 131957033582792) (lf 131957033582792)) (lf 13087522846)) (node (node (lf 3288653861) (lf 819741999237611550) (lf 3288653861) (lf 3288653861)) (node (lf 119310502125765) (lf 1080976068271833164) (lf 119310502125765) (lf 119310502125765)) (lf 1144050110474928310) (lf 1008911880586788928)) (node (node (lf 8781442908838841073806) (lf 7896071249239915102252) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 7674638242969750470664) (lf 14430134419) (lf 14430134419)) (lf 3391797) (lf 7084234350616960499728))))) (node (node (node (node (node (lf 1335431) (lf 8855121781696298680336) (lf 1335431) (lf 1335431)) (node (lf 3288719405) (lf 109962706092076) (lf 3288719405) (lf 3288719405)) (node (lf 1531272257522516036) (lf 7674674271766769500168) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3359031)) (node (node (lf 96216999387275) (lf 9371864802941729341456) (lf 96216999387275) (lf 96216999387275)) (node (lf 9076653868811560468630) (lf 963865983540953134) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523603999) (lf 114360215797796) (lf 8523603999) (lf 8523603999)) (lf 3375473)) (node (node (lf 7895918115861830975622) (lf 864774696976515096) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11806492703664571351088) (lf 117659958689846) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1925291) (lf 8560081973902582349860) (lf 1925291) (lf 1925291)) (lf 1080953531370700830)) (node (node (lf 3288653833) (lf 7379562407478526738462) (lf 3288653833) (lf 3288653833)) (node (lf 119310502125705) (lf 14362001492) (lf 119310502125705) (lf 119310502125705)) (lf 16577798329) (lf 1144019869408149568))) (node (node (node (lf 4765048839) (lf 7084324422609508073488) (lf 4765048839) (lf 4765048839)) (node (lf 4362477585) (lf 1008900880974118956) (lf 4362477585) (lf 4362477585)) (node (lf 135804116066455) (lf 8560262102494514708488) (lf 135804116066455) (lf 135804116066455)) (lf 3178821)) (node (node (lf 44533509398537) (lf 7526983234382605828120) (lf 44533509398537) (lf 44533509398537)) (node (lf 105565532897432) (lf 900825483422728244) (lf 105565532897432) (lf 105565532897432)) (node (lf 12987084341976450695256) (lf 107763951239216) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 774708755769425936)) (node (node (lf 119307280507017) (lf 123155503644696) (lf 119307280507017) (lf 119307280507017)) (node (lf 46734412128261) (lf 8265042170506912530496) (lf 46734412128261) (lf 46734412128261)) (node (lf 13503521126143666995246) (lf 7969930279830390702118) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 963864884029186092)) (node (node (lf 1400875) (lf 7896125284738862252062) (lf 1400875) (lf 1400875)) (node (lf 5167996939) (lf 13288562758) (lf 5167996939) (lf 5167996939)) (lf 140203706269886) (lf 963882476215304259))) (node (node (node (lf 84122371432583) (lf 8264925050528321617936) (lf 84122371432583) (lf 84122371432583)) (node (lf 1080969475564880016) (lf 7084369475098456277038) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 53332287234073) (lf 8560036925811680657422) (lf 53332287234073) (lf 53332287234073)) (lf 3391829)) (node (node (lf 12013723795) (lf 783709901536215064) (lf 12013723795) (lf 12013723795)) (node (lf 4362575925) (lf 1144026463994478644) (lf 4362575925) (lf 4362575925)) (node (lf 7047258149) (lf 108864805060676) (lf 7047258149) (lf 7047258149)) (lf 1008885487811190800)) (node (node (lf 122058542669966) (lf 8264916051025648255006) (lf 122058542669966) (lf 122058542669966)) (node (lf 963880284776317062) (lf 1080969471202066496) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 70926084153393) (lf 7674728341350577111096) (lf 70926084153393) (lf 70926084153393)) (lf 105557613084724)) (node (node (lf 11879686315) (lf 9372026940224896368670) (lf 11879686315) (lf 11879686315)) (node (lf 1679557) (lf 90169080578056) (lf 1679557) (lf 1679557)) (lf 3211535) (lf 16107724912))) (node (node (node (lf 11611021451) (lf 9371765723749927010320) (lf 11611021451) (lf 11611021451)) (node (lf 93696104730989123407855638) (lf 7527172397661583638574) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778315) (lf 135249997512726) (lf 778315) (lf 778315)) (lf 3375457)) (node (node (lf 47832447049751) (lf 83568521281560) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953575583) (lf 7527136373262611120182) (lf 12953575583) (lf 12953575583)) (node (lf 16577781959) (lf 13959692368) (lf 16577781959) (lf 16577781959)) (lf 1143997876692082712)) (node (node (lf 1368103) (lf 918821190502875166) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 139651399532616) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826975162423) (lf 972885280242204740) (lf 69826975162423) (lf 69826975162423)) (lf 900825483422752832)) (node (node (lf 91277957943850287122169870) (lf 1080958476085526572) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132506252353737) (lf 8560027915313891016712) (lf 132506252353737) (lf 132506252353737)) (lf 3522847) (lf 1080981571400237142)))) (node (node (node (node (lf 1597579) (lf 711647909451644944) (lf 1597579) (lf 1597579)) (node (lf 4362477615) (lf 112161729380396) (lf 4362477615) (lf 4362477615)) (node (lf 65426915254343) (lf 7969876220142187741192) (lf 65426915254343) (lf 65426915254343)) (lf 3522871)) (node (node (lf 96217938911371) (lf 131951059927056) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772813337) (lf 8855401021365870575662) (lf 31339772813337) (lf 31339772813337)) (node (lf 17114587351) (lf 135250937036836) (lf 17114587351) (lf 17114587351)) (lf 3449251)) (node (node (lf 7896026205551422750854) (lf 9371810764144247308312) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953567408) (lf 963870381587464246) (lf 12953567408) (lf 12953567408)) (node (lf 1925325) (lf 7305793448880598712356) (lf 1925325) (lf 1925325)) (lf 1144001175226966046)) (node (node (lf 7046750217) (lf 7896071241543333707806) (lf 7046750217) (lf 7046750217)) (node (lf 128107668906181) (lf 131955757547606) (lf 128107668906181) (lf 128107668906181)) (lf 1777849) (lf 13422362691))) (node (node (node (lf 13355786375) (lf 774698306382430224) (lf 13355786375) (lf 13355786375)) (node (lf 106114751783085) (lf 8855401020266358947884) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076798002144061472918) (lf 7305586271203111387150) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227975)) (node (node (lf 11879456911) (lf 9371657641756916432920) (lf 11879456911) (lf 11879456911)) (node (lf 499739) (lf 963875879145439284) (lf 499739) (lf 499739)) (node (lf 123710025179345) (lf 127555160834096) (lf 123710025179345) (lf 123710025179345)) (lf 107212047810576)) (node (node (lf 119309428007049) (lf 1143997876692221976) (lf 119309428007049) (lf 119309428007049)) (node (lf 112163609419970) (lf 918839882737614912) (lf 112163609419970) (lf 112163609419970)) (node (lf 140203907735727) (lf 828759097049808944) (lf 140203907735727) (lf 140203907735727)) (lf 1144008874291871788)) (node (node (lf 90068884478223274941366282) (lf 117658348077086) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249052440094493458500) (lf 828759096714264624) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 70927023611969) (lf 1144026463994478659))) (node (node (node (lf 900803498022609030) (lf 900799095143563280) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7717953587) (lf 819750795330633774) (lf 7717953587) (lf 7717953587)) (node (lf 14564384969) (lf 792711608333107214) (lf 14564384969) (lf 14564384969)) (lf 3539285)) (node (node (lf 1237015) (lf 7527055291976643887128) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 16107044916) (lf 4362592311) (lf 4362592311)) (node (lf 7449944167) (lf 135253084520516) (lf 7449944167) (lf 7449944167)) (lf 1144003925214478352)) (node (node (lf 417827) (lf 7084333437505344225310) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 9371909865326282195008) (lf 1646665) (lf 1646665)) (node (lf 16175194321) (lf 8560226100085774745656) (lf 16175194321) (lf 16175194321)) (lf 117653516083252)) (node (node (lf 11879686309) (lf 7895990184446622285868) (lf 11879686309) (lf 11879686309)) (node (lf 44535388905489) (lf 107761266884616) (lf 44535388905489) (lf 44535388905489)) (lf 3440913) (lf 117653516222531))) (node (node (node (lf 1417361) (lf 864770298930003984) (lf 1417361) (lf 1417361)) (node (lf 135802505339063) (lf 8855337970971087274030) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827027) (lf 747680010105831446) (lf 1827027) (lf 1827027)) (lf 3490145)) (node (node (lf 87421443301511) (lf 1143997876691959832) (lf 87421443301511) (lf 87421443301511)) (node (lf 17114325175) (lf 8265006136212335362102) (lf 17114325175) (lf 17114325175)) (node (lf 1908841) (lf 14496563288) (lf 1908841) (lf 1908841)) (lf 819741998096760862)) (node (node (lf 127005338427527) (lf 1008893184392462366) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259970569) (lf 9372026963314640552008) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114783927) (lf 8560226107782356140102) (lf 17114783927) (lf 17114783927)) (lf 12885450816)) (node (node (lf 105015240155303) (lf 100067101294636) (lf 105015240155303) (lf 105015240155303)) (node (lf 1080987069898653896) (lf 7674593206973476683784) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 3391789) (lf 1144046257687216240)))) (node (node (node (node (lf 2483101701) (lf 86871082516496) (lf 2483101701) (lf 2483101701)) (node (lf 62126769446959) (lf 8855355984270085161004) (lf 62126769446959) (lf 62126769446959)) (node (lf 65426780905495) (lf 7674737322161552801800) (lf 65426780905495) (lf 65426780905495)) (lf 3350935)) (node (node (lf 783705509597364358) (lf 8855446040869469945872) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4362543157) (lf 9372026949020989390894) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 107763280150566) (lf 1843297) (lf 1843297)) (lf 3359103)) (node (node (lf 48932092846103) (lf 9371846792941266337816) (lf 48932092846103) (lf 48932092846103)) (node (lf 614467) (lf 8855401025763917086774) (lf 614467) (lf 614467)) (node (lf 1679533) (lf 1044925282094219300) (lf 1679533) (lf 1679533)) (lf 94562496708652)) (node (node (lf 3825508361) (lf 7527172388865490616350) (lf 3825508361) (lf 3825508361)) (node (lf 128107668906121) (lf 139654083887216) (lf 128107668906121) (lf 128107668906121)) (lf 1007723) (lf 963880277192015939))) (node (node (node (lf 11208417415) (lf 783705503489703952) (lf 11208417415) (lf 11208417415)) (node (lf 132504104607919) (lf 9372026947921477763116) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106603593) (lf 96766553096206) (lf 48934106603593) (lf 48934106603593)) (lf 3424585)) (node (node (lf 11879456905) (lf 7084324427007554584600) (lf 11879456905) (lf 11879456905)) (node (lf 1007679) (lf 963880277192015924) (lf 1007679) (lf 1007679)) (node (lf 15101264080) (lf 107764488110136) (lf 15101264080) (lf 15101264080)) (lf 10939924496)) (node (node (lf 10551816850382935736334) (lf 9372026936926361485336) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12027664485213765386246) (lf 9371864829330008408128) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9372026984762366017710) (lf 7969930285327948841008) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 11678277678)) (node (node (lf 15772016811) (lf 963857187447930910) (lf 15772016811) (lf 15772016811)) (node (lf 1495245658989871172) (lf 6051171642093026263048) (lf 1495245658989871172) (lf 1495245658989871172)) (lf 3293443) (lf 14362001475))) (node (node (node (lf 1138699) (lf 1080943082922737680) (lf 1138699) (lf 1138699)) (node (lf 11363464596172608782372) (lf 7379562416274619760686) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 123709622395033) (lf 9076770939857856561166) (lf 123709622395033) (lf 123709622395033)) (lf 3490135)) (node (node (lf 30238650343447) (lf 8264925054926368129048) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309039) (lf 139646433132596) (lf 4228309039) (lf 4228309039)) (node (lf 6912794663) (lf 127556637229126) (lf 6912794663) (lf 6912794663)) (lf 783709901133471768)) (node (node (lf 1466531) (lf 783713202218582046) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 112163608428616) (lf 40136939708425) (lf 40136939708425)) (node (lf 16174948529) (lf 8560181070686570725444) (lf 16174948529) (lf 16174948529)) (lf 900827140072210486)) (node (node (lf 26941189316623) (lf 819749693805723692) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192777) (lf 127552476479496) (lf 62128917192777) (lf 62128917192777)) (lf 3408153) (lf 131948912214083))) (node (node (node (lf 1171471) (lf 7527172381168909221904) (lf 1171471) (lf 1171471)) (node (lf 100617327796375) (lf 7896125293534955274286) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321741) (lf 7674674279463350894614) (lf 6510321741) (lf 6510321741)) (lf 3309923)) (node (node (lf 118207768879239) (lf 819738700702728216) (lf 118207768879239) (lf 118207768879239)) (node (lf 9371810785588483047582) (lf 9371846809433940754486) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 132506789404873) (lf 15972958318) (lf 132506789404873) (lf 132506789404873)) (lf 918821190502998046)) (node (node (lf 1035923583015338118) (lf 7379517371482252951582) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745161) (lf 131955086458956) (lf 57730333745161) (lf 57730333745161)) (node (lf 140204310323383) (lf 972891877311971408) (lf 140204310323383) (lf 140204310323383)) (lf 963875879145463872)) (node (node (lf 131403384971407) (lf 7527136367765052981292) (lf 131403384971407) (lf 131403384971407)) (node (lf 1080987069898621072) (lf 6789194527430081380360) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3359023) (lf 6346364587667236257808)))) (node (node (node (node (lf 1006706695) (lf 9371657637358869921808) (lf 1006706695) (lf 1006706695)) (node (lf 7583703085) (lf 123156845821996) (lf 7583703085) (lf 7583703085)) (node (lf 119311441748167) (lf 7969930263337716285448) (lf 119311441748167) (lf 119311441748167)) (lf 3473729)) (node (node (lf 1187857) (lf 6420178589958019465240) (lf 1187857) (lf 1187857)) (node (lf 106115288719513) (lf 963870381587218484) (lf 106115288719513) (lf 106115288719513)) (node (lf 70925010313297) (lf 130853024677926) (lf 70925010313297) (lf 70925010313297)) (lf 3473791)) (node (node (lf 10268893321) (lf 8855355973274968883224) (lf 10268893321) (lf 10268893321)) (node (lf 1663171) (lf 7527172407557188288576) (lf 1663171) (lf 1663171)) (node (lf 69826572574823) (lf 792724802472640550) (lf 69826572574823) (lf 69826572574823)) (lf 900827139401121836)) (node (node (lf 7046897713) (lf 8855337962174994251806) (lf 7046897713) (lf 7046897713)) (node (lf 8560262138234951729288) (lf 9372026971011221946454) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 115457138711704186097745982) (lf 13690830915))) (node (node (node (lf 1677860873) (lf 7527055287578597376016) (lf 1677860873) (lf 1677860873)) (node (lf 132504104607889) (lf 11677368366) (lf 132504104607889) (lf 132504104607889)) (node (lf 48934106505241) (lf 135249460641806) (lf 48934106505241) (lf 48934106505241)) (lf 3440973)) (node (node (lf 936845489248256136) (lf 774702704428941336) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1564851) (lf 112155823800372) (lf 1564851) (lf 1564851)) (node (lf 1892515) (lf 127555697705016) (lf 1892515) (lf 1892515)) (lf 107212048072720)) (node (node (lf 86441664369572064459407374) (lf 7527046288075924013086) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 118210990497927) (lf 131954281152576) (lf 118210990497927) (lf 118210990497927)) (node (lf 1974385) (lf 1044931879163985968) (lf 1974385) (lf 1974385)) (lf 1144009973803499566)) (node (node (lf 11068316686594672508964) (lf 8265105202209998159902) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1679563) (lf 6124994647185017716744) (lf 1679563) (lf 1679563)) (lf 3514795) (lf 15033983072))) (node (node (node (lf 1663115) (lf 7527091316375616405520) (lf 1663115) (lf 1663115)) (node (lf 65424767508503) (lf 7896071250339426730030) (lf 65424767508503) (lf 65424767508503)) (node (lf 778333) (lf 101165136543766) (lf 778333) (lf 778333)) (lf 3391835)) (node (node (lf 30238650327059) (lf 864774695634239512) (lf 30238650327059) (lf 30238650327059)) (node (lf 8523341871) (lf 1080987063388209204) (lf 8523341871) (lf 8523341871)) (node (lf 15638257831) (lf 118761215164496) (lf 15638257831) (lf 15638257831)) (lf 107212584943640)) (node (node (lf 55528357404677) (lf 9371729702649489375262) (lf 55528357404677) (lf 55528357404677)) (node (lf 57730333745223) (lf 13422461000) (lf 57730333745223) (lf 57730333745223)) (node (lf 2023543) (lf 9076734940747651481668) (lf 2023543) (lf 2023543)) (lf 107214598209590)) (node (node (lf 61026049810447) (lf 11543150636) (lf 61026049810447) (lf 61026049810447)) (node (lf 123709085556937) (lf 6125057697579801018376) (lf 123709085556937) (lf 123709085556937)) (lf 3408159) (lf 139651063988308))) (node (node (node (lf 25840603750411) (lf 9371846788543219826704) (lf 25840603750411) (lf 25840603750411)) (node (lf 9076653869361651925158) (lf 117659421818926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523620447) (lf 972859991474765846) (lf 8523620447) (lf 8523620447)) (lf 3391851)) (node (node (lf 100615985488007) (lf 9371765728147973521432) (lf 100615985488007) (lf 100615985488007)) (node (lf 96718788228421268288241712) (lf 8265060179407863906358) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449960523) (lf 8560036937906308562980) (lf 7449960523) (lf 7449960523)) (lf 86867056287774)) (node (node (lf 3825524773) (lf 7896026205547059920926) (lf 3825524773) (lf 3825524773)) (node (lf 128106595147973) (lf 1144026463994544204) (lf 128106595147973) (lf 128106595147973)) (lf 2023657) (lf 1008911876090257472)) (node (node (lf 8781505959783715651726) (lf 8265006130714777223212) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 117661905731730) (lf 7969786148149640167432) (lf 117661905731730) (lf 117661905731730)) (lf 3424565) (lf 7379382255796850196496))))))
set_option maxRecDepth 524288 in
private def p24818 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15641c584fc82ef00ec0bb462b803e07b431580449c5f00ac09280529c5b00ac0264e2b823e0132714c02b024a0132713c02d009907d60fa80969c4b1824133433b804a0cea711c29f061538861628d138396141c6894e1f894e135c3344e1d804607b40ed84d4836f06dc2624e1b83b6149a6fdc3dd171d37161e383329a2701740dc499d85ce0c3a34cc00501991a560e88dfa8aa307442a882428d1f138c6d1468b85ea124c0a3467f8cfe267406b8af48cff037406c89768cf70b9c0a04679805a0142330c6611a1633ec0c48d0283e700b40f94677805e0d1a326c02f0c9919c6271834a8cdf0a4c550466580ca0052331c48d028d19863308d07030a33fa330c18d033e33e20f9c1f309ca36ca32fc65f1a260d44688465f86ca0d64687465d89d60d2a326c4dd0695189618d8e1a88c737142314137826604da09ec133027914f6145853c827f04cc09f413b826604ea09cc133027116762ca859c8b3f16542cf460f8c4a183a2f3c6250bcd190e338866e8c8319c432646178ce2190a2edc6710bb5173630b85cc8003199400046338cca18ca2e5c6650b9517ae34585ea8c7b1a2c32046398d1618e22e8c68b0ba118de34786368bff1a3c2ff45e98d1e17a2280c6950a01135e34a84d6857b1a5415e401b8d2a006a309c6950c7916de34c85b68c0f1a6430345018cfe1402265c67b099517ae33c84ca897319dc25c446d8cc211b22dcc66308d916de32e846c89af197c23642bd8c260af20d7c5eb035d006e2dc801a800316dc00041ed804607b2013c02709ad36f618f8dbc9b6f0b946db41b982aa06e20bac15302e90ea618f83a886970c741a5425382ae094a1ffc32107fd36be01b8dae839305540e441f1806607c22bcc2ef0af1368601d8da0865f0c6c1974e1b87860cba70cc0e9002936d605b804c9b4f138c6d342738cd212920f5c12b03d509a62478db483d700b4029417982a609cc274817482ef054c0bc817704d207aa70bc417124938562008e138cd2191e34a864686770c5419d41c98a0e072219cc4d106710cee208833a9c2304a4029434989ba0c7401783489b7711fc6dd4e0f8256014a706c48b0969184634c8611057918d6174830e8b8b01142e286170c6a0cde18a83369c1704ac027483d82a620f2704c5750505381e08f80528d2715d421644d58106172431741f183e236aa0f6c4d5067107260f681c900c206e233ac6930cea12e2702c5030a31380e28185388d070484341454d8a9a136429c433186360cc2700c1b7058936be26f8dae871f054c0bc4331871e0cc26ffc1f31b5511be0978054885f0bd42498144838f071c162442d885a11bc2174da580763692346c31b06610a16015805285070a0c15f82848b931a342e44345863a0d1241ec03b107937f617785a49bf70134086c00300e904260868005021137e62b78dac9bef37dc6fc8c8b032e32fa6fcc19b034632126fbcbd7179a06645e3416382a2058a6fac2d3090237226f9c3e71be3115425b45f38d1617ca137c1a903cd09b6137826d0589041e06081069bdf16ac4574ded87ba0f545ba4d8b83ce16546c54deb818203326f4c05b012d379e02d80748193032423943b985ca0ee230ac2bd0c4a18526f2c2670d3a182e347860a86670c6c1994de380b602526f0c2e50615377e00384c489af135c19cc31506711a460a984e5098918ae31586910b8537760d881f88c931a3c3244ddb85a20bfa196c31306593766348862a9baf375c6ec8c9d02fa322a6ecc195031232026ebcc83195e060c6494dd583620b126e9c14505ea0bc404d4dd189260bd42d34dcf87a602a229dc2ed0a7537266e484a68af3123c2bc85a49b9b04cc16c80d70275372e2548dc98606371e33786710c413716174848b0b4a138428184c488c7122c6e143b9836208bc0ff43b38766118c1dc4dc385d2169a6e0c41d1b7f16ec2f0416582a205922dac00b000a124404a45b3800216d42d94dbd8a120ea21a6c039069936ee254859f1b7335fc3334db7845e0c2a2ecc66b084f1a3c2ec434d863a109c273834c9b6b0bcc2d44db382a605da6d7c1531b5d36c60a984eb02ed36be13881789b5b0bbc2d14dab82a6137c0bb46838182042a0b9c15302e50dfe1bf84dd1b4d07be06182c483d707bc0f582c48cb71a0c32d4347863a0d1a6d3c31d0691369618e8da68b83179c25485c10ce517766d285dc9b53146c0ff4da789d60d220bdc15302f5041606081049b4b1a643334da3863a0d326d0c15309d605ea302c5c10c0918a63498628907b13ac0bc46518d32194232bc6690bdf1a542f746558ce2195a2ddc5bb0ca91a5e32b86710c191a26116821710791a1e2a486970d321a1a2dec5bd0d11367e16182029b3b05540ab82c49b3701dc1014d998306323a29ec2cf0a79174e2de85d1015116fe2df85d2819303240a24d978c3617f634a85fc9b2b0c7c19084729b27092c12c4d9187f6107229ec24b04cd14ee0788144813714ec25d853c81330264001809a9b1f1a8c17f86238b82188a6c5cd8b0b3d363607a81309b171a7c2fcc68b0bf117de34c85f69b13030400a4d87826608b41698303027a361630c8d838d3217726c0c6a10bcb19c42f24d7f8d321a5a183c303060b1a5c34c861885530c1c1548304895b04cc24082d3027512ae256845f095535f614982cf0609) (q (ReplayFast.packedGroup 6 0x3e66016838e9b0314847af8d811d713e5e2b78f1a9f2b111408e4d91887236427c9c4871b9936867638da102e600dc2164be997d2060c6154f91859e0a4c1804f8f99463d2c5ee4f8d813633da156c2ad05f93e2e7828ed29f1336542624f87848a3292727cd191c9e34b27c2cf430d453e0e41e842c9f0303dc19f842c9eff360409d4e478b3a391c09d4da99d7236a47854db3806636ca7b5c1b305893d7e2438f5e81573dac0554e1981de38620f4c5f903d1174e2e985e29efb16fc2fa4f7b813230da7bcc2dd0279023e048808e9e8301f416e8f409eef36141814f6583623d924adc2d105a6256a7bac10102893dce16181b6811f023c00a4f71828a03240854f6f91f62c5406c89809edb176c31042698ada09a22bbc57709893dae2df86209ecb07ec7b281fe9ed333846438183193106de6ce81b705893d9e16982cf13013d96019838e9ec713ec2ad4f6186360c741cc4f5f80fa04f27aeca8100fa26c27adcf071b993d660a281470062025a7abcd8505f93d56005810a9ea70f146734f5187ea34e27a7c3f519cd3d361e28caa9e9700b40b94f49848a32d27a3c24919693c4678d8f111ba116a624982f50b513d1629984c49e87188c1804f41890a04f279fc0d7026d3cf631183029e77039c242813a9e3b0a74154427f82da09fa780c5730989373e16e8dce9cc70b7c7314dbb8b2a36ea343c5ad0d0d05de27581769d030b7c740459788fa3c720fac2151e0104e62428138816b02d40fa45018b2e14020d7c14d035d1676243859c9ca70b6c729432d80320cb279cc2e70cc5197601d865c9e6f0b9c7724f3588ee0f44254459d85c21672729c4831ca537f62458dfc9e670b2411082fc84bf121c6c18d7f0276097c2ce4f318b5e11fc2534f2f81ae12b2796c52f1ba137066e0813a9e570a441544e41827a39040554f29890a036409d4f27887a12aa792c23b061d3c8e24085950b5612a46dd86670a36360c1dc807702793c862538f1f9b72167278ec4351b211a1e16a8521042e1a1a78dc49305ea169213ec0f105da09f278cc2e71cd130c62078c309e2f0bcc29785a29e2b15ac262425d85720b3c17e825d03c5377e0048dde9e270a8c1c74f1189c214e20e7c1cf02c53c3e2ac80bd07e53c3605c80509e17121c09e4f0982c6321a783cd85060136c601d8db09e0b17cc30f4f038cce12922a6c5030a991b0e3618f01104e08344394f018412085c41946c390422124111883a8d7f1b0c21a86be9dff140c3484efd8aa613f277dc4811dbd3be616983008273036409c4ef78a1211ca77ac15502a607e2080c0fd02020052779c1b503fd3bc628684c49ddf087401f80ac9ddb0bb4248810302893bae23e847f169d3ba617680f102813b9e24880f302853b9624880f3028903fe17680ff02813b8e2ee84aa89ef13dc770c33d07313b7e09e81c58bba129a0e0c1c5055a070276ec47f090226526aecd5d18420d5c6b74edb8a9e381276cc3fb08721012769c2c904123b4a76bc2f3040315b424785a483fb080416081fc9dab081c769c1a903853b3e2978ece9da303dc0984ecf85e6169a766c69d0b393b2e22c8e6e9d9312242594ec789d205d2762c2071d553b0e1888ec185ca090a75fc2e51cd13af60ac82549d7700cc0b941e5835205a40f24eb985c2121c2cf4eb787ca12da75ac2e906193ace10f8eaa9d630b9411a830a9d5f0f443434ead8afa164a731c20d1cc536a603b8da89d570b2c125828d02b2095474b81c49d5315bc2d24ea782d2078a752c3b508ce128a751c1bf0572095a750c5f31d353a7e1728237061d3a76125828f08d709642fd86030c22190423584049d3706a410681c29d330b24748861b05fe0acc15881c304b23a5e2ff85f09d2317bc2fe8e909d2b116425b4e93891212d2748c1c305720962747c46508093a3600084b89d170b542ce4e89852e376a711c2e31c453a1e726841c9d0b07447304e83807204c2740c5210b3d019e0338014875b0eb42004e7f8c0a193a73ec55f019e0a0a73dc48b096539e603580cb002939de30585e09ceb13940ba4e739afe167a258c48b096139c60c08d1c9cdf0fb425b4e6d854a0c2a735c2e909160c342c185a49cd30a941864e6785d207441874e65845e3952231c4b707da118a226c489089a12ca731c5210d0d398615283109cbf0fcc25b46878d0e167a728c2f11ca139766c0813c9acb139c1a244639c8a2c2c5c48463047618d45cb846304760f941f4831116ca0cbc5bb83231cb20a942c1858f171e39742b48d649cbb2d945c484451251118e7228b0b07ca146426084c308c62e5c1f483e51c8a146426084c308c62ddc25d832f1cb215f472e8b8f0ad22d945c48323086e359272ec58f0b160c4405e8e5b82c637da72cc489089612ca72bc2351cab0b941874e538ad216722dcc5b9075d394604686629c9f137c0ba4e4d8caa1a82725c3a908e5392615083109c8f033c2af82809c8b0b8c150830c9c8700e41a3429f85c60a7c1864dcf80fa082c09e8dcf1c8317442f1464d871219326c4c0311b1138fe06182529c7b142c1624e3b806a369a71cc6110bf6096271bc6110bda070a71ac491028d194e3298418837306e4162450b8a1606e2210c473018a0ffa20fc421083e11ca1c5c38b0c4938ce1da85b98c7a16e21bfc03b06fd0cb6264832c9c63) (ReplayFast.packedGroup 6 0x20e641c8f3b108902965fb80a1014a2f4a68ec80b0436409265fccbf1909307e6b68d7506c6307a685cffb205930062ee813a97ef30dc7f18caa838b12040e2813a834711f4253418b8316068c5fb8183033639c20d1c18b034606347384bf797c6063c67d418b83162fdc0bf81971ce12fde69081811811062e6858cff03162f9a5f5cbf71a3234740d18bea97ef40c4600818d17ed40c60c7818b1a5940be0bf8c829f73082c52f4f5d9f723d7264fc1db03ae327a7aecf5d1392087441d4fb9844e3ee2816c94f040e24f2815d02b12720854405502b84120884406502989020b4c813c4a90bba04f2812c93d043a204a807c2dd1df5299e1ec83d314cd3fee107821b12713b7e24082d31dbd3f4e32184aa9f73083c10d882090f7110c43d40ab81560aa27bac215044222c27afc47d08313d560018f549ebb084410388269b5335fc6c181b104620bac6d44f25890a039c09f4b5185aa0b4c4e2427b85d23c920e3c1c70291079610f852103c90186030899c83ef092c80a41e984f607a45a881f698b703d40b5828284f707a404f824916a2058c7dc41e983d20ba4187827b18b608bc7ae4c5b83d209ec1748fd31eea058c152820102123dbc7af8c5a9fa70a847ba4f6f9fa63dba7ebcffb0a613e261fa8c549eeb3ad40f44ddfa00e377c26241c7838e0b127aec09f01323d7404f80731fad38f600582511c7909ee0f4827585ea36747c4410b80160bd47cb82010215071e13d8f7480c33c6c7d982f50926051413a868b1ba23dd416281c700c1024e005800501253f5e1fa8fd718713fa60bf8c869bbf377c00780929f9f094c1624fb999063d7e7af8a1e9eeb031c1294f5f82b22b327a2c2d91fd105c60b882829b1f032c0478ee89797090c4ce4bc79d2e0702549cd8f1ca528ce0738de4915703dc01481308a8b12447ba41e983d22e520d2c159045600fc14d81a48a1707444ce41e98a8a07a411381f683d32e4c0f48b3c83ef145c0e8900e83d315145198e611cca39244ce81f715262f1c7e7850b03d222aa5e3ca93013e2f2c56fcfb9019928ce0e8854491d70b7c7af4545813e2f1c2a282f9049223ac56f8cb491d715145e388eb013e0be47a348fb85d60b0a475c545058e0b545e385ad14660ae60ac829705fa186c2f785fd04af095c15c8f448a8b151456645e982b232422dfcec1061915162a281631922056450f4545959a2f1c04f8b930a8a09244ff815902c6320a2a2cbc7204a0b947228a1f1cd223ac0ac82cb038217c42ff825704963f3c47d81a5838217c42fa85e90b7e06942a28eeea04b2f1c04f8243133a39240fb8163204627444f981e9128d408e0ac8c82a0430fd4643501f83c2347a80ec2c704b1406e0d581c2a01716b4805501983a2091280bc2c706053bce03a8de71de540560d482cb0579404e00580cca0231254239500f813e0fd47eb8caa9fa73f4c493500d85163d5a805c22d196940261fa8c38a00f00340038092a00b002c0028096a0070a3c133500187fa094a7ecc2e11fb13ffe12582569f0b0b547c24ffd897e130c29a4ffb8026094a7fccd831afe36a27fbc4530aea164a736c2e71cd93fd606e8de49fe709441404ff1859e0b5458d42039b0635fc7858eb900ee080a56fcab115be16b457042038a36080a7f7c5ef03853efe28784c49f7b0bb47df41f79f7a294c16d8a9480c307dc0304de585b615a46f28e529b67176c301427d9dd203c46d9827c9c8f094416242c39b0635fc72382c31b513fb62ba80f91c1236c47d54feb859e0c026d4c2e11b513cee16c8f3a9fd3039c24282671cee04ea6f0c2371bc13f9e2ff85e091d723ac550829b11f523ae14a828d11d53f967f28aa1052e2bba7f2c28d05222ac27dcc005009932fe7dc8cbe9fc7028c5e54f45859206fa298c5311e893f8616481c2915700fc4554de383fe07ec0198de29fbf121c170813a84bf0b8412f4f0b85c23c2a7eec45b07453f6e1248ca49fb30c046c28f929faf37b45c94fd5859e0bf27e9c0dd01ae26fa7e8c51b00ee07f27c2cf850b3d397673b826497933ae417084871cb91396272803703f1098616d84870b3a098409d4bc7843a08ac51944e583fe07e4272838e91af2f5c5e48183178d142e01f88d680c301842854fcf807e23ea7c5cf8b1f993e267c485031ba13f3616483029f9717847e4c4270231391e24382e11b0635fc7234ea985de3aa27e3c48317193eb624284391f593f1622283231f87100423483ae9f830b9c0a34fbf8922040c0a44fbd85ae0b7c58d4fbb833234726d9cdb3050139c65f68bdf03322fca6e0c52b0b45341e0e88cb499f30fec2428dc096a3089c1158b5097c32f846838e7118012f865f0818f033633e27dcc18319293ede1fa8caa9f133c6c6e8849309c23e225f0cbe103062faa7dac4bd098214d27d9c2e7061907a60b481e8952708441158a929f6306740d081871a4130b604c8c2c9f5f13d42c94fad87f637027bfc2e1090e3dfc75c4fab88a610b27d4c355182d356e1918d5a8063051401881469f4f35fc7294fa5992630dc0f08cb097eb37a40a04be997d22fd26d9c4e91b653e8e0148de89f430ffc2394f9f890a0b8472980e71efd360616e8d809f3b3e740cb818b19013e765e4817f178d3b1e0cc8c8083d301f47af852103d2178a73ace751d8e168a7cdc6470bad))) (q (ReplayFast.packedGroup 6 0x4ae83e851502c604ac3c842fb8c7a19b2095c2fb0b1e162c0958df69bbb004c0664dc7887a17747384d3b8a2634ea3cec21b1f991d5e6e383008e770bd410047358302321a2eec5dd09491c7e03e873a88531454007c513001e3a7c03a823f061e0c444ce8635059a0b8c144858f05f610a438f87350f3a1d5c3a486f5059606a42ca824b026638e2214c31d06360fac83d4321863a0c842298491085135262898d489ac7056410d8d029a9b003c6a4c51500e934ee007807480871114021811c9a6f186c79942c384920b0a69ac3231991349e1ab8bd69a4b0c7466e8d3b06aa33ca35ac3dd0d6931ce16f8e728d531aa43b8479997ba060465146a98396130400787990d521abe03780710a311aa60b28c910d5e08a40ac8d070d511e6604f81e907ba08b47a987959a0e01d235fc0cf0abe10b20d1c2fb03460c7418d84a709520f241cd8795063a0c6c1e4907b0d7d068e3cc879503451de61e984a88a6b11fc745431f807a0e7a0e5c365039613ec63941cb896e349435d84b718e60d941ca87c7096e0d941ef84c1097a349c2cc853518e6002418f8321001e01d423981d1091212340e5857f012a32b43bc8d071962166c6594779845a086439d831d002600246f18e6505d61de40878c609a4f41cc3e64d2587d20d92639c3651a4a1f1c6928e7b18e64204692831b063a0e641ef8d2718e61dc435d822d098232d40e885189a4f0c7418d836507d20e62692c2fb096e0f9c3c84c73896631cc2458489097a0c341718eac98e712dc18e800906360d941cf83e9054a01323eacc731a690d963c882fb85f60d9483f834f001241dc15287d499730b9c71a442981e610a23ead04b00a10bee17d87708d0b0b946ee465f847e39822e6c6850b9a020a17dc65f20fe0d3c18e800906360d9402880bd1a4e1f546928d3306a632e417d8ca89a6732dc17d8ca69a4f34cc69347d5869e41fc0048e2f00a2197c25e831d09fa161c1f6842d0fa934ce1b58353063a335a693c31d063633341af8cc69a4b197c18e831b1f3a33721b2c65f1a4a0c741a9836519a5349618e831b0cbe33241ac8cc68fe70bc4772465f82ca0c7466a834f0cbe002483f80511e1a41fc18d80b71a6e0d44699465f869e12f43f98efd0cbd1fce18d8ce906aa332a32fc00920fe0d3c02984bd063a0c6c69383510cbe1fcc0be82a3071e3492693c4bd0012321c0be81911a4e3c4c6a647f39a2206446a4478b9a660d5c69a47858f161e142d787f28f1716c43c54d1b9ac60d841bb836d1aad1f8e1a9835f18211e2e2d5878a8fab346c3f184370fa941fe83f908506c20d4c18d8bcea10f0dac60d5085a0fe421418e831b06da331a842c31d17a1420e1e281d100e942063e387cd0b5a1dc283fc31d0636332c66a835717a941f618e831b09f6116c025839e90f7120416c887aa0f713ec1cc507985e2051a83bc00900a534ee18e8cdd1a760d4c2c58ceea0eb0c7418d9075198e0d6c666507586a20d9c66b4fa986de3ea23f3c14d029e0af2371c3e9096d1b7e31e83ae8d7f1b7c3e887e708860f7435f86e28dbf10d421e87d90dbe0f7435fc04b0d7d1e863d083d10f8d41ce2458d949a770c6c6684c739a76105c639507181720132837c5030a0e07fa836c4bb0a3138460168e10a0d712342594cad995a2f540508c3a98c341ac630841319b541ae208840f18cd41a61e88b56a0cf0f2c1eb8b7689e715042794e2b805638aa7b0c4fb1ec1419605e8054a0c72d9c2908b64a0c302bc6f34e438846390a82fc3df06650ce60118338a0bb3d547ac4e8b8b5e3a2a82dc833043621ca82cc8d70336063c64050578b5e3cc46e38feaa0ab14846dd505385a612046e55051891a0b9c0a2504f81ae37341478fca9c0f00ac7034f9d86a633427aecf5d19692f367ce8c85192a06045e64e51852e33126b3c4411acd14e6728853897f716bc5714bf997f20d4c5fd4db9890216ac2548db90b394136826887d07962212826c3d907a62d6a49ac92d126a110448a4f1f88fe3c7a43bc3d707ba21da825c0bd0621412623a847d1db2384c252454585ce1512823c0d705b207127fac24b1fe941161118fcca087088c17f504185e6168a81fc159190d40f626e83449e4b0b647924fc788fe3f1a81dc0b70cf13c8e1708f229d230b2c7485039a0722c8c2218900a073111c22089069ce711fc73984a6a06f0b5416882cf14a940d607c8692a06725d472989948f2b346c3cc84350f29346e21d84410fa12ff65fe81811a3540c623f848108fa270a807c07d201d3de623f8481103d39c61698f28907320e44064bf780fa3de25dac2f705890d2e33484a8807300e41a5487b980212a2053ce7110f502965fb80a5176a029c61c4c0f9ac6303a7fdc47f1b95303e6078ffb184d3c7e78f84a89ce739cc333502d842a08844ea50258956371c1544fe3801601d25f7c17d03262fba5f5c2d51b7521ee43d87fe833f067c5f54d639fc6358c1ab8d709ff70d5460c4fe386c60dbc6aa4fb188ee11d45974f2188ee11d453a4d1da04a089c68e4e71888e11044024b5988862d626bac887079621fa6b6c47708ea220a67eccfd120e10f45a14cfd888610d44844bf188862d223d2c47708ea1e925f2c47f1e41067e7d88be50312067c5f64be59f622fcc0c28c08908b21145f8817d17c921160c9818719f9) (q (ReplayFast.packedGroup 6 0x4ea771c48d0ea13a3616982151eee2fda331c2f10cc53a2e23b83d320a539e606c843d03893946178808d028138d62b585338a66410270cc4791f89376e1048dda9c27116473d4dfd875a16da6f1c43d094d16963d285a49bbb11f43ad4d9587fa03f42154d8fa0a2002479c4d898b5e33ea3ecced90fb23ca23f5c5af0fd5349621a83fb094a173670984048a4f17342934cbd891e1682600c7b50a312d6e169890b9f9604ea2d3c48b0b4a1e942d347eb85aa2f923efc0d91f591f6632485e08fa3122c04d46c583d21b123e6c04900291efe2ba80f91f551ee62468663028a002602d80088f6b144426247a589c2140c26247918ade37f23c2c035068d1d7e28184e30989028e6728c3f01462f6a3adc475094d1d461f284b48e9b120460084a48e9702c46f347498a0a017c1d44009801236222a2c0090a891c960048e188e3f00247df47118012363a298c0090a61023e004808e836f00240db470b80123dca2bbc0090aed1c060048f148dfb002477f46f5801239e2376c0091e01040600481008d77002477840678012019a348c0090d21131600484c4802b002400a46a9891e15b42d04665847207f2313c28b1fd513261498fd887c32e4453f8521171d0d968318a68805700ac08f804e86430a6471a431d845a0f746e541c182b20702034c00900d2005218dc0090cc9052e67e814a8587419c8348b5a83970eac1e5906916c9052e5a28b4b0872242a096c29704360aa2004cee30f7e377435480088257089c15440099bba04ac22d812d0c323b8c3df86bb0f9a16bc004831d029611d43d285131b2a072c81a849483971aec3af87d9034708a4795414b9bba04ac22d812d0cce3b8c3df86bb0f9a16bc0048711063a0c6c25483c907363d84025874a825b0c746ee86bb1dc61efc3e68d7f0a6a157c6c1812d095a033c7d58009092a3652095c12b0f2100660a584c900323a32096c12b0d761f3416a8ee30f7e16bc00487111bba1bd422d870108ea04b40d186730c46072c385822906060b1c37641cb9bba41f41f0412d8012377409586f508b61aec77187bf0f9a35fc6c187110df90496092859282573b8c3df86bb0f9a16bc69240f184423f32009c2eb058500260968ee30f7e3774009800906ca03c43c2812b039503c60968ddd1dc61efc190831d01e233543da87b881e3377477187bf00260c8431386bb01e21f443f5875108ea0b54163871f0ce60a5c7a140f19bba3b8c3df8013064204b431386bb01e21f7c3a682d5058e0a5c18086191afe3a2c392840f054632f2078cddd00260c8431386bb08ea10d425386671afe1f347298e8b0eb6105c0788c62825b3b8c3df801300123c240968de30f0904b66ee812d1a4a1d2472886ba8f6b10d43da4f0988b6377269dc6490c7d072e6ee8d3b0f7e115c0e54d3b8012004c69d87849dc73e746ee4e6d87ba08b48124ddf87ba12aa67dc2c719f51afe6c18d7f095a1afc7454cfb85320c0264fcedf1bea076c73947ad89223c4a3b8c48b0b411bf618e8e8b0abe10b406784ad0df91c7e253843303451aee00487708d6b08ec736442980ee327a004c00900de10a435d44c18b56415225ec2e11e5210f477144299e1233ec3df8f630852130425e86b50f5a377c1fa871f18713d8e28580089e13145c00447ad801208bc3d64d4d8b56353238fc71f0df93b0e23f8e809a9b0b7c82a4d2d989e407c6a04c9f993e3e92694c3eb1ec51eb60048e490f5a12f41728f648ef311fc3bc4d21847e2672004c4c1085214641e280089a330b847944bfd97d206040cd8d288cc319845fe8191032a05f46904bfd9a3205fc7dd47c789f6164a392c7df0fa2394c3af45bf8b7e0c42313c47f08fa1faa007c2e90b45002618e831b17fa0024007804b08b60e6a007c00f001207b673482a51d85002639281ed00122ff20f6c1ed0f8e34b45fe41ed9a9a14fc67d87bf03da01c43a541ed97fa07b4004c31d00120c6c026839b0b160e720f6cd4d17fa0d3c1d587ad063a0c6c6648cd319c63c2419686271bb207b461c80af043e32aa5fec791001e12f45fe4d4d898210a428c4d2d847e13ec3d6855a9a070d6c1ba8c0a99f7072c2c781cb097a0024188830d05ca0b8c0bd81cf08b2115483b858b03152ff627e8d4c97df321c5f78bfc97e7064c0be819517e52f8e67d8d03030e2f8a68ccd19030634b27cec45903952fae2d78bea98573d5c7384c1d85b636ea60acc15185630725e4c07717913c4e04690788f5b378c3d64f0d85a64112615c35518553bf616883028f5b3ed43d690730f7d1eb60098fb48e2311fc24087108d9b174c09e4685845e1a1235ac6b50d9a0f4c3d646b587a21ad2772c0d91f9639c271ace711b0a3be26a6d075063a0c6c6648cd306aa33823a5c7c707ba1aea009c013019a1aa66f187c71c5e1d2c6f187710b621aa23d0c2c708ee08a4829474b8e96116c7178de3092e1e841f78ce70ee216c43e34d2586363494668474b80e21d2a43bd04d07a221da3a5c74b1c6a0bd4249845b1bc6125c1fb831d0636051409387c70d761e441ee8d4d1aba0d5471cc363181938d62c28f1a8e971d2c3b88e2f85d239a23a5c6fd1bc610cc3e386bb0f6a16c411684751bea0b1c3a54de39bc634ea6a6c31d0636354c7d48d6e9a77145469d43e1863a0c6c22d84fb07320f846a64de39bba) (ReplayFast.packedGroup 6 0x152013c01f19420594647817d1966008c5ed8025025200f400b8ccf0712336c013862d0c520cb41d580b70d2900960b28025191d00f60118bdb002e333c1a7803d19da0d4c1a48cda807b007c6508591198600f46478185039e32ca01ec591004b330c00f817f1941007e26f8153003e10340118bdb072e00b47cc864d19da36ac1758c61018209dc00a81b50589008e2e181970b1a330a00fc58d003e2f6c66181970b85007e0a9802d1b56075400f8e07018238ac1a78389002a027c0438cdb00ae30fc01184d5066d007e0168dab03aa137c7cc82eb02ca323c1cb8ced1986054c6338281022e094400a8057003e0d3c1ca838919ca336c012803d187e07c40c88cb2807b005c66783370c5a18bc31886290b92196c196808307a6112200fc153005a137c7cc8165191e0e5c6768017199e19e439f8045066a0d4c2168ab702b2282200bc01717b6007c67883930d19007e00b8bdb0d1a0e34672801f19b60594647803d0c6619f40ca8cb3098e0d3c26880a3194207cc2798cf4814705946cc403d82ca323c00b8bdb0d1a0e34672839119da0d3c00f8cdb09a20cec19c8c67187e38ac05981951965007e00b8bdb07021a3200bc5c30c5633c400b8cdb06fe1d5a00bc0170c5633c41988ced007a0d840c98181032e32cc6508cc303e2137c6d78c3f1c62319c05181150b8a007a315c19b0b87059464740459b4a336a00fc01f008a170c6ec80270c5632846ff8cf48eaf060465045c5987e007c01e84df007638c466d8c6101460d842e244ef89de1d5c1cc80bd0f0e32843ca8cc303321db23cac1291c4d1e1e0c1876d839e323a3abc02f1b6a04a466181650332323a3a4c3e3096d07e611882eb1dea07e239fc25100cd07e617581b103f205ac72380668df3082437c46b1840a1ac2190c2c706410b0e0e582c28e7b0d843f1473786ce3ea2395c28f1fe91c862408dce8e3316ac761471585463d82386c4911b291c2e6ce87b8872f0e5c0f5433986b60ce2160c2c10e150efe1df8748855700c47b8425d855609720abc1571fad1be61688f8a83cb0b5c0f246f185463fda2d2c2e90b4a370a078c2d301e11ba617482008d8b36c414146a78eae129a0ebc205189231640eb8d2a82ab055428a84c283f70bcc162415582a60814008871b209a08a410786a70e561c4c7ca84bf0dd21cbc38a815503f60bac148871883f73ff477c415582a605540fd81f90a362f2235bcf0b03b63ae2214c24b146507662148fa5187a076461a46b182a605445f1817d03262fb2357c2d3201a3cea261c00d09861aba184c3cd1a69003635b800d013e1ab41848d9d0df2352435882f50f0d1ac604f86f90d5a00346a486c51b3a0c2438682f30d6201cc81786f08d63027c1848d9d0e1a0bcc0068d492032401c35686c500ea1ac47a68c3707ba3d12386c6f906121ab404f800d1a921e1a37cc6f90e191c1e145824b20391be635687bb1b3a0b340a986f9040a085411687211eca1cf403982f305e240bc3d587ef0e0e11dc8148fd11b751c86184851520991be604f800d0f2a144c6ce86ad0df20b2468387208df30b3418187370f861be41ee905308ea1ec239bc6191afe0bc417a87370f911c36184876c8a6f01f462044bf82a605547df4309813e00346a48d9d05ca0c2439e822b0d5a367483382e506121cf41ee82e90e7e16ac2618d071ea61462184c6ad1eee3674833809f05ca401c26184bf05d214dc0a9870d00fa30d461e81d91f4a0c24834c1d10b7d1c3626184bf05ca0ba429b870d0e0e14842d58cf6a0cf027c362478188ee1cce163831c8de31bc42d887070e7a08542e946f18e661bc43c082190ba51e1e3c381e8a0b311d42544d878902361a82ac77308821d927dac2c908ea3fea3c3c7871f6a1e023c3c5b10b561e1a7a2cf450e0d3fee16a8ffa8eab19a479a47438eaa1d1414887429ff716bc7fd504d844e087438d4e4b87fe392a825c54f0aae07f2260c3dd098140d61638e8aa05f0f4c1ee87aa8ba734b403e85d29fdb0a8c7f65025886a071239bc7370f863b0c3dd4fbf85e63efa80fc3ed1c19400e2458ece9ffb18646c18d7f1f893f662408dcc9f97082417e4fc59e163f4475c4fbf8a5e07ea7cac15302aa0bc47ca4715858e0b2438a4fbb88fe167a7dac5af0fdd3eb6221875a8d930b446e446b18d623d9435382230d911ac63588781044a1c6a008c0111cc20332684c159040e3422696c48117ed312628d8d2d03b607646244f9d83122f9a7cac08d03f13dde1738d9c9bcb16b46f248d7a0b2235c64e818119153d96110822d0e553d16364807d0e793cae2b48f448d9f15a479546ad8d5a004422c80cc8d5b3ddc8358e7b096612dc23d83c9078a1ab4261806f1d961462356c153000e00347b2809500ea3ff40e881fd1cc21db47ca86c90d9e1a1c3564f9582a63ff40fe8737042a3e927bbc01101993dce0208f949ecb00346a44f6398c23354676841718c51d5614682970ea93d8607c8e08994b11543714c93992632927a1c481090e2e5279cc5b11e1932960a98151192b321464a817d1949324e0a98151205e324a795c24b200515de2bb8dac9e2b0bac0d882c504a201ac00a4f0990f20f5e1ec83d7111d3c1e1ee8a209e0324a41e8891883ff07fc37e81f89dff0f744d94c0b8fc6302a26cc4c50ebe13641cc4ef19e0e)))) (q (q (ReplayFast.packedGroup 6 0x39642dc8313080e191432883db0f4e1bdc2e283ba87b701c428986b907b61f12237c3c91c1a1f2c1e4846f016910fe01287b306260c6418a829f087d11be25a848d08f612dc21980250f660c4c18c83151c8a10fe20186450ca20dec20c81330ad21bba1ddce950db10dee18c83170b2a120c2db42ab86320c5431b40b59cb21eda056c3b11a76100a012c0250edd02ae1e28e0c804b00940568459015612da056c0250db616e405680ab1d261e3c21f87b6815b02ac74980ad016a01c43d385390ded02d60f880ab815a0f943cf4025815a1e7c0558025016a112c05a84590f6e10cc37d85390db502d6055874901690326209859c816b02b43cf40ab8d7216e43e283db045a138405a85990b5a1e3c36d804101920aac3ac82931afa02ac30c80771afe198c729873901361edc2908bd91d26419465842ab891a16e418a8eed05da00c41a38cdc819316e43c78041015a1e7c2d683db0df6032478680730e45032618983150c3e18e4278837a816b16e427080b50f96122c73d8ea908961d6408484330f1e032436d85390f6d0326369870300820a4c06e8bbd08de317a05ac7c509c21f2c1168791091a16e4189831505ea1a2c2178dd11e3600c471d80c9096a12cc21282ab1eaa0eec05a8d30819316e406444e189c21f121edc3db0f1d138622c80ad1cf61f2c2d6879f062612dc1e08cd086f318e41bc40ad89c202b473d44e189c2123405684b289c31f2c27087b30b2a0c5c18c862b026611e424385b70c7602b418984b707920eba315c5b90de610dc72c870289c31ecc37d84790f9616541898319062e04cc2438632815b10cc056844b0c561fa40f9870f0a72138231bc5450ca518ae315812f0b0214ac3b8462b8916112c219862b07561f9475484590dca14e43848dd10c5f0bd421782ab1eaa36f21bcc313062a01041bc462d8a5604ba0f9c48d08b203341df84d8815b02b41d585b906260cbc66840ad8c5a02b431f81bb08b218ac1d581f30d961c24260848d019a0e4c26c41f388b2007c22c85b9062607cc36986eb05321a3431b40ad8c5a112c22c84330c5e02b431fc62b075616e4189863f0e5a0744346858f1a6518fe22c83130a2a1b5438b8299066618de2c78cb68c5f16e41e483cf03e21bca056c2210b2a0eac2dc831306320c5c31b80ad0f2618bc3cb40ad808202b231bc59507560c4c18c83170dba1b84317c47909060ccc2e7cba11c6502b61898315015a0de431b85ce8c5b1654243863f086618b4317463f826610cc1898319062e11e4319c5b70c631914200462f88b21b72316c53908961f3a315c62b06260c6418b87b308f20ebc31f8649081114e624285c51b7e39c2270c4590dcd03267068dd11e3613841f985391ba2142417a842f1e36123473d8ef7019210941ff462b8b720f343c7462985e60ce22dcc5b908aa41aa2e4c4551cf516e637d85b908aa39ec3e545b98b7217246f845b988aa12dc2dc83e90d7116e622a833b013e0eac31484870b2a04cc1898319062e1ecc23c85b88c531e7c3e283d50d7117261ef879e8b8b0c6418a80d90835170e1e484b68b5300fc14d811c880f101c230840a8b4f2a0c03e89b28b4b16946b583571ae516961b783631ab115de6c18d7f0d6d151618b831909ad14c64ea85af1391141606581a089e70b2482144ef88fe12044de44d9818a11ca26ac2151b95134623b8778898f110c66f44c585923fea261c2290b5a34ba1cbcdad072d0afe15f8d9e881f33642078cea898301bc038906c897f02340fe444988b241aa1f3c15919190e5e2d48cbd02110e4e2828014800f001c2d24009800e00221c8c0070aed0e3600387cc8713001c3af4381800e13621bfc0070f490d3e00387b48693001c6004339800e169a19bc0071e290c6e0038d8e8343001c18d4069800e01a20cec0070a8906260038724830f001c38f4185800e1c420aac0070a61023e003808e82a7001c3804151800e1bb2080c007020104be00386ba80cf001c0334127800e1bd200ac007098900460038014801b23c445a82091191001e2618185001a00440a9800702a2061c0298155025e049c330858505061d0c64a4155830e003428a801102aa1ab43be90550d1a1dcc38d874502b21d940a88d110646144c3b44155831214543568155067106260c28129031206120aac21b02a906260038053030f13ec19b418582a2054c006818517c2163464941858a2a1ab40aa821b001a00440a981510efa1d140ac819d030a061c0c486b106922f9a0cec15302a22f7c0ce81a10d6233fc1a4c59109f641544224155801a004438d81550e52083c2d78713097e1cba19dc3e7096d0ce60068c92866f00340a981511bad0cc623b832d858e3fea13bc2df1b1507ce24683ed096907c624684b4801b130c2aa800d02a6054405b88d682fb37346c28d7c822f05a463740b3858e1aba051cbfd17d234040c78d16810f0b7c260404589023a32011cd7f1b06121c011813a807b360c696402787be37c2012c48d07c612d2011ce7d0b39007e7f180cc802f009c5ed80231942009400f8cf1002e00b40b28c8f032a06646598cc309de04bc6da4025803e33c4012862b17b5009e00f862b19e100960118ca1003e33c40b28c8f032a40ec65940238b86007c0c18cf0803f007c650802317b60594647817d196600940948027016e) (q (ReplayFast.packedGroup 6 0x121c2ca82d302660b1c1258f851df23bc428e861901c6360c3088f0b00b2020c2e581ae847b08f472443138792129215dc62d1bf10abe2b88014829339fc3834089892204040a44025804a1ef404482af01120f1c044834b05760df424d831706260c540658401067e331c1e18cd2862f0c4c18a868d198e032c18b8400857702242dc847f05761a341898ba109390c5e04f802506260d0c097837b07ee332215dc5b906960edc236833d025e0dec23f859506320c5c19e812f0f8a16ac25482bb0ccd0ede77380cb00b6004419f846c869702241a582af855e1b6a1a5c08908660d2c27083bb076e141415280471d0611b2270c34b09c21acc73085e70a8b0a9483444e1811210cc189831500de14146e2804701ee04c415281630eea1d1c38e844102b21d9c19f8d0e869716e404485af08da0f1c23f85950d7201c4270831300e214146e2833f06862e84097854505860d2a2dcc7cb011211b41e385398d52138c2dc449d9b8a0c4c18c83171746334424e84a10b6e38cc6648645078a14e43d145b98d52061c0978503069114e6189831908ea1022236c313062a3714663441981ee10060368010878f1edc21a87b287771b0421a86bc876f1ddc21a8774857716dc09986fa856f3b9c0658084855f110c3d9419d8922021429c8142811302243db83c7033a0eec15b8009076e1b4c37f847f0b2a0c4c18c84750dd61004236864f055e0aec302829b04b10ede1db8513026611fc2ca84190b5618aa20cc595083211d43d943b7876e04cc23f859508da1e8a1dbc13308fe16541898319062e11dc2db863b076d0ade0ce83bb08fe1dbc2d782b6878f02242e285b9033a0eec2d585cf08fe165418983c70eea1e0c23684530a260ccc5d843c7811217142dc819d077616ac2e7819d0b2a0eec23f84530b560c4c1e383330bce2ec4315c46d0fad179e152854c8b9f1ddc3f28e61053e14543a782050ec23aac39345b9833a16e41dd45c5833a0eec2d785b988fe0ade3d9831306320ada2a6c12f08a615c47d74009892232e41738009028914e6032810089ef0ba41ed419d8112067220cc319062e04cc2408e1e875f08f44ce419d875e0094189831908321fb43d787e90fba11d428984010fe2191c33485390f1201c436883dd033a13dc387419d80da067229cc0250fda02d403886d088330ebc0128313063209d429c84190fc21f3c3d3870308ea100428b85130c9e1c9c3f286231e7114e61d780250b8a173c29c84750fc21ba43bf45398a9a0c6418985c50802191c3348275004a1f842dc85388b9f0ebc20c87e50a261e9a20ccdc5083117163e786e90ee916e61ee854d0f4e01c4360454d8dd21dba29cc70309ef120425243af804a0c4c18c831707560ebc6e2837d0a7210643f087cf09ee1f9229cc3ab06fa00941898319062e1fb43ee87f109ef10041e886df0c951066189831504021aa417983890dfa15346aa8d231aae163c0c68d44875f0eac012831306320c5c0978dc506fa13dc200864b0c7a0ebc20c87e104e61fb227bc7cf04e61f7220cc3c907961edc139879b089e13da139c52b0d5102d62d88dde81130eec044879f016a1ae423e8313062e0f4c23b8272856b116c3e342ab81d603d40d040b5856a022405a806501960df420c85390dfe09d4042846f03121f7433d875d0b2a1dd42b485af055514e61898319062a100c32286511ebe1bec065827508de1f2c2b487588833032c012831306320c543e98705080609d423786450fda1d8c32884830ad210621bec02509c21f4c23c87a8816b022405a837d09c311d423b87a286fb02241be863b0c8a0c4c18c831708060edc3d1437d890a04cc18c83170b6e0c4c18a8ba3174e2eac1be832e816b1214099802506260c6418b87d30f52371423c84030c8a2e8c2db408980e202d2042c089010911be77480ff010b0214008443785e2023c0a04267844202ca05ac2b5004a10dc28980b50a260c4c18c847d078e099c23a84010c8e19a423786b30f060f74252446f878e144c1338319062611d420086470cd216c4365837b0949099e1338774878f144c18983c717422e8c23687d70b5638bc3ee446d86260c6418b84750c6510de289843708fa0c4c18c82b70a261af43eb843f87ba3d4a21bc02501690ec61518012856f11d470a875a856b0adc36d40ff811203fa155c47d06320c547af82ab0b760ad476642b7856e1eca133c5b10a261f5a0e4c99d05ce142c6a481c904860b14061808e84bb0974133437b87ba1f1215bc3bb056e0dec206802506260c545d48ba5086e2e821bdc47506260c641bd863084e70ec4309827286f316bc18042b7856e0de221bc37d08b90f6e11f830e877700943de43798f9609d437d42b7804a0c6418b8133090a03642e286590b76179c09d82b708da11d423c87a90a2601c405ac1e90d8d009605a87cb1cd6009205ac46f07b602d424183bb004a1ecc2dc831306320c6c03884e10de61a9421b843f08061b4c1bc864a89c30f6c05a87b30b720c4c18c813306f6191420184370f1d11be1ed80b5090616541dd87b30b720c4c18c8317065e11bc21b85cf0f1911be01284830f660c4c18c8315062e1004322864b0ca20dec31e841b02660ebc06790510ded0f6e3d98479077616e4189879f078a1a3466443bb879211bc25a848d096e10cc3d9847908be) (ReplayFast.packedGroup 6 0x23a36dc47f09a2129c59784431205161e1e98b2c80b71b6c02d8587132a1b861168d068b0f01cc02d86df07ba14fc23f858705aa0c7416389688dbf11d423b89a48b0f114c0398587131911462288f808dbb11dc5bf46db80e6016c36d86dd0dbe0f4c23b86e105aa11fc16382271b951b8628a89708dbf14544e346dd8a2a26a236dc5151325016e34a805a8db305a413246bb9f021ae62b8834e8b0f3714065806b00221ae47c086bb071a0cfc2c346b99312125c4c383f90d7109a629782688dab03b400846d3879221dc228838d067e0e6a35dc45100220e3476846b98882356a2c3c587073d1ab6065806b002203dc29cc56d0a723eaa33ec7191251016e2298ee70cfa22ac065805a8d4b114c77380f31f561c3401a805b80b6004233ecee71dda3aec07984910a2a374c1a780cb00d6160c2c684ed006a00422e0c4810b8234b2123c09918710136022804d0196091c7308e2f07fe19f46a4855700be3a54808467d809a01142a2c5451cc1013602685cb8a260f0e28a801e809b011444580cd0d32371433e8fe3078a01342df858f0b1a12dc1d181e90786338466485cb19be0dac489467d808a39140b28699111639940e883110b1a0134356817317c119d6296855a8c670efc80845e782a614ac00745d9945e16ac51845c5973216ac5cd44c59266110c5cd449b9262110c5cc43c387ba0f645b641b98016030c0dc4317951e16ac54843158bb216a2123c0451e320114123806d03930724156c0cd018219ea123c01f0a16011209bc4f9062d0116123851316760114123888b044e371409784f503e614544458137055a116425b8df3021a155c1a38caf1952329c1aa8b60855b24943198a1d15960a64799825d9d22186a09bce130c5204da123cb8f167601141238629111608b45c885ad1a0e3d1a123c88b008a07cc1568099167608b4123825d0b5a2e4212ec22d1c2604de492862b055a122c3c8825d026e0b1c17e86190c36360c2fe85e70e0e25fa09bc25d148225b409b8a9e84bb0a4c14c8a9e848f091c62741e785e21c2a09bc2d101ae097409b85e31b06157c2fc861903ce1682022cb8d008a144c18a43318a5e143433e431586620114445850d167616bc24d83c3062a2e421e1c5c50a2a0f0c156862b135e120436642fb88ee110419184a505f60eca24dc27517210cc6198851300890cc659d86750936222c35c85c5044e13141984675808a14544458675025e12ec2968b910cfb054c82046758b8a0f0c32ccce70aae32d231cc4431b910cc6509833113c5126e28a8045808a2e32130c2c705aa0c0c30c8d7f0b3a360c7ef861b0bfa0982140c2eb0546316c1404045808a126c299c6a5169a16ac5a7449b971e222c022863916760f7433a849b0cb214cc23a8b868cb328c45cd82c90cb114ce2628ffb058e278a24dc88b09360114299863916760f7433a867d17220d044a28fb5136d19f6445863907ba19d41fa8249195509861658d7f1d72134c6c1856304be098406f866384aa194e0ad815d000118e6299849b11161a5428b8639169a19f435d46398a66145c022849b1676222c11686950c7211dc56082c70ca518e644586950c6640c418e82c715950a061408251002118c62b180df000114ce022888b0a66091433186308a672e3c022888b00e618e2022c88b1bf6222c59d80450b6214cc368c6bd0da114ce13a89c10cc6174c54740458a660114368c2f30d8e41b40aa81b70d9737e471f46c79c6a061a022c88b0a662cec13a8045143a0ab44d782c91b0d011651789c1151e0b2402245338a661af671a834e8a6709d44458517055a02647c4449b971a222c6fd892511161af459d85330d4a19d45c38475093514ce35e801f111619d41e281871bf632ac2b5853304891af6445867d0d791b062d88b8e8d7b1af40f4888a8d7b222c6fd851703a23eda35dc9c1170240d456d449b893619cc3118f1c8d7311dc5b946b7807e0a6c08d46b38b5a0b1c7e383068d63094406646af88fe0c1a352c5b10b5e2e7a33cc4e90af919d633c867487870f0c35246ad842208ac54746a5939e08544fe4695819610dc03581888cfb089c59d4679844208945a6467593fa08b451746638cc6297c1168a8e8cc7085410c8b4c8cb71164259465988ea414a329c9af1d162dca25cc2a51bc1000600084b88c7f0a946db463b890226ba156c2ad135d18e61fa8ded01360f84671463784ba04dc2af85e31b061dc42fc861903cf146c0f3425d85a60a4c06b81370bc617846c185f90c16186412e463385aa0b4c4e143c785a60f1a2e4c5c907e518c604d83e11961009617c8f488033009400c44b9804a12e2316c0250ce9000601280008b6700942d9462b85a60b444ac45e7855a29fc58382dd1e7d12c61ef845509610ab603e8a7e83cf0ab40f3410b84421312018c2f5092600c42178ecf02163d622e7c03f0456300a2e5c03f17a517161e98b728b7308dc4ce44e18a3630720e3cf6b038e4014129449d888612aa24dc4a908fe2e42236c2931eb50f1e167897e878708847dc43bb81ae1d321dbc07d05ba00fc1088e4086fb199c268437b8ad61dc21a5ce610aae3a520f9c1f320d50c1e16a8217060e3a021a0c0cb086e01b40c44319842e0b446e5431786820e7a18ac1531e2d06be04c8c4081c70b842ca81331b0635fc130861080b3))) (q (q (ReplayFast.packedGroup 6 0x25543c9876f0e6a15e445489b312f6085c6be86210c8612744d647959206373457347938af22cb43b7878f120a11dc25486671b062ba46e6898a8f1f12044c5478d88ee11d448d47898412230a3c3c2cb1d391e0e1648f908f03083c78e477f85a208247e6477d9252353449547798386195e32b84a48eef2cfc6a68b408eeb23d414588e48ee70b246ed476f833a099602c801e83bb0774132419d89220efc26c819c8edb0b2c0e14769966a16ac59b4767911e210429088908ecb27e4105822514c50eee2908b3e83eb08b40fa822113a509c622183ba82f336c40bc827108591c7e23b871e8ebb0cf427c875c8ec7148463945d78bae109c323866b1d1e12923b0cd6d07fa21044488d4d111d1d7e40e880d1a9a207a3aec57109d91d6e44d83d1110d1a16342833782d60cda2bdc16d0af5117e22f847708ea3c8436f83b712351d1e64c8fe9197515ee2bd82828df70f4c55e45b58336321a215c9b500fa2a121ccce2d0df50a061998398831b32fc140818d1d8d0a06645817f1939031e2218b6880b3371435c834f0a2201642278015067a0a042c9405980b2074406383f98b1e0c42063c05903a2392473086b90a2e14541fc81b105ca07fc162874704a616d4063842a87f3015443b849707f236840b28bee8eaf00fc3ab475991a201f445445dd89021774696475797c22fcc7ce8bde8e9f234c22088cc8e932c2c6e689ba855f0abc2c94093812603323a3d00105891d166e68a4c8e870f741e98a788e7f1bc427d87028e73110c18a84a480b3145402c473584e604ba399c4470e99091e16982468e5f110c25282550e4b18143394247842a1c9202cc059048e1cb643687278b62223a123c51700b2091c37a849707ea1c9c394cb3f0b562d02393c73b1dae1c6a123c0590b5e16c45cb80590b62125c1fa86f50e763b5c2d382468e4b3d5c6964723892e3d3a38fc3d11a991c765a3844312191c6e04c86ad18711c5e5758ae706462b9238ac3dd167d1ab6356898a8e2721741e5885e8e230b5416789848e1f0b541688a848e170b3c58646af971629f43578b888e13085477e47058e762b4237fc47f11211ab603e8a5a87af0f5c1ee8b64824b114c0928faa8a130f4c2e044c79336110c452448f912a224c6a6884286c70d8c24783551a4d123e66b836f17a10d8e6638ccd06c62f3a218c8ad088626ea1fec88f07a222020fdc2c7063102960d881fa80b302943568058814b0ff40528059091e15b42bc84c718d2005c2158431089e3694651826310c10ff602c87050d3215e408241e183c2326a0e6c481204d029637f86a500b215b437f8fab07fa00d401785091b4a125c3848073014a1b540e68c990e6a2f4a384c07307e1142622980590ada3e0428483fd88a615b4247842b07fa050a37fc6ff00b2123c2b68deb098e10aa382c73b00b11bfe227849700e61b541f88ce68d4b03dc284c0ed0285018e28480630751167e24089a280b70f741e98b3480b3016c448851500b601cc23f88810e0a016c03986ff0a2a1c2c35286b905aa11fc0dd86671afe167c38481d500b11c2e02d80730e161bfa352c6b90d4a1c2e28a847f11021c2c31086430e0b3cd44474281873e38a4216405980b203e4035828080b31c1440b885310c20a2c02c47059616207438288568e170b544298d8910051c26447852110811c1616387008e071efc6d287148e030b54333867304be188c1bc46ff80b621b237ec44311111bee199839e8def0b546c446f587ba0f4c5bb46f39aba1cdc71c8d528ddf155c1fc46ed87b20f4c5ae401589f20052375c44708862daa373c29305322a92370c3dd172d16962d28c148dbb14845bb46d587b20f4c5ab44d5858e1352313c2c70c4d1b4e07b86d486fb0f74562414380d60042061c47716f1016e02d814306fa2d04169848100e6145406680c30dc21b9c7d686dd0da51b9e16984810cce19cc6c186231a5a373467d8aa50dd62912370c92111de1e0449b46d39f5a12a41e98b7e86fb0df40a1805b0a2a120403980cd01861b4c23a847716fa246c1168d8102fa29d43758afa8da70334061851500e60b8424086d30dc21b9c33386731b06188c7c98d89153628fc375c2eb1ba91b9e2688fad16e11b866c08e8d0db70b1c56746d391ca1ccc49444c787fa03321bec14300b601cc7d886db0cce360c78580770a2a125c34c837d089e382c1fc81d101490df624b83f50b0e2ce426389048613110c59c414380e6125c22981430612074428a8dc5019601ac008837d0da60fe466f8cab045a2e742208b6e8d770f4c5bc4309828601cc24b8b37169214546e28b55019601ac1be8b2b07f20c221bec01108a61aea0a1c45300b601cc0a181d10a2a3714065806b00221b4c1be847508ee1b845be437d8902125c25490290cce01dc35f802f07ea02920a1c05b00e63ec40e885151b8a032c035814300221b4c07b82e1090212a46dd86670a36360c6bf8f0b0b3a01dc2af8fab007607f452d4143890236045fb8b351b060df2047c3d31231016e02d808f136a050c373822d07ba016c047847f00e61b7c7fd84a9058e19cc31182a9053a2282373c05b011e14544d9414380b6023c4c54101888633ba04bc4431715023e248808f00d604040a18699012d1b9614c84430d4d051e28a8b3e81fb0c8c590408f89220bc40a3814501fa) (ReplayFast.packedGroup 6 0x72c25286671b061d2417384910202051467184250b36005a3a4c9290396125c1f7847f0b3237147228ce319921d2419190628dbb3e4c5854399873210b2005c00b04c9108e1e583d310f103066d284231c11002e03f83db047e0b8c1738311019a0e042c78583001600140608da1013a10b46d381d88a6f0f2c1e988288703113c1c041f785be16540fb40a7814e14dc53946c588ea2dc229bc5370dba0164053807f0d8a268a3cdc44316e114de36e80a7026a026429b88808f2708ec72446dd8dba029c3a2807e8dbb029c53980a70f261b742cc8f8c8f33058c6eb479380fe029c11f8d210f03392448c89a316e22be42218475208d1d163748b788d8b12447e0906113391a4e23f89b48b6b1d1446844c78aea0a84362869283c322bc22389a083af30ec0f08cea82030fbc66f40a780fe04043c085b50866075c1e980a7047e39246d08515025e058c27a8dd683af040403f85b50e9e11dc0eb80a70b82002426384471151075e23b876f020201fc2da86eb0e9e0b7c6dd851b08661e0411f8e490a2a339c32c8da10e96075a2dac07f0f0204042da83cb07a61e4c43c45b580fe1e04080879300b2058c09784f5092e01541f88c250b6a35ea3cbc951113e38644ab4793847e0fe4677474f8e9e111c2218a6a8dd71bac48b8441125d031e24b8935088e031a3c0c1010396040424b83ef19cd1df649b84431739040603f877d07a6113c3c0838110060404444478187a23c040808b888efb01fc2278265070201bc836869902c6339c7228c9102f641c43cc477792ae3e4c527438187d608fc694833307011dbe374807e8ecb0f441e988068e23111c5ac45878b0e21b2215c42b11211bb63768d7483933c640e4437985aa0de2387c5b11cd90c1e2d683068d7711f435d46f58eca07d604f81f482f305e46d043d787ae3c221fec6f507f91b4619886d08bcf12ec2f346db886a377220cc0ed08310d2616d83488d9f0b4c38846bf80b2013235dc4751a490e0628183808d5f0b4c778461588fe1afa24cc43d20910d2606e86ce864f04bc1a4431f890a371a13bc07704ed080616882d505a6257a06ac2d105a6257203fc20100fe035418f8499094216bc48c8b790e7615e44d18af9209e2af218fc31f040301fc10080d5079624441938499094216bc5b3873b0af22664579904f15690c9e06a807f07960804534891108ee2d7c221876f1332120419384a6840308043b780d500fe185424c84a10b5e16c448c86af16f11856100831f8ede0354539891913460b442408b71157a110c23a831e840301fc1e8876f01aa113c1008499094216bc30a86af136a2e5c5688299209e2d6c58680cf0d260cf409746af8af21cd44d98b0b0526035c5ad46159e021cd44954201889e01fc1e8876f01aa0f2430a86bb040211dc4d986db15062e5c3878c9f08861aba35dc44f07920804780461588ee0f442bc86150e6a26cc5858b890886411a30ac7351e01148e2d7840b8d76224218fc299058e1a9a15ecb2d07962c820eec2dd02663e4c06b824b051e177c2f08f7f057a182c0ee40d5965a01fc1e580d507922c84227820189f604bc6e28ee082fb0f4459f40d580fe020659f83d1165901fe04080d50b6216bc03f876f02fa257c53d88db152e120423b8a8b08861294334866b0c26191c213812f1b8a13d45228e19053229c408e844f067a0c7a0bec08101aa16c403f876f0af208041668f2102fa255439a8a890886102a0bec73511b1035603f80810ede2964465894f090211dc06a8a650b560b845318a5d08861d3425280cf01ae19a452386130c8e04bc70c8a57089e0cf434940d58af2291c16c80d70e9a110c52e407f81021dbc03f85b10b5e03542ae817d0b5e025c2ae417d81aa26d429180c309021294339862305a21454568817d144515762d7892a8a4724dc5c2847709020b445ce8443094a19cc571862305320b1c10782fc82fb0a641638fca81ab03540be87350af20b44280840b08862e22280c47708ea2df2205c74d01ae2c2a0bec7351251035639a89b281a30a3c6c9407f965a02043be817d120a2d042d584770b2a0b742408133167e1dac5558b39025e145422184cd13f21d3425281a90596035406886670cd219cc30a8d830c8e093c785840b080a01fc00084690a461402192cbf1094905f63be89051f620b742bc83090e9a035c574408182fa02041928f2111a20b4c24084a90ce6188c67d8a3e893b08a478e432581021dbc4aa417d94b60206040847508ee2dc2040c081093a05f43b78325090212a4193c6730c461e02192c2d1136a11fc6a684a90ce6188c3bf8cfb1366145449d40819f6212743be83250ede05f476e84a90cce360c7ef80d105be36ec0e681df00fe02042bb81330a4a148c2ca86690eee191c2f78b391556110c28a89f9059640542038405037e157400c432582fa2d02000c327064a00023bec76f131512760be876f120a1e344548481095219cc311877f0efa145445e417d893a1e5c0be88cf0af2292c06b8f2110f505f639a817c83f70824507417d8f2e127424087930af207ec0be8b0116fa035c23a887a82fb120410b817d15f107ee48f891b08ea07ec47147978f2612742408477095219cc31182d30f2e33ec3338d831e5e15e454d47978f2612742408477095219cc311857911ea189c472449d8ede)) (q (ReplayFast.packedGroup 6 0x11dc0058693121e24dc1e88f35205219cc03b86231e1a23140fc81a311fd1a4e080821d0d2619cc31182e102ce01bc35888bd208a2412358c6730c460b84461879d1219059e10e810102ce1d9410e81670e451a4e24084771e0212a22d2c22105923a2a10ec26503ae0404495800b047208741e4812f0a5a13d42ad421d8016145417082390902040423b84a91b763c7c0e686670ce6146c2af80770c461994694859b025e371427a816f09d6087470785a512021e7445c445f903e16ac40e43ef87de280c2d88a3687df16bc2d58a00864b209c2d78834862720d42d5883284d33b5c00541018202099210ecd7f1b063f7c7e280cf1f0507861e988168203002c76b821d02ce11dc13481e1098e120418985af0b621df408084a4862711dc19241e184d208740b38477001608e4189812f0a5a13d4694855b07921a4c4c585af03c21292189c00b047211dc24083ef0b5e04bc29684f51a52156c375831287df1204005823908ee04bc29684f51a52156c81c831284d308740b386670ce6360c3118269098e0fbc16985af0b622b8c14c82c700de0bf410d8a3687df12046e683ef161616ac57843ef80160bac037906d07331ac40db42698cd217f410e8167001608e4134859b025e14b427a8d290ab60f241cc85af130a1c1c4b943998c8e184c4c68e19130d09a63338d83001612046e682690b5e166c58642698cce360c2408dcd001608e433486470b3604bc575852d088634a438b8406843b002c1f7821d1dae26d423f845e843b08741f782690ce6188c1cc457992e2411449d4399893a26ca134c21d07320fbc00586730c4609a43678cfb12d10e661f7800b0dd2166c2bc83988dd319cc311821d093a0874339862307de002c2bc859b138e1bdc4b8459b847204bc29684f502da07f4058c0b10ab5087610e83ef8b3612041f78fad1e6a2e221f7c3ef05a6166c339862319f601bc3ce849d13cd0fbe2cd848102ce0fbc03781670b3619a42f789f90dbb2cfc5558617843e07022cdc48102ce11dc00582390b360b4c097852d09ea156c1e484a92052199c33980771b06188c3328dcd19f605b454d459b84d208e42408477025e14b427a8d290ab640e41e49047094e199c3348d831afe184c323859b1f8a05b45758e1915c9166e5a48e191655131e26385af0b62271a263c9930b56265224fc5af0b622e5a192c49f07a216ac192449f88ee1c740be84a488bf3eb44d643ef9e6a2cfa1ccc69307033cd44d9421d82ce262a0fbc3b30c261d520ebce9f0015072e240842482cf395c005413b8cce360c6e68b0a81830f444d940a787a201fc2fa8e9a80ff11dc32186171d49002e03f86e9001502761e883d31091002e00580a700fe02744678a7b0b5611fc53c8a751e4228f422180c1107e0024097895309ea15c48278a4b0542164c2278a670e71030611f8d211c92254c8278a4a813b002c053807f013a030446d8a8b088600244af8a451c8a04ea060c5ab1505027603f800b0182236c522816700b2072c425809d13a9059e5458443047e3484724895f02772954240904e8183002c23f816703960304469812f09ea15c417d813b1199030609784f50ae2030409dc44f067a0e62060c07f0012002c0e5805908fe11dc24b874f094a199c3348d830c26191c3cb82e102763e4c06780c10eee386452440c182c604bc27a8dc50542392426386ef00aa03043798c87139a056451d41cb87a621020b3c07f014e002c1c0874f047e145409781f71db60c442b8858f002e166c675409d843a3bbc7be81c0801701fc37480a70016127c23a847700fe002406186df123616ac5be851503ae0b8c1ed845f1ad9002e03f86e9001602740b38921110e01fc2058b7f0886177400489aa82cf0274005807f02ce072c39080091369072e005809d1121059e02c8a22813b1dbc04e800b16f1027603f86e9013a002c03f8167039601bc0048e4512e626144a581e3841a3aaa0e5c009138d059e04e800b00fe040449582dd02ce025c3a6416781ae3914586410187a22e5a04ec07f047e18d403f8d21047e002c1c08515020202744a5410192560b7424086eb02ce035c080904f1575059e11f8e49161902764ce897302c6081c811400b814e16ac0058b77013a002c16f859500fe0fbc0b381cb0352002445389a512ce25e4221878683970164004893e82cf016416f847f091e06a40e581d7088604bc36e820b11d601f42ee85e30bf2078c13781670a361d7436a46dd90a2413c42f41cb8266200447988e3039623aa247c8bb13da28444ee84258886413a1f7ce4500fd027600580a708fe16ac03f809d123e2df42218e4516020fbc00489a887df413c562409d801601fc1c089190a2a08fc7248d2105be1654388809d079207de11f812f019a0c4427a8571000a163c6f5855b1b4e10b20ebc13314222bec55f8f93039707dc2ef409d813a26944bc8967127e05d61658145851e092c0d4846a813b1d3406b8af8801701fc004800b013a016403f80a705be11fc2d5859907fa051440388ad0e42230a0a2c2431c922c2c0a2875f13761ce44b8414584e2123c3908a2882030f2c399409d8202113c03f800b014e00242d589290b32026c2d584c11c8a05d434c8065013a075c250843108fe1b745c48d8308863c0a080c0a70b5601fc00580c708fe166424b809b07de) (ReplayFast.packedGroup 6 0x13dc1748e571d6a13047018d13001e0b141368e3e825b0b5c25f4117825a11dc0058117167611f421e84a70cd6109c037885b109a09ee06e8268822f3994096803700160bbc13d847700c210f423e84a70cce360c1748109107204044088e7501ba045a177c27b111504b601b86bd006e002c24e812d05de3e5c23b812d00de20ec080881285df0a2401b82ef08ee0c2c030829b101e040441b430b84760c2a24ec03708ee002c24e8b3b00de20ec0808f97102516ee4b181011471127624b8793047a0a841fa83fd1aa104b64458793167504ae373826505523fac11089f4806f00dc096800b05f2027c02283d302563c9a12bc29915a108c61008cfa825b095c01b800b025a08c413286e708ee2e4423e843d0e161a9a132c2c9058e27a2118c2310dce1272118c2cd059e40dc3678867036208c4132449d88ee127423e843d0d4e0b1c0378858893b01bc445412d801600dc12b849d08ee2e4423e843d094e199c3398d830c4639c42dd8859025a20d22ddc5bb0d0603ee72880fb01991a0e2dd894b12e60a6415482230b36271a2ddca850b530b443bf8cfb13d112765c8847708fa10f425386730c4601bc28a849d1135126e24d8b17208e27021e1cf35171d095e01b825709a204ae3398623053a04aa12bc03708ee002c12b83c3087a3cc433986230b5216ec28a849d10ad16ee79886730c460b543ce88228b5310f403785a90592277a2d4c47705aa11fc2c8c29d0d4d117616a8e730a361fac2af847f092e1a9c6e48289040a164c694845c87872b2c12bc47f05320b5423b82c70d4e110c21e8b86814f0b1c10d815904ad00de0538b41006e029c0058045087a21b4268866b084e16a455540a7806e029c1e144e187a611dc777873914550f0e005804d0786391423b847d087a129c3358427032a2c321e1c4770016013423e843d094e19a432383c2897f0a5436c43c3887a11dc44a83fb0809065606e811a814f00dc24b80a707a60f0c7a741198ad23a1a053c00b009a11dc23f843d094e199c6bf8e531c8a218201bc195006e2d04005806f1722395c21e8b9714462a1405382cb15a100de0ca8477001611fc01b8119097e0f4459d843d0946199c6bf85d6897f2c2c5a68e530ad2037434e85bb1b222d1a10fcfa70ccd046601b847f032a11dc005811901fe020459f8b3b087a128c3338d7f0e32296c3778e50823311dc08c859107a211fc23b898f1e6a3534333866914be17bc6d489fd043e07045574119932611b45a6403788fe065423b800b0e22391439983d11e6a3534333866b1afe109c01b843d1ca629347288eb1019e0a2408c403787a211dc6a68a7f046a39447588683006e12fc2708b068e67391423b8b0b05b61ccc5c7471188fe11dc0058e450e220f4479a8d4d0cce360c6bf874508da394c72b894c8e8b0f4423b8d4d08fe002c72b8a511b9a2562388c47716160b6c3888733887a15a45f2471188ee270424d90468ddb0bb4388814089cb06a410381be84cb02342728e50832b11dc005819503463bac132843d094e199c6bf86ed0e4737ac728471181fe1bbe07d81a08ddb10f40d184770dda2654823859b15e11bb60d1847708da394c2cd897484cb068c59d419588ee002c0ca8eeb04ca2cec21e84a70cce19a46bf864700de1bb476c8b488ddb11dc72986ed1db22baa376c2ed025e033425d81b88baf394c574426588ee099459d859188da262a223ced913190656005823f133a39240848c69047e01bc0b18c910622065411f806f1c92267422381150cfe2f7427d8f4b0f31065665a8cef0b220654679446d85c239e2132c99514ca04045a741d7847e39220d3c47d1721040616e8e788017040448c81010016099476b81a70b5e16c45c285151432030c5bf8ac70532075c3778b030e0e072c2fe89ab0c361eb4799888683af110c097852d0b3605b4443875d0dda2d742eb8f72834f002c08081d704ca3b5c3b48b370a2a16547d88b2f155227dc22182cb08da2b9c16d828f0396092c4c4846b05e2069c71f82c488db075c080826500163b5c3b485150b36007a132c46d04c91bbe16a82cf160518e6221870e88db002c76b81010dde002c037846d0f5a1c8c38e84c9135628645c280c316fe12041118638899311fc38e8abd05321b143cd86a688db0404377800b0f5a1c8c03782390e6604bc296871d0dd634a4236871108fe132423a86a688db1c8c4d58b03090211b2375c2990dd51cce2cd800a8e470b5416989aa89932bec26489a48e3b0b2416389dc8ddf075c0808b2c8dd70a4c54c41d78202246400481d6823700fc14a811a83af099408081d70e891ba60e58b0283af040400581d7046a1ba423f85ab13522b147248b7d084a2c02374c00b046a04043c046b1843e408a0dfc159037d05f61e8817d0b5e2e5a291c5230b0d1a4e34985b10b56243a349c9370b5e2432248c8c30b562312080c10104c909a61478118843b0b24163882282cf19b42e88eee820304042488f13001504060b381011151059e13481011256087402c81670202125c2d586930eca230c476816302b24082349c1670b5e04040eb8904843b040449581670202002c2d785ab043a395c486421d82ce16bc08089050016068e11c8e5482cf040423b821d02ce068c3b28481095219cc3118059100622f407889048347059c10e84810202))))) (q (q (q (ReplayFast.packedGroup 6 0x2c01b80a5022e04ec13a800b006e029408b813b0b6211dc5c7817501aa2c2c0608acf03962e2206ac47702ea37e40aa80d501821f645c44175863e12fa09dc5b10b5e0be42998b9d02fa126208bc0a508ee002c08b850d0a2a09d415d8331025e054c29584f50b42168c23d82cd02ea06e41e4855b040a06540df89df153604ec51f41bf85320b1c17e41958c32186c6c186471ce206520dcc43d08ee0c7c25286690c8e065676c89ac82eb0be40ca843302e906564d78b07209e2b2a08bc0370a2a045c05285af08ee002c5c8847d087a06e433484a508160654568808d0c9e2c343028706837311dc3238194822f00dc05285af0016145408b843d04ae3b944da41959db22e2a08bc04d14622b7408b82990b362a440abc20904ba04b209dc293025904e66c2812d85920b447e540a5806e002c09680a5027209d4299813b07a216ac294413b968e020424c4139814a04b4173899d1f66142c83085190282141c162826b1c7d02960968195014a11dc00581391326263c1e8847d087a1294334856f131904e60968195014a11dc005848102ae1464283850302720f4409d843d01b212943a686670cd20b3432886130b46157c20e8469076904ee6fc8aaf1686072c5764139969a020406c843d090211dc252874d0cce04ec16682dd1b0636b41628a63027209e46cd41578902065405284770016055c1e886bd19fa2cec25280d90cd21d3432382dd1db229720abc12d032a2cfc052c26d1cce007a003c26d009a10f4003847b094a199c6c1813900ee036428880a507860e442a88e48814b1a1405281570771068e7028df8832b04b401b800b03fe06540d181b916aa0f4429441b9801600dc0ca847703720f441e9875b138e395c54b82dd0fb22e720dcc00b006e065428c81b9206211dc25286670cd219b46c186470ba213dc23b8f2902720b3416e807709ca41bc11a8ed9037d068e0058037025a065423b85ab0346131c2bc8d18834700dc2d5800b032a06e48188477052a068c2ca81331a32177c323831707f60eb426b43178bc2182c56a83491c8a2c2a14ac5ab059e068e4b889bb1db219143038e450692068a0cac1b9206214cc02681951cae391418b8145022e0b7c06b8295121507fe096800b006e06e48188477093a07fc1e883d309c201bc3ad45798bbe2d1c2b7c6471db11386037845f05c21f6444941ff89c207fc294c499169107fe27084a50cce19a46c1864703fe13de76c89bc83ff3ca409c82cd05ba01dc272822f036207fa272ced9151513862d582cf097f12644dd449d80de0132167c0d905c21d3211ec56919f106e621e84430b89068e4c185ab130906564e085ab1385051658b85ab163104b60968275028904b60a283310016068c0968045087a11f423b8587094a199c6c1898b097e21b2096ce9f028a068c167800b009a10f423e8477093a08f40dc843d0cce19ac3038427032a2044407880d049604b224ec2cf0016013423b823d07860f4c42988611082092c79d8e7702590f0e21e847d094a1d3433382dd1b06127441c423d85d237e411e8e3d01990b3e005804d01b20374067897b0ade37e415085290d220a0a0dcc1e10949068e0a282bb09ee262c5558ae903962ce20bac2a70b25051628a801f09c214540d18381001604bc06684bb19fa37ac72881b9059a2aac5a0859508ee05d416782cb15d22ce40a28a5a859f0b3c34b83c282eb27f45768b4302ea297a270c5150346007c046c12f09760bb404683db83720332046c08d0dd90e0617383db003d06fe56b84e11129068e28a801f0a2a068c0058477167610f40df84e507022acc57881cb169113964ba898d12c603741348f9b1db10e0668c85e10c160e021e3c5690fbd06fe005851503462cec23b859b037e0f1c5a48a6505ba1f620dfc98d127a258c4a782cb1db206a432585f31a1606fa1e3c4771a32177c2f78647078e2aac1658ed909ca29721e3ced913f5068e722812f09ea007c0d1823f078d126e026823f1c9210960d1812f09ea0f1e34c81730f310f0e4f589fb0ad203742cb438195d20d2455542cf93d60d244ec4117a062270c5cd8b19084a2b7201bc00b006e045c37386ef059e09d41c042cf806e09d40058037022e1b9c377847707861b0c33386691b06191c738906d064e140c6fc83c7059e3b644be43c799f615e21e1c6ef08ee0f0c3338d830c5605546fc849b078e411438546ef84ea1bba385c9451e5e27c2377c4770dde18643108d830c861b0c4d78f2f05762c1a377c4770dde1b0c3338d831ce204bc15d856b0a56168c1668cfb12c21e0c49d46ef866218ae3158cfb13c61dfc52046e78a2a01bc24b86d987ea0ff467343818c3218846c18643078611f47388380878718ec1e146c388fa378a34ec2c90d070f4411190528bcf1bd436145bb92ba088c49c45b585a233ea08bc117013e007c24b811707a6145404f8f4e897f1ab409c44a7801601320cac19512f512767a085b485df037406c8810822f00dc13a8477006e045c177849d08fa10f425386690c8e12fc223c00b0a32140c6fc8109088e10f473c80d9059a31fc2c085a2897f127408b82ef006e11dc23e843d094e19ac21382bb06622ba413d85ba893b002c08b8b3b05df00dc005849705de222c21e830b07ea0ff428c8d770a061604007430b8bce04ba177c03704db) (q (ReplayFast.packedGroup 6 0x4bc0b8c15102e109de29d8ee908f609da129cb3d04a60054037831e86f70b54549431f972608a41bd85ad05aa0e047f2838909e60c7c17f43898c3617bc50f861715990e0606581a1008e0a8c62d858106ff0a8c155813086f716b41bf85ad06f503e607c838081e703cc1c0c45302610dfe54086f9128e279415b86b286f7121c54083070df20c7e16389e4862f148410b8d4084a7094c59e42c18176321a129c06f04a5019e0fc808b04ae019a14ac3890859094e5c98295002a094c51a82230a0a2b840b180471d562c6c15182ab02d6316c0c585850261094e17980cb029e130419382531c010a565ca8295143e2a0456682b996120a767698e970e0d0a5626081559c0637e20a7c1551bf105360a6814f0c2109e607388f484d734ec203425d8c8217d211ec48d085e0bd43c8873b20b9045e3c8811683cf079c74d41398c5204e20ffc1ff0f1224320ffc217041a22da0f3cf050ee504e673d906d0b02380c3b84015802a145409c41dd82f624aa0dcc8c90ad223520bdc8f50ad2249209cc139124e005400f853f047e0fe42314139802a145449380150272241445e817b0372086c0ee82d5038223920eec2d505920ae43fd41c183820a5c2f78d3683b3092c79541b9a00624aa0bdc23907da39bc097858b0ce904e649380150272234448281f3117a05ec40188a91da617b46c188eb125505ee097852b06f504e64938015012704bc6f98e6f02ca13d42c786991c1e37da029cd9704b50056493801500a60744188830f05c60c6c0378e650b1e024c34c84b302e61f440ec88d080a704e483681630d32391400f817b194a014c27e88d68273395c00f4015802a04e209dc209016504e6494890502721464281813b032b1dc42c08e7a827706e409d4139920a41b4160862903ce39640668deb0d3207bc6d182eb0afa005c09c85ad04d62314477893311fe088c059413998d2385c66e40159252246409c81dd027214440ca801508aa01bc6838e5919de33cc6f5804d0a8631a467b841306fe005a0cac25d032a07fc19181d1047909ae45185ad115d08f66e2806f1cbe162c11e425d83a201bc6e283f312220f3469c8d610646241c116880484af06c41758e46847b329c2a38ccc8277026c67b813b11a1087e6078d1b181507fe48385ad125d077648281b98b5a24aa0cac9010b5a245a0bac4e31b4a07f209dc521125504e6706806f0b91046e0b488b4822f374439d811a820300dc01e82bb04ea002c08c811701aa10f42cf8515066204ec0ba89671552277451e8101052604e20bac037023200f413a859f0576002c08b843d01aa04ec1988515051e05d44c48953127e04b47b6826882eb00dc08c803d04ea167c15d800b022e10f406a813b051e0cc428a8101091e072c6c18b2f14ea1864096413b95ce25e43758b5a822f09d408b411b892618ba08cc30b007904067388794800f00f413a80070016042401b8101022f2bf44d38ac103962dea080cc6901ab037406c8978814b1d0c41f4007807a3e5c01b89a3014a11d40058037000e03545978321157d02960058037000e045c06a86c30cce19cc6c18623020202944b38989053204ec154822300de24fa052c00b006e00f4003811701aa1b0c33486470cce360c73880a50d7a111a06acb31134e2b04169848101aa33ea08bc2bb0079001e01e826d05760ff400386df094e10f425586671b0600f479482dd0da23c82003c03d04da129c21e82bb07fa12ac3348647006e001c76c89a4800f00f41fe800b000e068a080c9a91ce22cd2052ce710202296201ec03716f200f40528037022e046c21e814102ea04640ca8851053a1c3a0cac43d05321c3c440417585aa10f423f8ac5058e0a6428086a6828300dc596413b887a0c8414c870f1029046e01b803d014a045c0058b31008a046616a806f09910356310864301a9045e2d78768814b0294173850b061e007c6f580af0281029601e80370016391408b80a50b5626a45808b7d05c20f1a052c037087a11fc08c846108ea046c052897882373e7c57d411988da1b0c10f8978822f11fc4d38b8115fa16ac6e68d830cce03567d68b7a814f0f7440a403d807a11d401b8b70814b394c06e8118807b035401b85151432002c5c1803d02ea2cdc5638b7f05323b64325864f0be61814053403d801600dc06a8b83135600f459b8e71014a177a01ec0d5006e26ac0058b83007a2b1c5bf81d70dd100f621e847d135603645638887022e2c0c72482370d6e29ec01e85d4822f221c6e685e1084e046a06ac0d50a2a16bc01b800b0276045c0ba8aa9165e3b6424c86450c0e0d24573808d0b0d04ee06a85150b5e00dc09d843d032a39144c48b2f05c21f620cac19512ce26944bc8ed90692183c327419581b234641708195157e08f454c41958bc2182c2ef86471db20d2457d413b8b5e00dc005849b1661035606a803700162e0c3618669014b191c05240d581aa0b5423f8037025e145427a871d027610f42c8413b806e002c0268b7b0886117206ac0370016035408b86c30cce19a46bf86471ca604ec57381758a2a0e0209dc00b006e045c7228ed9165d045e0268d211661035608b846d12ce145439580d512f1045e2ca804d16622b044d3823f0a2a3a7c1878a1314ee0b8c16581dd15f903564c4893f05420a6c0ac81631a19029676c8b7e806f) (ReplayFast.packedGroup 6 0x346c39e9086834f11fc0d344f386ba35c2272c8b51ca623121e1c3c3121d023e047880287131d941c4880089c72e5c270c3dd1121136647e85ab11fd132621a891a898f1d6440141ff920607fc48744bf91e63e7c49044a791ee3e7c497449d8202249224dc0710099123e17d887e890f19f4495447b8a26002a137c20b04dd11ae4da8521136511a6003891c83f707ec6fa44638352081c753427188ea09c2053c4a91e6a029a230c3dd0b81085e230821704122522230c993041a24f21ecceff102d029622083d90949027604e80a4888f110479842fb87960bea21dc83b0b5e212a08cc51302310df6073887a84ef11d453e4025804a28fa0f2c8ed006e2b12012c02500c21182012cad108c210ec01286b506fa10ec56789df0b56148438c820d03521a7c13b85f903ca2a6a21dcad108c200941be809b087608ec5678521042632c221dc44700e2002401e8f01075a23bc4768e6311650df60128d2108c1009621d80251e322aaa0e3c3d306f906ce78881b3038d11860128aaa88bb37ac34c8bf4888f2b3c2d58ad0888b0f74567443b804a2aac212d013039110767d1867a880f058c33042af889e0aba044c07701110fe621a8b38878f10d421d8b2283ff0b7c48681ff078d0f9e0398bca8787394c47843b9887a10d44974025804a28fa0b8c4351591009613a8025078605c41558abd15a20b4403789df159e08241e342ab8b622fea0b8c2ab077205c401243db93c610d44f04171856e01bc0b889df05922b44565825915350ee613a83c307710f1e23f85211d5d0f0e0388024877300f447243b594ee2a1c1918a6c875b11f4492439987ba2a0a1cbc2450bce32d21c4c3dd07a6247a1c0c64309490a462b48e531c9a165a12cc20f05220dea012c853004a28fc12c8381010e11d456442598a2a2b3a012c02504b221042d882f910461dfc30c86211afe190c38c88590e76011436d885484b3009451f8259070309d4568402590a628fc01282f9071216bc1c08045072e09d4571439784ea144c5638ad707230f4c35d43818e760e04571438985f20e24022839113ce1dfc31086430db62b521c8c2150a2619641e986f913b90e2656783818a260d266f38ee6806316bc23f821505a20b243bf810b1b9218641e984351afe394c57d402591ca0d2442080310b62001c28b82170b6214fc0124349947e00c42d880070a2e00c41ee85b105f2096438280451e4e19cc31182750b51096623f8087060e11d416489e08063096449483490b5e00c447743498ff6231c10a82d105f2144c00588e3008a11dc1e9847d1b960b2428a88b2855716bc568425984b22b3a153cfad17110966289810083af03bc33d41bf85a630aa0dec24b05ae4054712419d87d63f720b7c18f1885054e0738e5d1e4903ae0758ff28293308460f835f182d04b60ac894680a701bc0294105825e13a40fe40bf87d602fa07dce3f1c41014e029851301f5014e07d80530cbe2cf402980fb0cbe04440b74053820a03ec11f80530849041602980fb0a2604bc00a810513fe27944f98a15144e0b1c14c824b08f209642fd86031b06190476c8a2d033a09cc4a38f9314690416096872301f604b411c812f0a5a34a41988513002a014c0828ab1154225bc5698ab91ece0a4c06b8f43088a242a082c05301f604b411c812f0a5a1a640828d290662144c6e2801502c60b2c0a48aef13222ccc5a98b45164e0a3c12582d901ae165423c8445064611ac63681bd18e1052607d812d0472144c00a805305320a9c155412d81f6144c00a8053025a09d40ce80cd077e136423d81491562290c5618ad302a62b620a4c14915de2d4c5a580dd070105261658149037e1c1c2fd83890c0e0d2454641bf94a62c4457f8b1502a73b4c23c825d1db105261658a9507222c6a096c0fb0a260054097805302a62ac45508a4312de0a4c09680d70c32360c0a48fdf04e62b820a9c0fb0a1a058c029815305ee0f6a0a9c12f0a1a054c139852b072e3dbc1538fe502b231aa029c0fb03ae2cf407d8513011a00540df80fb0576287c5a88acd0592086c17e815900a503ee07d8b9281f30a8c07c43818ad20d2430686551b222d12129c1691501079e54a8169163503ee50f80fb1cae0e040f38163159a026c12983e68703079c5ca42538a422a0207dc0fb1679079e07d826d167906fe14c8acc82932a8479d8ad881f701c45ba8b93143e03ec0a4822305920be41d58253037e2e542d681e70f5a2c241c08b8c83cf16b45848a810526079a1c0c29306f506fe0a480fb05f20eac1298ff1037e16b482286191b0626c47c98b08837f3fc41118ae1037e186c0d1c5ef0c2d03ee17c83ab04a604440d182ed01f6033418fcd1303dd068e0a482c905f20eac129906d063e068c4d8431f82220bac1cc41a3863e2a020a4c2c90446068c17c83ab04a609d47028f670d520e044df898112de26e423c81491db10e061c08d830c320bf40df866e87033ca45c641a38756068a0f3c2c903cd0c7e7a18b95060e2e4a155c1631ac505be00a82530556022e09785050a5a022c0b7866485570c7c5404171825e0aac28284bb02e10c7e5668a1f063e0b1c7f2838907010e4638383898352082430085f303850c7e00a8253159a0c7c50f4171825e0a8c0b8431f8a0a0aac1638ed30be217fc18f838182b2096a18fc50d0512))) (q (q (ReplayFast.packedGroup 6 0x324406086f90116056451f418992ce269c4d286db0ce6188c3bf86270342254a060c0c11c0a14646fc85071c7e0b14179818904be10d44b5897d05163a6212fc07f0bea3b4c4aa421d802609f20eac6db16e1069e6e5866905663fba05fc3ff202100d6282804707d60e6c1d180350aaa02fa0aec2d305921dfc0ae8c9e82bf165416981330db60fec21a86670b6e327c76f8e730fd607141d283a70042134c293415d842e18620adc029092e053606580f1892a0efc7d040138a2601c4078814d002600a436386f50d8e091404c86ad189d053600989f90a2603c401480131dba053459f83dd095211d459c414d80262cfc3338d83029a03c4009807100522d04785807900f61ab43338d7f0b3a3ae428e84d31b063f7c33485fd07622aac3b58ae90596092c06f825f0ac6198a0a6c0290026262a078c01301d701c443640b585a6087433386730e02188c412837906060a24102857711f62082009c0b50052004c075894101e2144c0a640f18ce6188c0ad82d30a2603c20adc6730c4624ec16387090da224e2075c513005202d400980eb128205362408f0720b2286a075c013016a00a433386730c4603ac28980b5029a189c4f389e9045a097c154414d9b0634b405a8071027a0b1c13289d7076228fa09ec2d3044e0c0a078ca2113be08b480b40eb9276250c4a582c708ea11fc16a831d0a262522009c0b500e200a4405882f09020b4c23a8013106a03ac10e86730c460c0c28986c70bcd004e41784750902004c075c4a90a261682009c2d30902087433386730e02360c6bf8623104a04f47dd8ef906060a240ed851300262082064c5630ca502d61ec807102c6057c0a6848105a603c430c8d83027a01e425680210c42190c30d8d7f0592144c0998497016a011422980c91592069c5c58b890a6a3eec30a83dd0a3e1474075811f867a061a075c3f70e06321c582815b02ba18c2064c48105a603c430c8d83027a01e425680210c42190c6bf82c91d1a088423a9053063a0e6422287c1172e01b429a855f01d6047c07181ad04c102d636d8b8b1712032405a415f8a260f6416980710d8e179c12281871f9a15ac30c86211a86360c32184ad019e14e4022852b0826116c1eb84aa829b01c444480710a260f640a6822320b5053623a82d3090204cc1648fcd20a618643118d831afe12b409e84e10b2a14d47dd814d0abe1d9c269888f03aa01b428e854102be03ac43044e189c2226a20cc2d50d4d0f6628983d9005226b21ecc02900e20f6440b8221059211d47fd856f083214e44da456f8d76011229dc28d1ffd13a62358954886f0b8416e8a64883711dc284440b92e225cc38c8a3e86f70f2c55a434989520d061e58a06829f053c58543358abe03aa13ec029134509660148940842f360c6bf80c981923f7a0ebc2971ac506d614584e8834f15bc3ed41a1829e25e20c4c2170b7502fe02580be830b00a44b44123852e1a9a075c2a318b60bac0758010823f12a41ee8b0a81e73c64573402984ea096408f8de71dd203cc01280291e3229f450d8b05053a2ce208fc0f3004a00a478c8513171611fc50d8b3914fa2e24165830681e70964018c34105e206140658075036a3f3a014c11f04b200a46f38ee7009a3ba407981a108ea3c6409183d30b0e29cc0188a0e82470fec21a847f08ea069a08fc2590052379c773804d1dd206841fd843508ea09f42d140f384b21fcc02683fb086a00a40d0847f08ea37140c2840503ae191432380cf0246047c6bf86510cd2106c251833507920e6c29d402983420964065806d080206241a4804d1dce00a401a80f30b063eaa1a4c47f086a0fec1a4837b08ea3c642898715034d0dee78c886c869310d41a0802508fe11d417c82d5058e372428985e683af032c21b41a1834209640eb83490099075e0d0825907f610d423e84750816069e2e684a2834309640d08f370fe609047ae41a183423c645a041a184ca0be40268435034e11d41a085130bce1b2454240858196068404281d684b309642ea825906f60adc78c8b3a86f7096407f837b1e322ba21bdc3fb086a11d478c8b411ca609f634d86470809096612c8a1b01de0adc13e85f3150d09f607f80ef004a09f407780ff004a0a74582427d858e2a2c527821b06f5096615b827d143a03bc4e680ff13de03bc01282c704b2288a13ec27d0bae17ce07780ff004a0adc14e8b068baf03bc15b8a7e84fb10d41fd827d08ea101412e8ed284fb0fec21a847501fe03bc01284050c9e18143838a4c81ff03bc07f82ed054609f412881a081df394407780e903410c1672983050c4d175678c8b388b9308241bdc28b06f5171614185c182da061a2d4c5d71675168e72988608b4320cc1ee882c8523039c148459f96fa3a045bf459b8b022baa2cbcf3b1b0a1dfa2c8caf10b030b647cf80e7204a2d222bcc6671b063cec57444cb945e3cd4509432b80020eca082c52f020a41020afcd7f0b3a008407180df0ac606ac04185c70b6618b4195815f099515be2ca87e689d3039c357438f907a13a41c74547871e07f229dc40b0daa394c389453388ea1b6c1fd8e148a5731d469e84131a8514a60738f9f10f60f4449b44c5926616bc48443b98772131225fc007001612fc23445039f5a2ce2280c47d0c7513a6274842c84e30b6413844f7807a1a4a10fcc0f043e) (ReplayFast.packedGroup 6 0x1c066806f075a02340cb81ff029601fc46a89310d0e24ca03fc00704fa065c03f414b85da0c7a046c259011a0a0203fc007029601fa140c00711a222f4482829d11e909f6467890311e60a7445d414b8016001c24b814b086a0ee416388d3117e172447b407f80fe1a842fa84e507863b4c46841ff800e07fc4654265804a2282131c37b157909861fc8b3a84bf0eec52d425980de004a10ec2c7041e3a220a9c24b051a054a0fdc595004204cc20a80e10ac2135c1d380830b8e18b42d9832902c217aa011c4f9004507de21a853282a70b640a940a588ea02920f6c5ab0ec506b62d68316835710f41674119822204620d3c389002906860058468833b0b5c231408f811e00520cbcf010029063e169843683131e3400a41018222040201ec1110079001e0888006806f0eac01b418588ea1cba09ec2d1193d049604f871a824711d439c40f98b620c62071c5af0e0103062d8831c816b145c0094081854a04c2008c38d1b1a004200cc3dd1711004e00c8013010202b628982a5056a116c27d812f1cc2139c2ab8280806b061c28784f9055d006601a80131cd2398472282e5015a144c2aa810d02e6014400c40ad83da004a040c013054a16fc01ac013054a39147588163198a32440bf81971f1d00665ee8cf3031e328a009c013003227e200ec4fb0339004e01a8477003200a400e8081008a3714009812f0a9a1e3c27a82730546008c05683cb05f612a45568aeb0cd217f405140ad90d22b945958aa701461c9426840238ae2114c19e8125073d004e0148019002600740118edd006a11dc43683d3095219a42f786dc8103007401a8477003200a423e898b03f621bc1e985090952297433386d1169202d42cd406587a207da011c4970da209142f385871ea100760b180350032019428280470102008c22986d301f204c400e80c1015a2ce2060cb29154e3acc5724081825e2f7464884f5033633ca011c02900320304282801300461b440408e0519ce33dc05d874b196a31040ed8a5a80471204023806508ee0064009802301c6116c1bf80810952199c6bf85a90b222d3a011c48108ee2d0c5a48b470b360b8438f8f3505462974333816b0045038e23b80ad164a2ca45958581086a0f446a682e117ca2b9419a8a56818326344c780ad086a06844c340b585c2048a051c2cb02b214ea01ac01900262cb200cc0350182120400c80e3058e028c23b813d008a02d4097854d0ae20a243578ef9019e18847d58643067a14dc25440b58146038c163803501820b4c2408019016a11dc79a84a907a620ca05ac673016a3cf209ec0e3058e030405180350032061422d813d105e089c745413d818212040518477026610d436d83fb0cce19a43238bb31bfa1aea05ac6730c46038c1638035018200642f386d1027a02d441a4185858e120423b853702b5028e01a8185008a004c00c882b01c60b1c0b180c105a6120450880a308ea0c7450b41858032004c060848101c60b1c01a882b1d1a272c3688a1905a606d44f681230cce1b6c508412385460ec4011816d025d038e00c89de806b0304240801900261414023803508a603dc1bf853902620a2400e80e308ee048c1638ef90c42190c1a4412393c202b44ed40e38e3a28444f68a19140a11d42209056806b004c6e280c105a6120400c80e308ee048c1638185051606d431386a7144a188421984410c86282401a84ca830b00642828047030a116c1bf89ee830b038c00c83410032030407182d302460b1c240847702b712a43398623052e3be2091c4770a0a011c4f083db13c602b40e289db01ce116c1bf89d681c7030416984810032004c38e89dd1422284c23a84350245030612c80198032056c07180c108ee0b242408185025e15342b882890d5e3be406786211f56190c19e8423095106162d2847705921a0c447415b81c600a468e80c1030a0a5c0d3853902b60a8c0c4415b8d9e056a0d3c0c10052038c0c28d1d052e04840c4c54d1fb5056e1648d1d02b20a5c17f861b0bde17f475140e380320304071847705921204282804700ca1b4c22981310512007477c86210c8612a41e581a71569038e28280470182019400c802901c5053e23f8418815b11dc1e583230882053c33484a308ce1194056414f8c26191c7e140e38da6371423b82c908a614e4098828905461b3c00e83010c3618842fe8643029e056c1e580e309de12a20adc97704963af20a7c97312d6111c4b240e38646359a00ec58308a1006600980c102c6087400c82c90146007206fce050d51028e240812f0a9a13d42b882890d5e033c7d5833d1b4a0d0c02880a2803b2ddc16482230d8a0b4c24083fd1b95006622984810592371403285050da6011c29c813105120a8c3578ef90c3217a46bf801d05922b1c54c85350c2a038c13185670ac6037c19f8da5035606b46408019192d0306060815b0592004c0c484770d06053c0228dc50da2334437c83b5151e116c01a414f82c617a40a741fb88ee07861fd84350b9a1b6a0a7c47705921a0c0b882d3059237d40e2820901ce28fc198814e831303040ad801303122b040d3c1630bd1062600981630bd20b2455f8475086a07ec6fa8a3f04460cc456240c1802600a40ad8189018226ba0d0c45b19dd030623e801300521b7c06086d12056078416481a7095103060b180130052)) (q (ReplayFast.packedGroup 6 0x163c0bc88d7017a022c7b484a11912060c674404b803a011c15284530096061c2b8859309ba3eac07680f700d1012e00e80471cc2395c14f84531b420a9411d816300fe012a045cc990942326a025cbcd009602f4161874680ff0074023865f08f5011e023807f011602fc057808c81bf0b2c0ac829b04b502fe00e807f008e022c73082a5053e08ec0b185d9017e0564642828d028902fe56d85ab15b9023649985ab1261022e023801d00fe144c01e865f1249011e136801d81160074023849e811700743948047808e022c038800a8117011c229808d01da03dc0348047003a022a046c56d052a1aa2045c06f01bd011e03f801d0d8203a200ec0470a260074045800a803b00740238513007a01fc04584c4808f011c23d80471fda007415b806385ee03ea023c51300fe007424b803d098a053403f801d01d200f404684c4803b0cc403f801d0a261cd424e401d80fe007439a8aca803b018c03f851300de0aec0978dc504e614142808047003a03bc05f8afd161e0bec57a40bf858e04bc05f82cd04e60a2c38385fd0c360bf4107821b139d03be4fe8aed1d8a297a074c07f1675018e39d851309263744345842f00c603a47d040c584c21292042c47d0af2129203fc07f018a03bc038826d00de00f40428e4509b203f42d588db11de078c46240fd83ca230c76288d881e700f46f78104810b03bc136840d092e02140a640ef818a03bc079807109ed03ce038807f018a01bc26080f281df0314037807f00e2130407983ef0726032c20683ff08e6125c24a802501fe03bc2d885af163a03f454b40ef804a0b2c0778fb1086a0fec59f84050b56192c7508a6481e709d40aa80f30b622c2c080815b159d04064ae8949053a25c2079cfb114b610341308aab16722cfc4fc83fb041a06a4165840504ba070a062c40d092e03cc1368d21029a0334062863281e7144c080803d01e6157428980b101e7040403f840d092e03cc0a6808d8b5e032c012846f150a16bc28983330a2a1414023801d011a286414e8b02811b058c07e8af713ea2c4c103815907960c8c0468d0481fb0a7451140f38202103424b814d00fe296c065846f00fe00942898505008e1454199801d078e0af407e80f30e2e2bac13583b281fb0af47d880fd1d8a27da07ec3c716720fec202864b0c7a03f41d941018a26053c08081410162239415d85130202056c47a414f8a26371428a807f0a0a011c0a082bb003a053c0ab8f3b02b6177c1318a3f0bde1aec76989e082af11f40ab8af882b71c1c7f38f3a82af2bcc17d8b04829f296c55582bd1f6227e416583c708fa0e042fa8ed4828301fc13a85150576342c0a089691282053c755894c829f0a5c0ab414192c624f47558974820b22b401b89a8817f15ac6e040b18282241203fc07f00e202c41798e350d7a06dc70286ca81633c5c11c852f020a04bc26d80b080ff395c03f85b10b5e02fc0388b85173a05f435d40bf80fe16bc057808b125501fe057807f1cae022c482407f815e01fc72b840d092e1a4c2608393019602fa077cb470b562d22057c071007901fe077872280cf01c4006c06704da0032033c00d1cae019c03f800704b2056c0c480af097e129c0a78529086a23fc0f688fc82b7002c00381fe829f236c464829111a502be722800c80cf096400388e504b2002c0038925001a08fc1888289061e0b8c12c8e9f0c6a01fc003851502c6019c21488c91a1222d2033c8db1a122312006c259000e2414006807f05a60964240800b000e019c47188e908ee02bc47683d11e6a1a740e68667116601dc6c181f902973cec46e40af801a0cc40574067801a01fc12c80af0902002c00382c70662052c48e891f036a23cc03388bb1e1a188432186db1235052e0578259001a0cc4003819708ee01fc163848102b5003612c800b000e249412c80af00fe001c0a5814f001a238c47688b308ee1a72006c0071232120416381b5000e11dc70281971bf20034829414f82960964057807f000e0aec0a78a3f1166165c46e414f80fe120416381b5015e001c12c82bb11e9052e28a800704b2065c35d8922815f02bc12c8007125502be12c8007015e2412071c21711f60a240a740af84b2001c48c80af04b2001c0a588e508ee01fc24082590016001c163815f12623cd4341866701c623046d488f882bf096403f82c708ee0b842408007032e057c1028dca82bf001c0cb815e82970964005800700de068447488b30592052a0d0c2590016001c163814b1249057e7cf8477090212a43338217029e0a2447d88f4829714fc23b807f0902096404f815f000e248a057c259000e24ac03f818f04b2120400380af0342052c46788e3123e0576163830682970964003814b0e3e24a20a5c47704b2052c03f8481000e027c51f86d711b20b1c1e88f35039a372c6dd8f1f0cce19a4336851d0a3e150c6c181fb095902be12c8007120a09640058007124a096400389190a7e01fc2408259000e027c23b827d02ba145405782c702be22fa13ec4770a7e01fc2408259000e027c51f82c702be234a057ca3f02ba22ca03fc259000e22a412c807f05ce02bc187407f84b2001c454807f1ca209646f5407f84ea01fa0ffc14b1265068648188cb0e3e24320a5c00b000e2354498871f034102be05782ac811b058c160407f84b2001c13282590016) (ReplayFast.packedGroup 6 0x740078047026a1b4407b4047803a003c074401d803a010e007802315a216bc555401d8086003c011801d0662144c39a8a3f0df6011401b81710bb900de23b8475157d003e0078037003a011c092802312e216ac4b940478da2003c011802512d1003e01b8023003a120402180470a2e1afc007803d009610d40e384750bba129451f866705ca08bc6c18e691c92052a025c00f006e008c56a85ab15ad003e00e8043008e145c09a80370046125c17486bd147e026422283f500fa39a41a781e50ad6086400785511895011e02184810046012c04280470b560f7456b89e911de11d422181670949011e042804b008e010c01b8023003a2b5457181e511da061c222844305c211d413881ab0e9a2c2c02680cf054215ea042c6d1008d012e75f8047808e012c0218023147e34b42f185f900fa00dc00e82431c9202144f3819d1545021624080230b560f741db88ee809700dc00e82431cc1011e01b801d017d00de01b830b0a2600f40118047114216e41324047806e008c78c8968806f0c2c289803d0046011c01b800b11de238c47482e107a611dc47384350bba1d3451f80e7046e392446e40478a2a12e40254037804600743fd803710a1010e011801d10a500d60118f2d0049008e01185ab0b6200d40428b408047010c2d78023010a00d43944043804602145cb40358046021400e8035008600f428b80c501fe010c01a8085007a145c07780f1004612047838122808700d40808023010a00740828047028211d402c85170a16023407d81a701e6029421a8145094a36dc33382a11b063cec26c4035806a037c0d2804281bf00740808085008600f406280350596008c06f843102b200fc14d811d1b66096a06fc0430046037c1508b0b1fb23f9c05140df8376008c00e85be814b11d40118085003a002c0d380f3014a0232021c101008e008c042801d0086002c0d386bb0119010e0ac80350376058c02183dd078a321a062c06d0391010e0118101125100d60428101020a00f406284750046007406f829b0c0619042ed8ed91116002422f81cb008605342d58867006a21fa0a6c86510fa00d61508034828b008c04288d90b56236a0a0c023010a1242023c1010046021402341058046021400e88070b562022080c023003a151207fc94b0b562522078c023010a28a42d58a2a81df008c042801d062503160118085003a224c2d588948117144c01e4023804603bc0428513007a157405840238a2a02140778023018a27e2011c08501de022c28a801d0062144c07f8dc5025e058c24b8fe300460fc481f4023804603c207fc01d0a4503f6151815104fd03ee23e847f126503be74f808b8a2a022a052c4350bb9022e07d80ef010a00740458531014a16bc8168513151600f453d88db072201147f69037038101a61458068814b03ec52d808b810a022c05280c58b5e288a052c0fb13f2022e07d80ef010a007410581a9011602942d78513018600f40058921008a0ee41e9847d0cae3f82052c08b035203bc10582cb01f602142898fb1007a002c4818eeb19fa0f4c3bc408b81de021400e808b0b5e144c097850d09ea02944da8de7053a3ba458640a5859612046968721048e360c5bf828b0cce2c0c052813b08b62d72045c1a901de082c16580fb010a00742898fb101fa03fc23f808b1bce3b9c0e185f50c86161c06240ff96922cdc4ca83d31bce3b9c2b740fd8352082c1658d2d1fde177a07dc51501f60214289803d01de0074025800b119e234c1c8804c8097144c286832709ea058c02540fb8a2a0214289803d01de00740b180fd0016062402680fb07a603fc35d88be81ff0f4c23e82cb041606a40e185f10bea17fc32184a5086a391405188f681f700f448c40ef810a007407f8513007a050408081050a2a03ec6f383251dd23b9c0778045053a161c35d4141803a049678c842481ff021400e8f790a2600f407f8105025e145425d84f501f6049409d82f71fc6344c7e7413b854605442c94125807a041400e845b024a16bc43582fb10d104962478886820b00743fe85af1011040600e843a81ff0214289803d003a14540b1880301fb04bc27a804b854a012a07dc01d10de16bc44a40ef803a219c2d7885a810b1b4404240e9803a1cb2042c27501f603bc07480850b62007424b80990b4e03f428b83fd201103f62d885a7003a026412281f5186d03ee00e80850e4e03be074808501de09d407bc01d092e2cfc1ee80990d5a04941fa8517048a179c61b40ef81d2007443640e99cce1b4407440ed82b220ba074c01d010a02fe1218634817b0f741e989a8810b0c2c04240b3824626b2042c2750109022e4c589f90e422cb2042c08b003a1cd415d85130b0e01147d8898b04c20212045c2750116007439a83310a2a0aec022884110c2205c09d882c811709d400e8735008a0aec28a83310116255452682671399022e00e8735008a144c15d8515042a022c4bd89ef0e422be2045c47d051602cc03486df134626b431083d3086a0e0203fc2c7052e089c17e4069858e3f52025ce450115011e49685ab125d007600e80470096002c28b8e5700d20c442c6858f02f21e62034c01d1c8a395c023804b0016145c0b1818700d200d403f858b011737dc7a5818c80ff15c46d08593179a1374142842c80d3007472b80470096002c28b81630b1a)))) (q (q (ReplayFast.packedGroup 6 0xa404f847f000e009400580b1011e246423b80428017027c0058045001a003c00380250026021c33986230186020a043c00f09a20752041cfb1010e051a014c0830046001c06280070106008c00780df075e00a42e540df803a1d82041c007001e019c0418515001e00a44014083801a11fc00380250106003423f8007004a037c1638307111d020e05287fd02ba201a010c01d0dc10036010809f000e0034041811101d1025e04b84aa81d30b9c22e408381060034068c01d0115020e010800d000e009400e8b8b08862e5c00e800f07ba12ac33986230b6a2d02010c021003a003401e800700e20312010c01d001a00f4038801d001a001c01286ff003a21d444a82d108ea0082025cf19000d010e00782d109a9003600e800d014a24aa006c00f001a001c02185150052007a021c00f001a011a010c2c701a1006e494815d11c9001e011802112aa006c01080ef01d2020c28980f1001e001c45380430096134410581a905963fbc33440f181da22a2074c02101d103b600e80ec81df008440b40ed80e600f2068c00f0dc90086010851300350086005800f000e1204099801b009a020c0c480d10b2a0b8407680ef119e234c36b83d309a210d41fd812f1b763c7c0e6874d0cd2387c26684ff0ac2008403c80e10c260caa077c00f000e062420d84c9201d03b6007800703120344170800b009a20143fc87fb0db610d428a8c730cd23bec3fb81db03be17bc3b640d1801e001c00e892111b6106c4044083816a006e00d80831365029e1ee80648107020c1ee801b001e029c35f801301de11fc0768a3f12ae24e444f84751f5a042c334894f0bfa24e4165889f1c8a03444a640ef801e029c35f801301060f7400d801d137a25cc4a588af08860b2c25586690ce617f43118231132a3914068898481d300744da40a78036020c05380e907ba03b435d895681db021c23a89ac81d30f7400e89bd014a126445740a7803a002c818800f0106006c36f80a70cce19cc6bf8623003a102c36f80ef001e001c0748e81113e03b44a740ef803a080406040e9801e001c00e895f115e004c742899501870b1c3844083803a3de400d881d101a003c40f8e810d42190c04186bf00261fd47d688188107006c00e8f79103a2034007881f1d021a8432186db1031006e041801b150501960078f528037006c03280c3010609dc00783dd05c228fc24081cd0182003c35f8013147e120435684c714fa110c8278e451499006e06180650106006c1ee80ef014a03a423a88d281df003c25e40e9881a0f741708a3f0902003c78f8e79018206e44658e490a2e090a061c083013b0074542408380ca020c0078d2d0bca1a846c08d830cce120404e82a7003a121a04ec00f00261afc36d8b888107020c00e8b968107019410c83dd0ba501964208065013a223c35f801d0a42026c416820d01050276032888f001e120474086a10c861b6c4444083848632c2032c01d1121006e03280830016003c00380c305c2006c46780131d0a29e451f848114b23c84060401b8016013400784d10cce360c7ef809d05c211dc0e6807900f636ec78f84d30b2a001c24081330ac2085c07084151c3e0e9400d86d711a6028600081f6803704cc00784770902134433382170b2a387c1d28d831fbe038403c807b147e006c07780e8803701e403d800f09a219a423b82e10b2a120409982c71b9203043f380a11c361a042d9862d0652058400d40ef801e03b6742801281d304cc00784770902134433382170b2a387c1d28d831fbe038433486470e62297400084028187003c240801d14f62a5c54884771e6a199c6c18f3b14aa391451f8481003a063c53280c1858e0302041c00b1a5a17943508d830cce003c20d8481003a020c6c08b810db6167a041c00f083600745c280c308c10196005888b001e1204099801d01d2212c3558849107e02742ca82e11e6a11dc0e68f1f1b76199c2b085650a3a360c10b8fdf01ca038420a8e1f074e020c2e385b30c5a0ca403240e98016222c00782dd01d203b406f8d6d01de3e7c078871f03da10d444140f1853e2192077c01d001e225421a81c501ce391443340ed89020074076888710a2057444240ed801e002c445848108ee03b438f8857058e04f410b8619043903b600e88590eb6226c16380f881d3003c003801d1012201c38f880081bf007443a887310d61c7c41d4043801e001c02140bf801e0e5c28b8046806b0bd47cb86bd006a3c6a05ac00f0a2a004a00ec0230039023623a800f03c1007600e800f011a004c2e5408d8a2a0076023801d001e1b440464047892e011a054c6ad10d9029600780b4811b145c1cb40898112224c1108a28811308b4111882e80db01b404480a8810b003c281404b801e004c44e400b801e002c02c8012803b012c00e82350c6901860768d1480970c2c00784970db21b1c00e4047801e1b62021c00f002622cc47188a10e421fea00ec06104da003c00e80070a2e0c2c05f401d8616003c24b826d003a38bc1fe83f50132131c62a401d801e145c009801c806b124c0d94023801e019a00ec00f098e06ba007c035003a127c00780350e52007601a801d0046010c2d8827512e1010e00e800f004609d44b140358086008c00e803512d10076011801d008e0aac00e8047001e1ca2023c023003a011c2d88ace808f) (q (ReplayFast.packedGroup 6 0x3a00cc0071729004e00381e910e1003e0038899138a2a540f38b1b00fa054a006cb411c26002e59e800780160034005801d007a144c009801d001600f4003800f088a3d4a009c853000f0074005803d0a26008c003400d803a02ba003c00f0016006c23f800d0dee18843218fad003201640448013135a22245c48007003a002c01e82f1001a1bdc30f85d107ba01b200cc00f0016006c23f800d0dee18843218fad009a3c9c00c8888803700a4005800d0532004c021800700b20b1c00e803d001e009400d80370c42190c04b4037801e3e4401b4043803a26f44e38639103d00a600682c700160a64088801d001e01341dc847d005211d47d686a70cd219ac33982b10bfa109c3118255023a064c1544037803a003c0958866805300745ce870f1129004e00e800b007a144c009401b803a138a009c01d001600f4038800f001a002c14c82c71df2120431086431f5a0c8417c86bf01123d1a006c013001a0464005400d80360074005803d02220034219843d093600a406381870ae20cf46f5842c8053007400580a700790036009800d0016007401e802301890036014801b001a11fc005800f006e010c4dd40378052006c1ee800d08fe02cc00540298036008c006847f0016003c01486bf006e2e24021c3151f5900de007800d00160f7425586690bde185c23f8123143500a668c80d90bc2109c35b401b8016006c01186fc8037004c011801d001600f40628023092e00a41fb83d70036008c4168163207d00a600e800b007a00340118029006e126c00d800f089e010c23a816300c1010e22782e1001e2f940e2855f019e047c2164037801e11b423a88888053006c011800d08fe002c0078819103a202c7d681a30cd1006e076800a80270074005803d0a26006c009809f00521afc0058309001600344fc8b3f059611fc042866b084e19b42de86690bde1c5400782250a92406c2a584cf1672147423a8ae90ed60b6c147824b04d22f940c280db01a60322014c01b001a002c007872b15d100862c782828037004c04f800b003a00f4003801b00420134012cfbd0122040c2ba85c50b1e1c342004021811a2ce200dc013003a002c01e8111013e01cc00382eb001a058c0668deb04a2006c02685750b820a1a00dc09f0492006c4c986b11279006e21e847f05c2036414d890a8027007400580eb00790036005801d01160034010801d0016019401e400d8016007401e8513003a003401184e0801b0074005803d00e20034005801d10ea219c14780131116002440f81cb1129004e005800f087a03742558fc90cd50036011801d1c8a21d2005c00b0a26006a005c00d0016027c2e5801280370034007801300e6058c00d88ed0bd2230a00dc013001e10fc00540138016027c023400d8016003401480a50036001c00780130d2a25a200dc00f0026145400d8007001e004c34a80bd0dbe089c196401b814a003c0098515000e003c00986950dbe02f400d802508fa001c00780130d2a007425486671afe18fc819401b800e003c00986950036262a014c01d001a001c00780130d2a26d2006c0a5004a003c005800d08ee11d40148f9f15f6002c01482e1001a001c007801303620bac021804b04663fe430c807f006d012e006802905c211dc012809f07fa012c03f8abc8097003c30c8621042e3f4a021c007001e004c00d800b1f620032014c00d08ee00745bc400d801e004c28a80250052003c7cf847d0086016c58583dd001a36e45f59029095215942b0851d00f601e43338d831fbe03840128a990e82012c54e405b808600a404f8007001e004c0d882eb04ae0b141fe8beb2052146c03b82bf02d6050a021c0250052003c7cf82e108fa004c003804316160f746dc8f23095207346dd85650ac21d4c573866700f601e428e8d831fbe0384012800f003a166c025c00f0141010e003800f002600a400d805b03620bac012847d0952199c19b8202805302d401482d3004a11f400e8ad101822e5a014c00f0026001c00e802900362d02014c025001e004c003863f003a003c59b8af107a60df200dc22f1c45002e011880310a6003c00985151d0a006c0078013000e1a5440b800f0026001c28b8d6d004a1a540058305058e11f41fe84a91ff6199c10280e310c1006e00780131d0a21b2005c01d001e21d440f889b0eb61e844434007800e006c00e80290015006e00d801d0116002a00dc01d001600f403880be8017002c00d88d1004b003c00982590d7d006e00d800b0096234200dc00f00ce002c01280b50ff2006c46940258016009405288d0804b010c007806700163c841fe849707ea007404d8007004a338c0418a5b001a2a0a041c01d0ecd010e005809c8037001c012800b11960b1c00e88db05aa11d423f800f086a372428a8f74801b11fc16a80c08017002c0068119000e002c00d809f001a00741f3803c801b003400e808b001500360038025001a11fc007800b00863eb45c4815d1671010e33386731afe188c38c86f7167d006e00580d1000e006c00e800b0053044401e807101d1006e00e800b007a01c400e800b001a0b7c0038025001e1d9c7dd86a30c461bdc436400b800e00a404f800b00360294074401b8052027c003800b0012003400782df0096023c48c84771e3e39140bd400b801a11fc00580a5120a144c00d400b801a) (ReplayFast.packedGroup 6 0x174007406d801e01c402e406780422d9202ec05d002a113402d405d80420b540f9805d133e2ddc5b484790fb239645b6405d80ba019c0378a0680cf07cc4cc82d505f22ad416382990b5a0c0430c8d8300423ca4036405b8b321164010807500ce41b425b8e5f01720dfc579857d002e15a45928b6d00ba016a03ac45900420a9414f8e5f00de41b427e8eac80bb06ec01081631c0a06545b38ab50b5a17a2001c3450976000a010c05d00420a9429f80231d9639640008044804314fc010802300ba116428a8e131cb212dc03a85930cf2155c2034003868e000c0028e4a80bb172c29f80930045008603d858b00ba01e40108ecb1bd5008602e807b08aa14540b1850d02a200840f5858f1bed01ee03c8e6f00b901e6286805d025e13d42e58459027501767228019025e13d402e80010de2011203bc471096501d627a812e80db01141f98e9280d71e44579899f005a223a033c06f0015016e0378a088047008c02d80670a260052033c06500b1017600c85ca80b7008c00c81110b95016600c800c80af015c02d805900ba3062025c04b01aa2bf2032c09f0021018e23c87d880c301845dd8c4703023112030c0611772060c5db4061833605ba02ec05b06b6309a02dc05700b20dc41ac8c1a80b30dd41b984f280af052460f837706c235ba029c3870ced01466758bd9022a3192024c0490de61cdc681404b81aa035c4d340498de601241b4835118350126608835d1aad011e25b8018804b0004012404380862fe45ff40438f160db41b08d30807f07cc00740339dc6045a012ce591115002606c80dd1305001e004804306360034021804d000239140038f550a1601d418d85130039001e021804d00020c6c012800700610096722831b0049001e021804d01ba012433d80471bd200cc20e831b000e00fc5df4047808e2672024c04306360032023c23700860c6c00d40438636006201ec3951e1d00de01b903b1962059464681911c22330201bcbd9196205940c98c8c800f001c1294015800e0052018c007124d00b614980d705a6085403e86368053084c10788728047001c5c94019800e014a009c21b20450046000804d08a63b24005816300020134229801d0a9a144c39f812902421634086838f11ad003e0038b628017000402686b9000201343528fab0196050c1a1834e8003000475f80110026002c0078459096e0f8c19784491c2600042068029025e35246f385570aa6153c82580cb021a015c0ba8679021e014410f801718c2103c61d8cad0faa387466a40138a2a00460058459096e0f140088013000238146f3810d20da09242a340138016116472f812700920d3c6e281368023002c22c84b7078a002c22c82a31cbe004400082eb1c0a09247794011824e01ac0028010801f115c19d400b800e2b340058ebf0001002e003800b002600040078023006200b400c8947130234740968bc70145006600382d50032010c4f9402d800e206c43180e70ad214f430485fd0e0d008e003800f0016004c00086950a2a07a4003881b10c6225c125828b01ce3792007c00b00021034011816300520074007402985d604bc286852d02da13d42b980fd02760afc276845b0f09003e00388310546003a011c515003500660038fe503b1004e00086d10031003e12481d68003000451f8029001e0d2c2a2400f805211240148e13001e00b4031400f8046120c01e802900020b7c7098459096e344c1e4800f0bce0914009803712e2169c366402d8546116409380f5026200b41418573069d008e01e80291c2600044b98023156500f600088528053001c0008acc804b001c5844001800211240038a810002112401280010052000400e85130a2a379c77480070a2a0ae450f40299e32002a012c00d08920002011c45905a6121403e82150b861b32000c03d000e00a401280230002256c28a89d1008708840e04029800e0094011800105f200a44234025804a00f6011800105f200a67098d13001d00960038001004a26c41688f411b06186403f4025800e008c000881b0266009444c85950a2a058c418802910c6039c2b4828b037900a6003883105f20a8c12081d6804b001c28a883105760a7443140238002008c42080251c262a1417c901920162a0a012c0071501008e00082f90036008c0128599090600a410a9019006e196c3e8809908d6169c62640378d0e06b41e487d1096900a601182f9103a196c3e8901903590096000801b00460be401282151c26406432d87d1013210ac2748c4c804b384c40f402385f2009401190190cb61f440d6888e804b0be403e821520323dea011c2f90046384c03140238f22224200ec00703d10006000801d053e144c28a810d02e6144c28a810d02c60a9473080ad0aaa01440c5401d8a8a000200dc00703d20036003888c80030034000851300e6179c12280138b32026404d825f01523132000c00d00261664000851500ea0174007c50d08b204bc27a813b001d000600384830b2a1dec4c88b3310e229845a2813305c201f41fd84791a92145402b89ff0596082c0d48e370386093c12685ed0be2360c2fb85b70c9204fc13783a50812039429280008027003400980cb1a2640642cc886d08b2196c72f87d1001e026435682a3002201ac2f3825f1899003e71f8bb4801b003414f8e3f1a260b1417485450696))) (q (q (ReplayFast.packedGroup 6 0x2e4002903d0b160032002c47300b602e400e8043006a107c1a3800507fd016e02d801d065d02465e18bc101222f12007c06119d2003c666402b808e00dc04c84db00e601147b1802b0716003204cc09f01320214152803d0a2e027204fc68d0019027602385be8133156401b402d817200da008c02d0021024e0528010807700ec0084007800e004201fc03f002101ae035801080ef01dc008408f83e20042045c44d002102267358010810f414400840859d2a0042041c489002101e6257801080e3112c008406f89160042031c48d0021016e1f28010808712cc008402588b20042011c023004a308c0488c28804b02840498d78804735a4609807d1abd007e22a801080370e7c011400d80862f5466a80891995002e04f800d0042002c00d801f078a12dc760858f0619007e04f802100360094005801e801b027c00683110b1e027c012800b096e0f1400f400b813e145428b85110016005473281d100c60c4418782e30b1a1a6456f81730ead00661f6801880af011c1884029805208a4447401d80420fa400e4043810a003c0478cc6805b016c29f8071005a011c18884c10666163c02b84b7068a02e42c68022805b2cec01683e907ca016c29f806f008e130405c8393068a01ac0218223143900b60388df100b600b40378047065e01e45b98049002d01e65128b9b16f6088c2d680491a71016e0108b8e805b407c01640478042016c0234075979e02445eb406780ea019c0498091181101d66a38c070142353a033cc0500fa352a027cc7d012631ea00bc0171991011e00c8047022213046e280bb016e1a646d1804f0065011e00c804708b2004a023c0191d6e006400a84590176011a030cbd7013a2f52018c03100c233340418cd680c302440458cc68063334c664808719c1009e49580270062019c24580150ea201cc03a879100c209e44544061898e01cc3c881091859009e49580310c520054771823c8027004400a851702c6004c0108027014e01e41ef83c100aa01842df858d11ae05dc03240618042018203cc015004e004c0538517004200dc030c58f0b7d00de25b8010804f00540098517004201c4124401380620054010851702c6009c05688e5002a145c01080370026230a01bc6b11179009e013858f096e0054013858f0b1a160c28b816307be0f9402a80151cd60c6c724818700420c3c72c84b305ca04243e884c701320184275803701560f82013c311002a145c0b18021015a02bc114802719061e4425886290eea028c03c8e4f02d2046c0ac88dc815f2b3c0eb88c2804f005428b8163004208a46418027118a056447740278452130c2d6819902fe34fc68f84df004e13f2056c90d116e1ac446f40ab815602b4209841718a102b66188c2e8157314c62b84111865027604e8bce810b2f440428bce80030004026405f80be0ef41d440a999822f640898c64814f0064652823f00de01c472c80b701760cbc83684fd068a00ca052c4550d19023600b89ac808301045de406580ca335c674808519990196032808d013a331a032ccd5010e332a012c065004900a602e80291075003e1b6800e814713c400740a186de003a04ec36b001d025e1e7800e81270da4007409186ce003a047c361001d02361af800e81170d6c007408986ae003a043c355001d02161a9800e81070d44007407f86ee003a03ec375001d001e652800680f702ec8414029842200a203cc8b1118e075c46540759cd60112021c00f065e010a039ce5900230064006c011001901ae2578420800f01ac7158455000e00fe1cf905f007d001e1a680070b2501ae0358007854a001c72c806880d701ac036c2e5061901ae27c84fb06220d3c12140699c8a0422020c041001d00ee275803b0912368a031c1d30a310176113822b0422298a02dce590031016627480d907c1015e3718018809f162c25b4049879a003a00ec01d00b100fe1d08057001d00d61b1800e80670e74024800e8047087c00740178646003a008c01d0a7e008a007c00f002200cc0388e6b1c8a01cc5798e5909362d9c0008569002e00d425b85890b0a015472d4035878a00ce0108b650066003a008c011164100ce019853f1cbe11642c7858b02ca1a640278df6806714fc01f803300de146428380111cb22d9c02d8015019a00d40f78987163e2c8c59282cd00c500d672b8e4501360d94084867f18c900ce0088e6b1641004600780330a7e004402e802d891601bc3a88138802300445b3800f0f222bcc016884f1cf600cc036868900d21874213800f05f210cc2258459008a09ec3ff402d801e39ec00780330f222bcc035806d0d1214fc17c844b08b2163c0228075005a0a4c06e80791f0e00d44cb810907e60f5463b40798156003a03ac2d1006601b4344853f05f20054470851700d20a2c12582451172186c5d68baf202901ae0368a68806701b4019802114dd00ce02e800f015601740078e130066045c00a802100d500ce007805d004201e403a805d0042003c3c88af300de384c0198a0b122a267c1648293037d01e65b6844b1cf501d60368011001e01d403c8209203e29c203cc00f0a2a004480f8a0c80eb01d4008800f1c1a2dba03ac00f07da2d92036c05d05e60ce400740678d8e005202ecb670023019c036887900da004402e80730b5a01b429f82f9049201542e7891080bb) (ReplayFast.packedGroup 4 0x164c6b2868d0035001601b80038b1e001400183bd000a01c403540058b16024c00f80090066390c00c8005003e01c40498009004a009c2cc80330cba3594011828303b90026049801f00e2014c018400580ce044c03a8bd28007001401a801f00e23594007802f00aa013c00f8071006a1974012801501260074020800900c6000a004c06702260a0c0258009008e01240228c0d01b20232004c009162e035c4e0400f811e00bc02a804f003e01c401a8025002a024c00e8d650cba0a0c0258017001e011e023819e802f011406c82ef135a025c00b4055803e390c01a404f80e2013c00f903d006900be0178034809f00d4049801f00e2010400c80790005010601a807100a500d62c580050126007c0184005800a007c01083f2805f01c400f903c803b00740128071003e1a641a3401d80ae00bc00e80930b1600ca017c025003e015200ec01d00e200941868e4505ce042200ec06d011201c400f808700420014012801300aa026c054805900821d9a00cc091009e028403e8c78801f00bc00280470c9a19c42ad400d806e001600e80b900b600140418079001e40f4006400f800a01e402d80b9003a018400780a100fe332a002c01d000a017c25d8077003201c41a24019800a017c25d80b900b6006400e84fd00690016039801d00b6)) (q (ReplayFast.packedGroup 3 0x18c03480031c8a0002001c00d000a000400a806305de000c6318439111100160058001801a020c000800d0042001401d80130006020c031806f0d32404c083868f068e025401b807b070a07f4028805900123172002c00d010601146f58003000a3d8c2bf8011007e003456f4009801a002200bc003008500560038012802318940018064801301740144007800602147308007005a04a4010829f039e0c3417285bf1e96145c01e818c800f0a94008800701160022008c2a50021001e00a8021054a39840988007005613f200ac0150706021200ac4dd011600e40404011800e04c2007c01100990036001800c8013) (ReplayFast.packedGroup 0 0x170106003c0418001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24818 : (runProg 6 (evenMask 217) (s24818,get4 s24818 0) p24818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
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
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h62 h78 h80 h84 h103 h106 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u122 := (R (R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126) u128 128)
  have u118 := (R (R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126) u128 128)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u54 := (R u118 Z2734 118)
  have u58 := (R u122 Z2946 122)
  have u121 := (R u126 (R u124 (R u122 Z2973 122) 124) 126)
  have u90 := (R u126 (R u124 (R u122 Z2985 122) 124) 126)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s24818 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4742,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1199,Z5460,Z1199,Z1199⟩,⟨(R Z2157 u58 58),Z6823,(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3568⟩,⟨⟨Z317,(R (R Z4868 u39 39) u103 103),Z317,Z317⟩,⟨Z1409,(R (R Z5561 u39 39) u103 103),Z1409,Z1409⟩,⟨(R u45 Z2386 45),(R (R Z7398 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3820⟩,⟨⟨Z556,Z5002,Z556,Z556⟩,⟨(R Z1629 u16 16),Z5676,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2705 u54 54),(R Z7500 u128 128),(R Z2705 u54 54),(R Z2705 u54 54)⟩,(R Z4228 u106 106)⟩,⟨⟨(R u20 Z992 20),Z5253,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1848,Z5803,Z1848,Z1848⟩,(R u124 (R u122 Z3081 122) 124),Z4538⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4799,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1215,(R (R Z5484 u39 39) u103 103),Z1215,Z1215⟩,⟨Z2220,Z6857,Z2220,Z2220⟩,Z3618⟩,⟨⟨Z359,(R Z4924 u90 90),Z359,Z359⟩,⟨(R u124 Z1446 124),(R Z5593 u90 90),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2452,(R (R Z7421 u16 16) u80 80),Z2452,Z2452⟩,Z3885⟩,⟨⟨(R u74 Z594 74),Z5028,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5709 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2796,Z7582,Z2796,Z2796⟩,(R (R Z4338 u39 39) u103 103)⟩,⟨⟨(R u20 Z1008 20),Z5276,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1869,(R (R Z6309 u16 16) u80 80),Z1869,Z1869⟩,(R (R Z3258 u125 125) u128 128),(R (R Z4592 u39 39) u103 103)⟩⟩,⟨⟨⟨Z159,(R (R Z4818 u39 39) u103 103),Z159,Z159⟩,⟨(R Z1248 u84 84),(R Z5515 u90 90),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2253,(R (R (R Z7081 u16 16) u80 80) u128 128),Z2253,Z2253⟩,Z3675⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4960,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u93 Z1490 93),(R Z5619 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2516 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z4027⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z5214 u39 39) u103 103),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1801,(R (R Z5731 u39 39) u103 103),Z1801,Z1801⟩,⟨Z2846,(R Z7684 u128 128),Z2846,Z2846⟩,(R Z4421 u90 90)⟩,⟨⟨(R (R Z1118 u6 6) u54 54),Z5299,(R (R Z1118 u6 6) u54 54),(R (R Z1118 u6 6) u54 54)⟩,⟨(R u118 Z1962 118),Z6769,(R u118 Z1962 118),(R u118 Z1962 118)⟩,Z3339,(R (R Z4633 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4841 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1376,Z5537,Z1376,Z1376⟩,⟨(R u45 Z2298 45),(R (R Z7298 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3737⟩,⟨⟨Z525,(R Z4981 u90 90),Z525,Z525⟩,⟨(R u29 Z1569 29),(R Z5646 u90 90),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2612 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4099⟩,⟨⟨Z903,(R Z5235 u90 90),Z903,Z903⟩,⟨Z1827,(R (R Z5762 u39 39) u103 103),Z1827,Z1827⟩,⟨Z3011,(R Z7747 u128 128),Z3011,Z3011⟩,Z4491⟩,⟨⟨Z1167,(R (R Z5436 u90 90) u106 106),Z1167,Z1167⟩,⟨Z2068,Z6794,Z2068,Z2068⟩,Z3463,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4750,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1203,Z5467,Z1203,Z1203⟩,⟨(R (R Z2161 u10 10) u58 58),Z6833,(R (R Z2161 u10 10) u58 58),(R (R Z2161 u10 10) u58 58)⟩,Z3574⟩,⟨⟨Z331,(R (R (R Z4876 u39 39) u103 103) u106 106),Z331,Z331⟩,⟨Z1413,(R Z5568 u106 106),Z1413,Z1413⟩,⟨(R u109 Z2409 109),(R (R Z7404 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3829⟩,⟨⟨Z561,Z5006,Z561,Z561⟩,⟨Z1637,(R (R Z5682 u39 39) u103 103),Z1637,Z1637⟩,⟨(R u113 Z2719 113),(R Z7511 u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4239⟩,⟨⟨(R u20 Z996 20),Z5259,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1854,(R (R (R Z5819 u39 39) u103 103) u106 106),Z1854,Z1854⟩,(R u124 Z3088 124),Z4551⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4803,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1219 20),(R Z5490 u106 106),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2237,Z6872,Z2237,Z2237⟩,Z3633⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (R Z4929 u39 39) u103 103),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R u29 Z1468 29),(R Z5599 u90 90),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2459 u16 16),(R (R Z7425 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3992⟩,⟨⟨(R u74 Z605 74),(R (R Z5032 u39 39) u103 103),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1731,Z5713,Z1731,Z1731⟩,⟨Z2815,(R Z7622 u128 128),Z2815,Z2815⟩,Z4350⟩,⟨⟨(R u29 Z1044 29),Z5281,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1920 u103 103),(R (R Z6321 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z3263 u125 125),Z4603⟩⟩,⟨⟨⟨Z176,Z4822,Z176,Z176⟩,⟨(R Z1253 u84 84),Z5522,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R Z2267 u60 60),(R Z7106 u128 128),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3710⟩,⟨⟨(R u65 Z447 65),Z4967,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1502 29),(R (R (R (R Z5625 u39 39) u90 90) u103 103) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2532 49),(R (R Z7445 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4034⟩,⟨⟨(R Z776 u77 77),Z5218,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1814 u103 103),(R Z5737 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2864 u54 54),Z7690,(R Z2864 u54 54),(R Z2864 u54 54)⟩,(R Z4432 u90 90)⟩,⟨⟨(R u118 Z1125 118),Z5420,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z2030,(R (R Z6780 u16 16) u80 80),Z2030,Z2030⟩,Z3385,(R (R Z4646 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4849,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1388,(R (R Z5543 u39 39) u103 103),Z1388,Z1388⟩,⟨(R u45 Z2306 45),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3759⟩,⟨⟨Z539,(R Z4985 u90 90),Z539,Z539⟩,⟨(R u93 Z1583 93),(R (R Z5655 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2616 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4194⟩,⟨⟨(R u20 Z941 20),(R (R (R Z5239 u39 39) u90 90) u103 103),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1831,(R Z5770 u106 106),Z1831,Z1831⟩,⟨Z3018,Z7757,Z3018,Z3018⟩,Z4518⟩,⟨⟨Z1173,(R Z5442 u90 90),Z1173,Z1173⟩,⟨Z2074,(R Z6805 u128 128),Z2074,Z2074⟩,Z3510,Z4691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4772,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1207 20),(R Z5474 u106 106),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2198,Z6842,Z2198,Z2198⟩,Z3589⟩,⟨⟨Z343,(R (R Z4882 u39 39) u103 103),Z343,Z343⟩,⟨(R u20 Z1418 20),Z5576,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2421 109),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3866⟩,⟨⟨Z565,(R (R Z5013 u39 39) u103 103),Z565,Z565⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5688 u106 106),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u126 (R u118 Z2769 118) 126),Z7524,(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩,Z4252⟩,⟨⟨(R u20 Z1000 20),Z5263,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1859,(R (R Z5827 u39 39) u103 103),Z1859,Z1859⟩,(R u124 Z3098 124),(R (R Z4560 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4808,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1230,Z5498,Z1230,Z1230⟩,⟨Z2241,Z7061,Z2241,Z2241⟩,Z3647⟩,⟨⟨(R u70 Z383 70),Z4952,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u29 Z1473 29),(R Z5603 u90 90),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R Z7430 u16 16) u80 80),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z4006⟩,⟨⟨(R Z616 u80 80),Z5043,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R (R Z1762 u66 66) u106 106) u114 114),Z5719,(R (R (R Z1762 u66 66) u106 106) u114 114),(R (R (R Z1762 u66 66) u106 106) u114 114)⟩,⟨Z2828,Z7643,Z2828,Z2828⟩,Z4377⟩,⟨⟨(R u93 Z1070 93),(R (R Z5287 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1946 u6 6),Z6541,(R Z1946 u6 6),(R Z1946 u6 6)⟩,Z3284,(R (R (R Z4622 u39 39) u103 103) u106 106)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z4829 u90 90),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R u93 Z1292 93),Z5526,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2277,Z7138,Z2277,Z2277⟩,Z3716⟩,⟨⟨Z513,(R (R Z4971 u39 39) u103 103),Z513,Z513⟩,⟨(R u29 Z1555 29),(R (R (R Z5631 u39 39) u90 90) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2578 49),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z4047⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5225,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1819,Z5743,Z1819,Z1819⟩,⟨(R u118 Z2870 118),(R Z7711 u128 128),(R u118 Z2870 118),(R u118 Z2870 118)⟩,(R Z4448 u90 90)⟩,⟨⟨(R u118 (R u70 Z1137 70) 118),Z5426,(R u118 (R u70 Z1137 70) 118),(R u118 (R u70 Z1137 70) 118)⟩,⟨Z2044,(R (R Z6784 u16 16) u80 80),Z2044,Z2044⟩,Z3395,(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R u78 (R u70 Z288 70) 78),Z4854,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1394,Z5550,Z1394,Z1394⟩,⟨(R u109 Z2319 109),Z7333,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3763⟩,⟨⟨Z544,Z4991,Z544,Z544⟩,⟨(R u93 Z1593 93),Z5662,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u20 Z2647 20),(R (R Z7477 u16 16) u80 80),(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z4210⟩,⟨⟨Z982,(R Z5243 u90 90),Z982,Z982⟩,⟨Z1835,(R (R (R Z5789 u39 39) u103 103) u106 106),Z1835,Z1835⟩,⟨(R u124 Z3033 124),Z7776,(R u124 Z3033 124),(R u124 Z3033 124)⟩,(R (R Z4524 u39 39) u103 103)⟩,⟨⟨Z1180,Z5448,Z1180,Z1180⟩,⟨(R Z2078 u103 103),Z6811,(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z3530,Z4719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4777 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1211,Z5480,Z1211,Z1211⟩,⟨Z2210,Z6849,Z2210,Z2210⟩,Z3614⟩,⟨⟨(R Z350 u103 103),Z4897,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1425,(R Z5589 u90 90),Z1425,Z1425⟩,⟨Z2443,(R (R Z7415 u16 16) u80 80),Z2443,Z2443⟩,Z3881⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R (R Z5021 u39 39) u103 103),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5697,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u118 (R Z2783 u114 114) 118),Z7567,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,Z4322⟩,⟨⟨(R u20 Z1004 20),(R (R Z5269 u39 39) u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1865,(R Z5839 u106 106),Z1865,Z1865⟩,Z3211,Z4568⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4814,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1237,(R Z5510 u90 90),Z1237,Z1237⟩,⟨Z2246,(R (R Z7074 u16 16) u80 80),Z2246,Z2246⟩,Z3656⟩,⟨⟨(R u70 Z392 70),Z4956,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u29 Z1477 29),(R Z5612 u90 90),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2505 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R Z4019 u39 39) u103 103)⟩,⟨⟨(R Z746 u16 16),Z5208,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1788 u39 39),(R (R (R Z5725 u39 39) u103 103) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2836 u103 103),(R Z7666 u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R (R Z4391 u39 39) u103 103)⟩,⟨⟨Z1091,(R Z5293 u106 106),Z1091,Z1091⟩,⟨(R (R Z1950 u6 6) u54 54),Z6735,(R (R Z1950 u6 6) u54 54),(R (R Z1950 u6 6) u54 54)⟩,Z3330,(R (R Z4628 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4837 u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1330 u10 10) u58 58),Z5533,(R (R Z1330 u10 10) u58 58),(R (R Z1330 u10 10) u58 58)⟩,⟨(R u124 Z2287 124),(R Z7169 u128 128),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3724⟩,⟨⟨Z519,Z4975,Z519,Z519⟩,⟨(R u29 Z1565 29),(R Z5638 u90 90),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2602 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4087⟩,⟨⟨(R u20 Z894 20),Z5229,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1823,(R Z5754 u106 106),Z1823,Z1823⟩,⟨Z2885,(R Z7740 u128 128),Z2885,Z2885⟩,(R (R Z4483 u39 39) u103 103)⟩,⟨⟨Z1155,(R Z5432 u90 90),Z1155,Z1155⟩,⟨Z2048,(R (R Z6789 u16 16) u80 80),Z2048,Z2048⟩,Z3434,(R Z4660 u106 106)⟩⟩,⟨⟨⟨Z302,(R (R Z4860 u39 39) u103 103),Z302,Z302⟩,⟨Z1401,Z5555,Z1401,Z1401⟩,⟨(R u45 Z2334 45),Z7354,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3780⟩,⟨⟨Z548,Z4996,Z548,Z548⟩,⟨Z1606,(R (R Z5672 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u124 Z2662 124),Z7489,(R u124 Z2662 124),(R u124 Z2662 124)⟩,(R (R Z4222 u39 39) u103 103)⟩,⟨⟨(R Z986 u84 84),Z5249,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1840,(R (R Z5795 u39 39) u103 103),Z1840,Z1840⟩,⟨Z3044,Z7806,Z3044,Z3044⟩,Z4532⟩,⟨⟨Z1195,(R (R Z5456 u39 39) u103 103),Z1195,Z1195⟩,⟨Z2082,Z6819,Z2082,Z2082⟩,Z3540,Z4737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4743 u39 39) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1200,Z5463,Z1200,Z1200⟩,⟨(R Z2158 u10 10),(R Z6828 u128 128),(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3569⟩,⟨⟨(R Z323 u39 39),(R Z4869 u106 106),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1410,(R (R Z5562 u39 39) u103 103),Z1410,Z1410⟩,⟨(R u45 Z2394 45),(R (R Z7399 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3823⟩,⟨⟨Z557,Z5003,Z557,Z557⟩,⟨(R Z1630 u16 16),Z5679,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7501,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z4231⟩,⟨⟨(R u20 Z993 20),Z5254,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1850,Z5806,Z1850,Z1850⟩,(R u124 (R u122 Z3082 122) 124),Z4539⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4800 u90 90),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1216,(R (R Z5487 u39 39) u103 103),Z1216,Z1216⟩,⟨Z2224,Z6861,Z2224,Z2224⟩,Z3619⟩,⟨⟨Z360,Z4926,Z360,Z360⟩,⟨(R u124 Z1449 124),(R Z5594 u90 90),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2456,(R (R (R Z7422 u16 16) u80 80) u128 128),Z2456,Z2456⟩,Z3886⟩,⟨⟨(R u74 Z595 74),(R (R (R Z5029 u39 39) u103 103) u106 106),(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1723,(R Z5710 u106 106),Z1723,Z1723⟩,⟨Z2802,Z7588,Z2802,Z2802⟩,(R (R Z4339 u39 39) u103 103)⟩,⟨⟨(R u20 Z1009 20),(R (R Z5277 u39 39) u103 103),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1870,(R (R Z6311 u16 16) u80 80),Z1870,Z1870⟩,(R (R Z3259 u125 125) u128 128),(R Z4595 u106 106)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4819 u106 106),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1250 u84 84),(R Z5516 u90 90),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2255,Z7082,Z2255,Z2255⟩,Z3677⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4962,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u93 Z1493 93),(R Z5620 u90 90),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2517 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z4028⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z5215 u106 106),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1811,(R Z5732 u106 106),Z1811,Z1811⟩,⟨Z2847,(R Z7687 u128 128),Z2847,Z2847⟩,(R Z4422 u90 90)⟩,⟨⟨(R (R Z1119 u6 6) u54 54),Z5302,(R (R Z1119 u6 6) u54 54),(R (R Z1119 u6 6) u54 54)⟩,⟨(R u70 Z1963 70),Z6771,(R u70 Z1963 70),(R u70 Z1963 70)⟩,Z3351,(R (R Z4634 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4844,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1380,Z5538,Z1380,Z1380⟩,⟨(R u45 Z2299 45),(R (R Z7300 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3738⟩,⟨⟨Z529,(R Z4982 u90 90),Z529,Z529⟩,⟨(R u93 Z1580 93),(R Z5649 u90 90),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2613 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4100⟩,⟨⟨(R (R (R Z930 u66 66) u84 84) u90 90),(R Z5236 u90 90),(R (R (R Z930 u66 66) u84 84) u90 90),(R (R (R Z930 u66 66) u84 84) u90 90)⟩,⟨Z1828,(R (R Z5763 u39 39) u103 103),Z1828,Z1828⟩,⟨Z3012,Z7748,Z3012,Z3012⟩,Z4495⟩,⟨⟨Z1169,(R Z5437 u90 90),Z1169,Z1169⟩,⟨Z2070,Z6795,Z2070,Z2070⟩,Z3464,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4769,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1204,Z5469,Z1204,Z1204⟩,⟨(R (R Z2162 u10 10) u58 58),Z6839,(R (R Z2162 u10 10) u58 58),(R (R Z2162 u10 10) u58 58)⟩,Z3575⟩,⟨⟨Z332,(R (R Z4877 u39 39) u103 103),Z332,Z332⟩,⟨Z1414,(R Z5571 u106 106),Z1414,Z1414⟩,⟨(R u109 Z2411 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3830⟩,⟨⟨Z562,Z5007,Z562,Z562⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5683 u39 39) u103 103),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u113 Z2720 113),Z7516,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4240⟩,⟨⟨(R u20 Z997 20),(R (R Z5260 u39 39) u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1856,(R (R (R Z5822 u39 39) u103 103) u106 106),Z1856,Z1856⟩,(R u124 (R u122 Z3092 122) 124),Z4552⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4804,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1220 20),(R Z5493 u106 106),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2238,(R Z6873 u128 128),Z2238,Z2238⟩,Z3642⟩,⟨⟨(R Z378 u16 16),Z4932,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u29 Z1469 29),(R (R (R Z5600 u39 39) u90 90) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2460 u16 16),(R (R Z7426 u16 16) u80 80),(R Z2460 u16 16),(R Z2460 u16 16)⟩,Z3993⟩,⟨⟨(R u74 Z606 74),(R (R Z5035 u39 39) u103 103),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1732,Z5716,Z1732,Z1732⟩,⟨Z2818,(R Z7629 u128 128),Z2818,Z2818⟩,Z4354⟩,⟨⟨(R u29 Z1050 29),Z5284,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1924,(R (R Z6323 u16 16) u80 80),Z1924,Z1924⟩,Z3272,Z4606⟩⟩,⟨⟨⟨Z185,Z4825,Z185,Z185⟩,⟨(R u29 Z1255 29),Z5523,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u124 Z2274 124),Z7110,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3712⟩,⟨⟨(R u78 (R u74 Z486 74) 78),Z4968,(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,⟨(R u29 Z1505 29),(R (R (R Z5626 u39 39) u90 90) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2548 u54 54) u58 58),(R (R Z7446 u16 16) u80 80),(R (R Z2548 u54 54) u58 58),(R (R Z2548 u54 54) u58 58)⟩,Z4035⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5221,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1815,Z5738,Z1815,Z1815⟩,⟨(R Z2866 u54 54),Z7691,(R Z2866 u54 54),(R Z2866 u54 54)⟩,(R (R (R Z4440 u39 39) u90 90) u103 103)⟩,⟨⟨(R u118 (R u70 Z1131 70) 118),Z5422,(R u118 (R u70 Z1131 70) 118),(R u118 (R u70 Z1131 70) 118)⟩,⟨Z2041,(R (R Z6781 u16 16) u80 80),Z2041,Z2041⟩,Z3388,(R (R Z4647 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),Z4850,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1389,(R Z5544 u106 106),Z1389,Z1389⟩,⟨(R u45 Z2308 45),Z7309,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3760⟩,⟨⟨Z541,(R Z4986 u90 90),Z541,Z541⟩,⟨(R u93 Z1590 93),(R Z5656 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2617 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4203 u90 90)⟩,⟨⟨Z979,(R (R Z5240 u90 90) u106 106),Z979,Z979⟩,⟨Z1832,(R Z5773 u106 106),Z1832,Z1832⟩,⟨(R u124 Z3030 124),(R Z7758 u128 128),(R u124 Z3030 124),(R u124 Z3030 124)⟩,(R (R Z4521 u39 39) u103 103)⟩,⟨⟨Z1175,Z5443,Z1175,Z1175⟩,⟨Z2075,Z6806,Z2075,Z2075⟩,Z3524,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4773,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1208 20),Z5475,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2199,Z6846,Z2199,Z2199⟩,Z3591⟩,⟨⟨Z347,(R Z4885 u106 106),Z347,Z347⟩,⟨Z1419,Z5577,Z1419,Z1419⟩,⟨(R u109 Z2424 109),(R (R Z7411 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3868⟩,⟨⟨Z573,Z5015,Z573,Z573⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5692 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u126 (R u118 Z2774 118) 126),Z7532,(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩,Z4314⟩,⟨⟨(R u20 Z1001 20),Z5264,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1860,(R (R Z5828 u39 39) u103 103),Z1860,Z1860⟩,(R (R u124 Z3103 124) u128 128),(R Z4563 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4809,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1231,Z5499,Z1231,Z1231⟩,⟨Z2242,Z7066,Z2242,Z2242⟩,Z3649⟩,⟨⟨Z385,(R Z4953 u90 90),Z385,Z385⟩,⟨(R u29 Z1474 29),(R Z5607 u90 90),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R Z2484 u80 80) u110 110) u128 128),(R (R Z7432 u16 16) u80 80),(R (R (R Z2484 u80 80) u110 110) u128 128),(R (R (R Z2484 u80 80) u110 110) u128 128)⟩,Z4007⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5046,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1763 u66 66) u106 106) u114 114),Z5720,(R (R (R Z1763 u66 66) u106 106) u114 114),(R (R (R Z1763 u66 66) u106 106) u114 114)⟩,⟨Z2831,Z7645,Z2831,Z2831⟩,Z4378⟩,⟨⟨(R u93 Z1077 93),(R (R Z5288 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1947 u6 6) u54 54),(R Z6651 u128 128),(R (R Z1947 u6 6) u54 54),(R (R Z1947 u6 6) u54 54)⟩,Z3319,(R (R (R Z4623 u39 39) u103 103) u106 106)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R (R (R Z4830 u39 39) u90 90) u103 103),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨(R (R Z1304 u90 90) u121 121),Z5527,(R (R Z1304 u90 90) u121 121),(R (R Z1304 u90 90) u121 121)⟩,⟨(R u124 Z2278 124),Z7143,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3718⟩,⟨⟨Z515,(R Z4972 u106 106),Z515,Z515⟩,⟨(R u29 Z1556 29),(R (R Z5633 u90 90) u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2586 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z4055⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5226,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1820,Z5746,Z1820,Z1820⟩,⟨(R u118 Z2878 118),Z7733,(R u118 Z2878 118),(R u118 Z2878 118)⟩,Z4469⟩,⟨⟨(R u118 (R u70 Z1140 70) 118),Z5427,(R u118 (R u70 Z1140 70) 118),(R u118 (R u70 Z1140 70) 118)⟩,⟨Z2045,(R (R Z6785 u16 16) u80 80),Z2045,Z2045⟩,Z3397,(R Z4655 u106 106)⟩⟩,⟨⟨⟨(R u78 (R u70 Z293 70) 78),Z4855,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1395,(R (R Z5551 u39 39) u103 103),Z1395,Z1395⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z7336,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125)⟩,Z3764⟩,⟨⟨Z545,Z4993,Z545,Z545⟩,⟨(R u93 Z1594 93),(R (R Z5664 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2649 u60 60),(R (R (R Z7478 u16 16) u80 80) u128 128),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z4215⟩,⟨⟨(R Z983 u84 84),(R Z5246 u90 90),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1836,(R (R Z5790 u39 39) u103 103),Z1836,Z1836⟩,⟨(R u124 Z3034 124),(R Z7786 u128 128),(R u124 Z3034 124),(R u124 Z3034 124)⟩,(R Z4526 u106 106)⟩,⟨⟨Z1181,Z5449,Z1181,Z1181⟩,⟨(R Z2079 u103 103),Z6812,(R Z2079 u103 103),(R Z2079 u103 103)⟩,Z3531,Z4720⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u6 6) u10 10),Z4779,(R (R Z61 u6 6) u10 10),(R (R Z61 u6 6) u10 10)⟩,⟨(R u20 Z1212 20),(R (R (R Z5481 u39 39) u103 103) u106 106),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2211,Z6850,Z2211,Z2211⟩,Z3615⟩,⟨⟨(R Z351 u103 103),Z4900,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u20 Z1427 20),(R (R (R Z5590 u39 39) u90 90) u103 103),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2446,(R (R Z7416 u16 16) u80 80),Z2446,Z2446⟩,Z3882⟩,⟨⟨(R Z590 u16 16),(R Z5022 u106 106),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5701,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2787,Z7570,Z2787,Z2787⟩,Z4326⟩,⟨⟨(R u20 Z1005 20),(R Z5270 u106 106),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1866,(R Z5842 u106 106),Z1866,Z1866⟩,Z3216,Z4587⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4815,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1241,(R Z5511 u90 90),Z1241,Z1241⟩,⟨Z2247,(R (R Z7075 u16 16) u80 80),Z2247,Z2247⟩,Z3671⟩,⟨⟨(R u70 Z395 70),Z4957,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u29 Z1478 29),(R Z5616 u90 90),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u113 Z2511 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z4020 u39 39) u103 103)⟩,⟨⟨(R Z747 u16 16),(R Z5209 u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1789,(R (R Z5726 u39 39) u103 103),Z1789,Z1789⟩,⟨(R Z2837 u103 103),Z7671,(R Z2837 u103 103),(R Z2837 u103 103)⟩,(R (R Z4392 u39 39) u103 103)⟩,⟨⟨Z1095,(R Z5294 u106 106),Z1095,Z1095⟩,⟨Z1951,Z6742,Z1951,Z1951⟩,Z3333,(R (R Z4630 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4838,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R Z1333 u10 10) u58 58),(R (R Z5534 u39 39) u103 103),(R (R Z1333 u10 10) u58 58),(R (R Z1333 u10 10) u58 58)⟩,⟨(R u124 Z2288 124),(R (R Z7293 u16 16) u80 80),(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3729⟩,⟨⟨Z520,Z4978,Z520,Z520⟩,⟨(R u29 Z1566 29),(R Z5639 u90 90),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2603 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R Z4091 u39 39) u103 103)⟩,⟨⟨Z900,Z5230,Z900,Z900⟩,⟨Z1824,Z5757,Z1824,Z1824⟩,⟨(R Z2891 u128 128),Z7741,(R Z2891 u128 128),(R Z2891 u128 128)⟩,(R (R Z4484 u39 39) u103 103)⟩,⟨⟨Z1158,(R Z5433 u90 90),Z1158,Z1158⟩,⟨Z2049,(R (R Z6791 u16 16) u80 80),Z2049,Z2049⟩,Z3437,(R Z4669 u106 106)⟩⟩,⟨⟨⟨Z305,(R Z4861 u106 106),Z305,Z305⟩,⟨Z1402,Z5558,Z1402,Z1402⟩,⟨Z2382,Z7356,Z2382,Z2382⟩,Z3783⟩,⟨⟨Z550,Z4997,Z550,Z550⟩,⟨Z1624,(R Z5673 u106 106),Z1624,Z1624⟩,⟨(R u124 Z2671 124),Z7490,(R u124 Z2671 124),(R u124 Z2671 124)⟩,(R (R Z4223 u39 39) u103 103)⟩,⟨⟨Z988,(R (R Z5250 u39 39) u103 103),Z988,Z988⟩,⟨Z1841,(R Z5796 u106 106),Z1841,Z1841⟩,⟨Z3045,(R Z7807 u128 128),Z3045,Z3045⟩,Z4533⟩,⟨⟨Z1196,(R Z5457 u106 106),Z1196,Z1196⟩,⟨(R u45 Z2084 45),Z6820,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3563,(R Z4738 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4744 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1201,Z5464,Z1201,Z1201⟩,⟨(R (R Z2159 u10 10) u58 58),Z6829,(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,Z3570⟩,⟨⟨Z328,Z4872,Z328,Z328⟩,⟨Z1411,(R (R Z5565 u39 39) u103 103),Z1411,Z1411⟩,⟨(R u45 Z2395 45),(R (R Z7400 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3825⟩,⟨⟨Z559,(R (R Z5004 u39 39) u103 103),Z559,Z559⟩,⟨(R Z1631 u16 16),(R (R (R Z5680 u39 39) u103 103) u106 106),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7502,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z4235⟩,⟨⟨(R u20 Z994 20),Z5257,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1851,Z5813,Z1851,Z1851⟩,(R u124 Z3086 124),Z4540⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4801,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1217,(R Z5488 u106 106),Z1217,Z1217⟩,⟨Z2225,(R Z6862 u128 128),Z2225,Z2225⟩,Z3620⟩,⟨⟨Z363,Z4927,Z363,Z363⟩,⟨(R u124 Z1458 124),(R Z5597 u90 90),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2457 u16 16),(R (R Z7423 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3983⟩,⟨⟨Z599,(R (R Z5030 u39 39) u103 103),Z599,Z599⟩,⟨Z1729,Z5711,Z1729,Z1729⟩,⟨Z2805,Z7590,Z2805,Z2805⟩,(R (R Z4340 u39 39) u103 103)⟩,⟨⟨(R u20 Z1015 20),(R Z5278 u106 106),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u45 Z1879 45),(R (R Z6313 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R (R Z3260 u125 125) u128 128),(R Z4596 u106 106)⟩⟩,⟨⟨⟨Z163,Z4820,Z163,Z163⟩,⟨Z1251,(R Z5520 u90 90),Z1251,Z1251⟩,⟨Z2257,Z7089,Z2257,Z2257⟩,Z3707⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4965,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R Z5621 u90 90),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u121 121),(R (R (R Z7443 u16 16) u80 80) u128 128),(R (R (R u113 Z2521 113) u114 114) u121 121),(R (R (R u113 Z2521 113) u114 114) u121 121)⟩,Z4030⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5216,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R Z1812 u103 103),(R Z5733 u106 106),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2857,Z7688,Z2857,Z2857⟩,(R Z4426 u90 90)⟩,⟨⟨(R (R Z1121 u6 6) u54 54),Z5306,(R (R Z1121 u6 6) u54 54),(R (R Z1121 u6 6) u54 54)⟩,⟨(R u118 (R u70 Z1966 70) 118),Z6773,(R u118 (R u70 Z1966 70) 118),(R u118 (R u70 Z1966 70) 118)⟩,Z3359,(R (R Z4635 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u78 (R u70 Z275 70) 78),Z4845,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1381,Z5541,Z1381,Z1381⟩,⟨(R u45 Z2302 45),(R (R Z7303 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3756⟩,⟨⟨Z530,(R (R (R Z4983 u39 39) u90 90) u103 103),Z530,Z530⟩,⟨(R u93 Z1581 93),Z5653,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2614 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4107⟩,⟨⟨(R (R (R (R Z933 u66 66) u84 84) u90 90) u114 114),(R Z5237 u90 90),(R (R (R (R Z933 u66 66) u84 84) u90 90) u114 114),(R (R (R (R Z933 u66 66) u84 84) u90 90) u114 114)⟩,⟨Z1829,(R (R Z5764 u39 39) u103 103),Z1829,Z1829⟩,⟨Z3016,Z7752,Z3016,Z3016⟩,Z4514⟩,⟨⟨Z1170,(R Z5438 u90 90),Z1170,Z1170⟩,⟨Z2071,Z6799,Z2071,Z2071⟩,Z3465,Z4679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4770,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1205,Z5472,Z1205,Z1205⟩,⟨Z2189,Z6840,Z2189,Z2189⟩,Z3578⟩,⟨⟨Z334,(R (R Z4878 u39 39) u103 103),Z334,Z334⟩,⟨(R u20 Z1415 20),Z5572,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2412 109),(R (R Z7407 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3854⟩,⟨⟨Z563,Z5008,Z563,Z563⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z5686 u39 39) u103 103),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u126 (R u118 Z2762 118) 126),(R Z7521 u128 128),(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩,Z4250⟩,⟨⟨(R u20 Z998 20),(R Z5261 u106 106),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1857,(R (R Z5823 u39 39) u103 103),Z1857,Z1857⟩,(R u124 (R u122 Z3093 122) 124),Z4555⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4805 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1221,Z5494,Z1221,Z1221⟩,⟨Z2239,(R (R Z7053 u16 16) u80 80),Z2239,Z2239⟩,Z3644⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z4933,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z5601 u90 90) u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2461 u16 16),(R (R Z7427 u16 16) u80 80),(R Z2461 u16 16),(R Z2461 u16 16)⟩,Z3994⟩,⟨⟨(R u74 Z607 74),(R Z5038 u106 106),(R u74 Z607 74),(R u74 Z607 74)⟩,⟨Z1735,(R (R Z5717 u39 39) u103 103),Z1735,Z1735⟩,⟨Z2820,Z7637,Z2820,Z2820⟩,Z4355⟩,⟨⟨(R u29 Z1051 29),(R (R (R Z5285 u39 39) u103 103) u106 106),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1925,Z6449,Z1925,Z1925⟩,Z3273,Z4608⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R Z4827 u90 90),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R u29 Z1260 29),(R (R Z5524 u39 39) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2275,Z7114,Z2275,Z2275⟩,Z3713⟩,⟨⟨(R (R (R u74 (R Z509 u66 66) 74) u90 90) u106 106),Z4969,(R (R (R u74 (R Z509 u66 66) 74) u90 90) u106 106),(R (R (R u74 (R Z509 u66 66) 74) u90 90) u106 106)⟩,⟨Z1553,(R (R (R Z5627 u39 39) u90 90) u103 103),Z1553,Z1553⟩,⟨Z2575,(R (R Z7447 u16 16) u80 80),Z2575,Z2575⟩,Z4036⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5223,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1817 u103 103),Z5739,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u118 Z2867 118),Z7705,(R u118 Z2867 118),(R u118 Z2867 118)⟩,(R (R Z4444 u90 90) u106 106)⟩,⟨⟨(R u70 Z1133 70),(R (R Z5423 u39 39) u103 103),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2042,(R (R Z6782 u16 16) u80 80),Z2042,Z2042⟩,Z3390,(R (R Z4648 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z4851 u39 39) u103 103),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1390,Z5545,Z1390,Z1390⟩,⟨(R u45 Z2312 45),Z7310,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3761⟩,⟨⟨Z542,(R Z4987 u90 90),Z542,Z542⟩,⟨(R u93 Z1591 93),Z5657,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2626,(R (R Z7472 u16 16) u80 80),Z2626,Z2626⟩,(R Z4204 u90 90)⟩,⟨⟨Z980,(R Z5241 u90 90),Z980,Z980⟩,⟨Z1833,Z5775,Z1833,Z1833⟩,⟨(R u124 Z3031 124),Z7769,(R u124 Z3031 124),(R u124 Z3031 124)⟩,(R (R Z4522 u39 39) u103 103)⟩,⟨⟨Z1177,Z5445,Z1177,Z1177⟩,⟨Z2076,Z6807,Z2076,Z2076⟩,Z3527,Z4707⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4775,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1209,Z5476,Z1209,Z1209⟩,⟨Z2205,(R Z6847 u128 128),Z2205,Z2205⟩,Z3596⟩,⟨⟨(R Z348 u103 103),(R Z4888 u106 106),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u20 Z1421 20),Z5580,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R Z2433 u103 103),(R (R Z7412 u16 16) u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3875⟩,⟨⟨Z574,Z5017,Z574,Z574⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5693,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u126 (R u118 Z2775 118) 126),(R Z7551 u128 128),(R u126 (R u118 Z2775 118) 126),(R u126 (R u118 Z2775 118) 126)⟩,(R Z4318 u90 90)⟩,⟨⟨(R u20 Z1002 20),Z5267,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1863,(R (R Z5831 u39 39) u103 103),Z1863,Z1863⟩,(R u45 (R u29 Z3121 29) 45),(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4812,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1235,Z5502,Z1235,Z1235⟩,⟨Z2243,(R (R Z7069 u16 16) u80 80),Z2243,Z2243⟩,Z3651⟩,⟨⟨Z389,Z4954,Z389,Z389⟩,⟨(R u29 Z1475 29),(R (R (R Z5609 u39 39) u90 90) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z7433 u16 16) u80 80) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128)⟩,Z4016⟩,⟨⟨Z724,Z5047,Z724,Z724⟩,⟨Z1765,Z5721,Z1765,Z1765⟩,⟨(R Z2834 u103 103),Z7653,(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z4384⟩,⟨⟨(R u93 Z1082 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1948 u6 6) u54 54),(R (R Z6733 u16 16) u80 80),(R (R Z1948 u6 6) u54 54),(R (R Z1948 u6 6) u54 54)⟩,Z3320,(R (R (R Z4624 u39 39) u103 103) u106 106)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),(R (R Z4831 u90 90) u106 106),(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,⟨(R Z1328 u10 10),Z5531,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u124 Z2285 124),(R Z7151 u128 128),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3719⟩,⟨⟨Z517,Z4973,Z517,Z517⟩,⟨(R u29 Z1557 29),(R (R Z5634 u90 90) u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2587 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4063⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5227 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1821,Z5749,Z1821,Z1821⟩,⟨(R u118 Z2879 118),Z7734,(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z4470⟩,⟨⟨Z1148,Z5430,Z1148,Z1148⟩,⟨Z2046,(R (R Z6786 u16 16) u80 80),Z2046,Z2046⟩,Z3432,(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z4858,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨Z1396,(R Z5552 u106 106),Z1396,Z1396⟩,⟨(R u45 Z2330 45),(R Z7342 u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3767⟩,⟨⟨Z546,(R (R Z4994 u39 39) u103 103),Z546,Z546⟩,⟨(R u93 Z1595 93),Z5666,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u124 Z2659 124),(R (R Z7484 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z4216⟩,⟨⟨(R Z984 u84 84),Z5247,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1837,(R (R Z5791 u39 39) u103 103),Z1837,Z1837⟩,⟨(R u124 Z3035 124),Z7797,(R u124 Z3035 124),(R u124 Z3035 124)⟩,(R Z4527 u106 106)⟩,⟨⟨Z1184,Z5453,Z1184,Z1184⟩,⟨(R Z2080 u103 103),(R Z6817 u128 128),(R Z2080 u103 103),(R Z2080 u103 103)⟩,Z3533,Z4734⟩⟩⟩,⟨⟨⟨⟨Z88,Z4780,Z88,Z88⟩,⟨(R u20 Z1213 20),(R (R Z5482 u39 39) u103 103),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2212,(R Z6855 u128 128),Z2212,Z2212⟩,Z3616⟩,⟨⟨(R Z352 u103 103),Z4922,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u20 Z1430 20),(R (R Z5591 u90 90) u106 106),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2447,(R (R Z7417 u16 16) u80 80),Z2447,Z2447⟩,Z3883⟩,⟨⟨(R (R Z591 u10 10) u16 16),Z5023,(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5704,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2789,Z7572,Z2789,Z2789⟩,Z4327⟩,⟨⟨(R u20 Z1006 20),Z5271,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1867,(R Z5849 u106 106),Z1867,Z1867⟩,Z3234,Z4588⟩⟩,⟨⟨⟨Z141,Z4816,Z141,Z141⟩,⟨Z1242,(R Z5512 u90 90),Z1242,Z1242⟩,⟨Z2249,(R (R Z7078 u16 16) u80 80),Z2249,Z2249⟩,Z3672⟩,⟨⟨Z398,(R (R Z4958 u39 39) u103 103),Z398,Z398⟩,⟨(R u29 Z1483 29),(R (R (R Z5617 u39 39) u90 90) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2513 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z4023 u106 106)⟩,⟨⟨(R Z748 u16 16),Z5211,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1799,(R (R Z5727 u39 39) u103 103),Z1799,Z1799⟩,⟨(R Z2838 u103 103),(R Z7672 u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z4406⟩,⟨⟨Z1096,(R Z5297 u106 106),Z1096,Z1096⟩,⟨(R u70 Z1954 70),(R (R Z6764 u16 16) u80 80),(R u70 Z1954 70),(R u70 Z1954 70)⟩,Z3335,(R (R Z4631 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z4839,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1362,(R Z5535 u106 106),Z1362,Z1362⟩,⟨(R Z2290 u106 106),(R (R Z7295 u16 16) u80 80),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3733⟩,⟨⟨Z522,(R Z4979 u90 90),Z522,Z522⟩,⟨(R u29 Z1567 29),(R Z5642 u90 90),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2604 113),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z4095 u106 106)⟩,⟨⟨Z901,Z5231,Z901,Z901⟩,⟨Z1825,Z5760,Z1825,Z1825⟩,⟨(R u49 Z2913 49),Z7742,(R u49 Z2913 49),(R u49 Z2913 49)⟩,(R Z4487 u106 106)⟩,⟨⟨Z1161,(R Z5434 u90 90),Z1161,Z1161⟩,⟨Z2050,(R (R (R Z6792 u16 16) u80 80) u128 128),Z2050,Z2050⟩,Z3460,(R Z4671 u106 106)⟩⟩,⟨⟨⟨Z308,Z4864,Z308,Z308⟩,⟨Z1407,(R (R (R Z5559 u39 39) u103 103) u106 106),Z1407,Z1407⟩,⟨(R u45 Z2383 45),Z7371,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3799⟩,⟨⟨Z551,Z4998,Z551,Z551⟩,⟨(R Z1627 u16 16),Z5674,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2677 u84 84) u114 114),Z7494,(R (R Z2677 u84 84) u114 114),(R (R Z2677 u84 84) u114 114)⟩,(R (R Z4224 u39 39) u103 103)⟩,⟨⟨(R u20 Z990 20),(R Z5251 u106 106),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1846,(R Z5798 u106 106),Z1846,Z1846⟩,(R Z3051 u121 121),Z4534⟩,⟨⟨Z1197,Z5458,Z1197,Z1197⟩,⟨(R u109 Z2122 109),Z6821,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3564,Z4740⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4747,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1202 20),(R (R Z5465 u39 39) u103 103),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R (R Z2160 u10 10) u58 58),Z6831,(R (R Z2160 u10 10) u58 58),(R (R Z2160 u10 10) u58 58)⟩,Z3572⟩,⟨⟨Z329,Z4875,Z329,Z329⟩,⟨Z1412,(R Z5566 u106 106),Z1412,Z1412⟩,⟨(R u45 Z2398 45),(R (R Z7403 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3826⟩,⟨⟨Z560,(R Z5005 u106 106),Z560,Z560⟩,⟨(R Z1632 u16 16),(R (R Z5681 u39 39) u103 103),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7506,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,Z4238⟩,⟨⟨(R u20 Z995 20),Z5258,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1853,(R (R (R Z5817 u39 39) u103 103) u106 106),Z1853,Z1853⟩,(R u124 Z3087 124),Z4550⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4802,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1218 20),(R Z5489 u106 106),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2235,Z6863,Z2235,Z2235⟩,Z3632⟩,⟨⟨Z372,Z4928,Z372,Z372⟩,⟨(R (R Z1460 u84 84) u90 90),(R Z5598 u90 90),(R (R Z1460 u84 84) u90 90),(R (R Z1460 u84 84) u90 90)⟩,⟨(R Z2458 u16 16),(R (R Z7424 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3990⟩,⟨⟨Z600,(R (R Z5031 u39 39) u103 103),Z600,Z600⟩,⟨Z1730,Z5712,Z1730,Z1730⟩,⟨(R Z2810 u39 39),Z7605,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z4347⟩,⟨⟨Z1042,Z5279,Z1042,Z1042⟩,⟨(R u45 Z1880 45),(R (R Z6315 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R (R Z3261 u125 125) u128 128),Z4599⟩⟩,⟨⟨⟨Z172,Z4821,Z172,Z172⟩,⟨(R Z1252 u84 84),Z5521,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2260,Z7101,Z2260,Z2260⟩,Z3708⟩,⟨⟨(R u65 Z446 65),(R Z4966 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1501 29),(R Z5624 u90 90),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2526 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z4031⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5217,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R Z1813 u103 103),(R Z5734 u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2858,Z7689,Z2858,Z2858⟩,(R Z4427 u90 90)⟩,⟨⟨(R u70 Z1124 70),Z5309,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u118 (R u70 Z1969 70) 118),(R (R Z6779 u16 16) u80 80),(R u118 (R u70 Z1969 70) 118),(R u118 (R u70 Z1969 70) 118)⟩,Z3384,(R (R Z4636 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4848,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1383,Z5542,Z1383,Z1383⟩,⟨(R u45 Z2303 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3758⟩,⟨⟨Z531,(R (R Z4984 u90 90) u106 106),Z531,Z531⟩,⟨(R u93 Z1582 93),Z5654,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2615 113),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4119⟩,⟨⟨Z936,(R Z5238 u90 90),Z936,Z936⟩,⟨Z1830,(R (R Z5767 u39 39) u103 103),Z1830,Z1830⟩,⟨Z3017,(R Z7753 u128 128),Z3017,Z3017⟩,Z4515⟩,⟨⟨Z1172,(R Z5439 u90 90),Z1172,Z1172⟩,⟨Z2073,Z6800,Z2073,Z2073⟩,Z3467,Z4680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4771 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1206 20),(R (R Z5473 u39 39) u103 103),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2197,Z6841,Z2197,Z2197⟩,Z3579⟩,⟨⟨Z340,(R (R Z4879 u39 39) u103 103),Z340,Z340⟩,⟨Z1416,Z5573,Z1416,Z1416⟩,⟨(R u109 Z2420 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3861⟩,⟨⟨Z564,Z5011,Z564,Z564⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5687 u106 106),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u126 (R u118 Z2768 118) 126),Z7522,(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩,Z4251⟩,⟨⟨(R u20 Z999 20),Z5262,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1858,(R (R Z5824 u39 39) u103 103),Z1858,Z1858⟩,(R u124 (R u122 Z3094 122) 124),(R (R Z4559 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4806 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1229,Z5495,Z1229,Z1229⟩,⟨Z2240,Z7059,Z2240,Z2240⟩,Z3645⟩,⟨⟨(R u70 Z382 70),Z4936,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u29 Z1471 29),(R Z5602 u90 90),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2466,(R (R Z7428 u16 16) u80 80),Z2466,Z2466⟩,(R Z4000 u90 90)⟩,⟨⟨Z611,(R Z5041 u106 106),Z611,Z611⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z5718 u106 106),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨Z2822,(R Z7642 u128 128),Z2822,Z2822⟩,Z4366⟩,⟨⟨Z1065,(R (R Z5286 u39 39) u103 103),Z1065,Z1065⟩,⟨(R Z1945 u54 54),Z6451,(R Z1945 u54 54),(R Z1945 u54 54)⟩,Z3274,Z4619⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4828 u90 90),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u29 Z1261 29),(R Z5525 u106 106),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u124 Z2276 124),(R Z7117 u128 128),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3715⟩,⟨⟨Z512,Z4970,Z512,Z512⟩,⟨(R u29 Z1554 29),(R (R (R Z5628 u39 39) u90 90) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2576 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4046⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5224,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1818,Z5742,Z1818,Z1818⟩,⟨(R u118 Z2869 118),Z7706,(R u118 Z2869 118),(R u118 Z2869 118)⟩,(R Z4447 u90 90)⟩,⟨⟨(R u118 Z1134 118),Z5425,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2043,(R (R Z6783 u16 16) u80 80),Z2043,Z2043⟩,Z3394,(R Z4651 u106 106)⟩⟩,⟨⟨⟨(R u78 (R u70 Z287 70) 78),(R Z4852 u106 106),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1393,Z5547,Z1393,Z1393⟩,⟨(R u109 Z2318 109),(R Z7331 u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3762⟩,⟨⟨Z543,(R Z4990 u90 90),Z543,Z543⟩,⟨(R u93 Z1592 93),Z5658,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2628,(R (R (R Z7473 u16 16) u80 80) u128 128),Z2628,Z2628⟩,Z4207⟩,⟨⟨Z981,(R Z5242 u90 90),Z981,Z981⟩,⟨Z1834,Z5785,Z1834,Z1834⟩,⟨(R u124 Z3032 124),Z7770,(R u124 Z3032 124),(R u124 Z3032 124)⟩,(R (R Z4523 u39 39) u103 103)⟩,⟨⟨Z1179,(R (R Z5446 u39 39) u103 103),Z1179,Z1179⟩,⟨(R Z2077 u103 103),Z6810,(R Z2077 u103 103),(R Z2077 u103 103)⟩,Z3528,Z4718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4776 u39 39) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1210,Z5477,Z1210,Z1210⟩,⟨Z2209,Z6848,Z2209,Z2209⟩,Z3613⟩,⟨⟨(R Z349 u103 103),Z4894,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u20 Z1424 20),Z5583,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2435,(R (R Z7413 u16 16) u80 80),Z2435,Z2435⟩,Z3880⟩,⟨⟨Z575,Z5020,Z575,Z575⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5694,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u126 (R u118 Z2780 118) 126),(R Z7556 u128 128),(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩,(R Z4319 u90 90)⟩,⟨⟨(R u20 Z1003 20),Z5268,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1864,(R (R Z5834 u39 39) u103 103),Z1864,Z1864⟩,(R u45 (R u29 Z3125 29) 45),Z4567⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4813 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1236,Z5505,Z1236,Z1236⟩,⟨Z2244,(R (R Z7070 u16 16) u80 80),Z2244,Z2244⟩,Z3654⟩,⟨⟨(R u70 Z391 70),Z4955,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u29 Z1476 29),(R Z5611 u90 90),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R (R Z2487 u80 80) u110 110) u128 128),(R (R Z7434 u16 16) u80 80),(R (R (R Z2487 u80 80) u110 110) u128 128),(R (R (R Z2487 u80 80) u110 110) u128 128)⟩,(R (R Z4018 u39 39) u103 103)⟩,⟨⟨(R Z745 u16 16),Z5053,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1787 u39 39),Z5724,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2835,Z7660,Z2835,Z2835⟩,(R (R Z4390 u39 39) u103 103)⟩,⟨⟨(R u93 Z1083 93),(R Z5292 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1949 u6 6) u54 54),Z6734,(R (R Z1949 u6 6) u54 54),(R (R Z1949 u6 6) u54 54)⟩,Z3325,(R (R Z4627 u39 39) u103 103)⟩⟩,⟨⟨⟨Z194,(R Z4834 u90 90),Z194,Z194⟩,⟨(R Z1329 u58 58),Z5532,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z2286,Z7156,Z2286,Z2286⟩,Z3722⟩,⟨⟨Z518,Z4974,Z518,Z518⟩,⟨(R u29 Z1564 29),(R (R Z5637 u90 90) u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2591 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4065⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5228 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1822,(R (R Z5753 u39 39) u103 103),Z1822,Z1822⟩,⟨(R u118 Z2882 118),Z7735,(R u118 Z2882 118),(R u118 Z2882 118)⟩,Z4476⟩,⟨⟨Z1154,(R Z5431 u90 90),Z1154,Z1154⟩,⟨Z2047,(R (R Z6787 u16 16) u80 80),Z2047,Z2047⟩,Z3433,(R Z4659 u106 106)⟩⟩,⟨⟨⟨Z300,Z4859,Z300,Z300⟩,⟨Z1400,Z5553,Z1400,Z1400⟩,⟨(R u45 Z2331 45),Z7345,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3773⟩,⟨⟨Z547,(R Z4995 u106 106),Z547,Z547⟩,⟨Z1604,Z5671,Z1604,Z1604⟩,⟨Z2660,(R (R (R Z7485 u16 16) u80 80) u128 128),Z2660,Z2660⟩,Z4219⟩,⟨⟨(R Z985 u84 84),Z5248,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1838,(R (R Z5792 u39 39) u103 103),Z1838,Z1838⟩,⟨Z3043,(R Z7802 u128 128),Z3043,Z3043⟩,Z4531⟩,⟨⟨Z1190,Z5455,Z1190,Z1190⟩,⟨(R Z2081 u103 103),Z6818,(R Z2081 u103 103),(R Z2081 u103 103)⟩,Z3536,Z4736⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4783,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1214 20),(R (R Z5483 u39 39) u103 103),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2217,Z6856,Z2217,Z2217⟩,Z3617⟩,⟨⟨Z353,Z4923,Z353,Z353⟩,⟨Z1445,(R Z5592 u90 90),Z1445,Z1445⟩,⟨Z2449,(R (R Z7419 u16 16) u80 80),Z2449,Z2449⟩,Z3884⟩,⟨⟨(R u74 Z593 74),Z5025,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5708,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2792,(R Z7577 u128 128),Z2792,Z2792⟩,Z4332⟩,⟨⟨(R u20 Z1007 20),Z5273,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1868,Z5859,Z1868,Z1868⟩,Z3235,(R (R Z4591 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4817,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1247,(R (R (R Z5513 u39 39) u90 90) u103 103),Z1247,Z1247⟩,⟨Z2251,(R (R Z7080 u16 16) u80 80),Z2251,Z2251⟩,Z3674⟩,⟨⟨(R Z404 u80 80),(R Z4959 u106 106),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z5618 u90 90) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2514 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z4024 u106 106)⟩,⟨⟨Z750,Z5213,Z750,Z750⟩,⟨Z1800,(R (R Z5728 u39 39) u103 103),Z1800,Z1800⟩,⟨Z2840,(R Z7677 u128 128),Z2840,Z2840⟩,Z4418⟩,⟨⟨(R Z1117 u54 54),Z5298,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R u118 (R u70 Z1960 70) 118),Z6766,(R u118 (R u70 Z1960 70) 118),(R u118 (R u70 Z1960 70) 118)⟩,Z3337,(R (R Z4632 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4840,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1370,Z5536,Z1370,Z1370⟩,⟨(R u45 Z2297 45),(R (R Z7296 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3735⟩,⟨⟨Z524,(R Z4980 u90 90),Z524,Z524⟩,⟨(R u29 Z1568 29),(R Z5643 u90 90),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2605 113),(R (R Z7461 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z4096 u106 106)⟩,⟨⟨Z902,Z5234,Z902,Z902⟩,⟨Z1826,(R (R (R Z5761 u39 39) u103 103) u106 106),Z1826,Z1826⟩,⟨Z2999,Z7746,Z2999,Z2999⟩,(R Z4488 u106 106)⟩,⟨⟨Z1164,(R (R (R Z5435 u39 39) u90 90) u103 103),Z1164,Z1164⟩,⟨Z2067,Z6793,Z2067,Z2067⟩,Z3462,(R Z4672 u106 106)⟩⟩,⟨⟨⟨Z314,Z4867,Z314,Z314⟩,⟨Z1408,(R (R Z5560 u39 39) u103 103),Z1408,Z1408⟩,⟨(R u45 Z2385 45),(R Z7382 u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3803⟩,⟨⟨Z555,Z5001,Z555,Z555⟩,⟨Z1628,Z5675,Z1628,Z1628⟩,⟨(R u49 Z2693 49),Z7495,(R u49 Z2693 49),(R u49 Z2693 49)⟩,(R Z4227 u106 106)⟩,⟨⟨(R u20 Z991 20),Z5252,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1847,(R Z5801 u106 106),Z1847,Z1847⟩,(R u124 (R u122 Z3080 122) 124),Z4535⟩,⟨⟨Z1198,Z5459,Z1198,Z1198⟩,⟨(R (R Z2133 u106 106) u121 121),Z6822,(R (R Z2133 u106 106) u121 121),(R (R Z2133 u106 106) u121 121)⟩,Z3566,Z4741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24818 ok24818)
