import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s40444 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 135249997512726) (lf 57349)) (node (lf 14563877015) (lf 900827138327379996) (lf 14563877015) (lf 14563877015)) (node (lf 4094074909) (lf 8855247886883911794712) (lf 4094074909) (lf 4094074909)) (node (lf 794719) (lf 1130511268542185492) (lf 794719) (lf 794719))) (node (node (lf 13355901063) (lf 3440955) (lf 118761215164496) (lf 13355901063)) (node (lf 30239321546759) (lf 1008913530458210348) (lf 30239321546759) (lf 30239321546759)) (node (lf 12027736550504384708614) (lf 8855401011470265925660) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241445) (lf 1130512369261789222) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603750407) (lf 3342697) (lf 1044953872617767000) (lf 25840603750407)) (node (lf 11142112669538808283150) (lf 1080973869248479299) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15906414733) (lf 1080987063388209192) (lf 15906414733) (lf 15906414733)) (node (lf 1080994218402152620) (lf 8559955857719852957704) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3556974613) (lf 963849490866397200) (lf 3556974613) (lf 3556974613)) (node (lf 16443154581) (lf 8264952072126085890064) (lf 16443154581) (lf 16443154581)) (node (lf 65426915254343) (lf 8855337975369133785142) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986896983) (lf 7231862344203410636812) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 1335431) (lf 3440925) (lf 140749300744214) (lf 1335431)) (node (lf 103914386137229) (lf 810737553727979550) (lf 103914386137229) (lf 103914386137229)) (node (lf 532543) (lf 711654505716105244) (lf 532543) (lf 532543)) (node (lf 193520556818512) (lf 1130534358420930582) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 84122371432583) (lf 3162439) (lf 17181769832) (lf 84122371432583)) (node (lf 57727112241189) (lf 819754099167117364) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453641) (lf 6641611579735509680158) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 138005085290612) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938911367) (lf 3252619) (lf 1153030369411907652) (lf 96217938911367)) (node (lf 8781505959783715651750) (lf 6641512492847125954576) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130855843971214) (lf 7896071249239915102252) (lf 130855843971214) (lf 130855843971214)) (node (lf 1080995317913796782) (lf 135249057988616) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1237015) (lf 774702701744513048) (lf 1237015) (lf 1237015)) (node (lf 12282388631) (lf 8855446040869469945872) (lf 12282388631) (lf 12282388631)) (node (lf 135804653068439) (lf 138005219033115) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577798361) (lf 127552879132686) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 2483200005) (lf 3227943) (lf 107763280150566) (lf 2483200005)) (node (lf 999903581552459926) (lf 1080950779504255006) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 175926223028284) (lf 6641602571436743295004) (lf 175926223028284) (lf 175926223028284)) (node (lf 942181) (lf 16845946950) (lf 942181) (lf 942181))) (node (node (lf 11476770955) (lf 3375445) (lf 1107982276363206692) (lf 11476770955)) (node (lf 1417261) (lf 1008905279020490804) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 8855256897381701435422) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282160193960349040712) (lf 1130522267014070342) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 114908697059469) (lf 3441023) (lf 114908697059469) (lf 114908697059469)) (node (lf 1080969475564880044) (lf 6346391609265000529936) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1712273) (lf 8264961095818015064110) (lf 1712273) (lf 1712273)) (node (lf 141303419363505) (lf 140749300629512) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 100615985504407) (lf 900803493190197272) (lf 100615985504407) (lf 100615985504407)) (node (lf 1482905) (lf 7084261376612771282968) (lf 1482905) (lf 1482905)) (node (lf 6510288921) (lf 1130522262853320712) (lf 6510288921) (lf 6510288921)) (node (lf 25502318652) (lf 1153035863346249742) (lf 25502318652) (lf 25502318652)))) (node (node (node (lf 2617319431) (lf 3457327) (lf 16376004724) (lf 2617319431)) (node (lf 29140078338053) (lf 123158389325864) (lf 29140078338053) (lf 29140078338053)) (node (lf 680003) (lf 7896017197248293535772) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 16846340214) (lf 1990851) (lf 1990851))) (node (node (lf 86321394720901) (lf 3440993) (lf 1098975077242667046) (lf 86321394720901)) (node (lf 130304007577765) (lf 900827140743299136) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035209) (lf 1008901980485435432) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 140754334449752) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422724115) (lf 711647910458277904) (lf 3422724115) (lf 3422724115)) (node (lf 1482805) (lf 6420241635954756255760) (lf 1482805) (lf 1482805)) (node (lf 132506252353681) (lf 7379562419573154644020) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445818463007429755056) (lf 78074720927756) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1253401) (lf 774704900767768604) (lf 1253401) (lf 1253401)) (node (lf 1564843) (lf 7379472332187444281368) (lf 1564843) (lf 1564843)) (node (lf 1558297153620230170) (lf 16845488142) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3195139) (lf 792724803814735892) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286727) (lf 3244303) (lf 7969732112650693017622) (lf 286727)) (node (lf 14563877001) (lf 1008895937198424092) (lf 14563877001) (lf 14563877001)) (node (lf 499741) (lf 8264961083723387158552) (lf 499741) (lf 499741)) (node (lf 778271) (lf 1130531059751780372) (lf 778271) (lf 778271))) (node (node (lf 13745036271623) (lf 3350935) (lf 135253889826896) (lf 13745036271623)) (node (lf 88859811120685952419553314) (lf 810743601377476654) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 118210990497927) (lf 864777994169024542) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 1130537658029604902) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365067) (lf 3162479) (lf 140751985311832) (lf 87420906365067)) (node (lf 11142328850567594819598) (lf 1080981565829988387) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 129756332327052) (lf 7895990184446622285868) (lf 129756332327052) (lf 129756332327052)) (node (lf 62129856897071) (lf 792716006916276232) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 86321931657363) (lf 1008913528579162128) (lf 86321931657363) (lf 86321931657363)) (node (lf 1499191) (lf 7896026197850478526480) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 7896107289032050409536) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986667575) (lf 1153011673955860492) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597579) (lf 3359007) (lf 11812503588) (lf 1597579)) (node (lf 990895282651873428) (lf 864777994370547742) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228243487) (lf 7084261378811794538524) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490641) (lf 11007123492) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 110511187370117) (lf 3293511) (lf 17181818990) (lf 110511187370117)) (node (lf 1333122667058085896) (lf 864790088998453300) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 48933703852101) (lf 8264925058224903012382) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257863) (lf 1130512371275055172) (lf 15638257863) (lf 15638257863))) (node (node (lf 6420178585566483398790) (lf 3187075) (lf 8560262135479863541828) (lf 6420178585566483398790)) (node (lf 8781505959233624260750) (lf 7895891089861657165840) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 8265042159511796252716) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 1153011673687425032) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 30238650343447) (lf 783709902542848024) (lf 30238650343447) (lf 30238650343447)) (node (lf 16577388711) (lf 6420169582758764707864) (lf 16577388711) (lf 16577388711)) (node (lf 9076798002144061571222) (lf 1130485978969063432) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248985305) (lf 6125057700878335901710) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 10000343173) (lf 3375401) (lf 127554489745446) (lf 10000343173)) (node (lf 303139) (lf 98966985670696) (lf 303139) (lf 303139)) (node (lf 21475369020) (lf 8264916049926136627228) (lf 21475369020) (lf 21475369020)) (node (lf 1892581) (lf 14496235547) (lf 1892581) (lf 1892581))) (node (node (lf 15944059559947) (lf 3359063) (lf 8707745998485074772004) (lf 15944059559947)) (node (lf 59926403915789) (lf 864791194952532022) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013063) (lf 8855301933377975222302) (lf 119311039013063) (lf 119311039013063)) (node (lf 16175145191) (lf 140754334302278) (lf 16175145191) (lf 16175145191))) (node (node (lf 97316510998665) (lf 10939293736) (lf 97316510998665) (lf 97316510998665)) (node (lf 1080969475564863632) (lf 7084261372214724771856) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16175079633) (lf 8265006131814288850990) (lf 16175079633) (lf 16175079633)) (node (lf 132507057856689) (lf 8560172030501967134728) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 100615985488019) (lf 963853888912908312) (lf 100615985488019) (lf 100615985488019)) (node (lf 499755) (lf 8855148807692109463576) (lf 499755) (lf 499755)) (node (lf 15101272279) (lf 1130534357481406472) (lf 15101272279) (lf 15101272279)) (node (lf 210014640652382) (lf 91269397528596) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 4764852231) (lf 3326259) (lf 114362363281476) (lf 4764852231)) (node (lf 88255274414891845003001860) (lf 878297596391964716) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 7379517370382741323804) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1130494776941264932) (lf 1876069) (lf 1876069))) (node (node (lf 10537279629) (lf 3539297) (lf 1153035864956862502) (lf 10537279629)) (node (lf 103915460010125) (lf 963877535526600768) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560226109437932765320) (lf 900819985864507432) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742765) (lf 1130537662727225452) (lf 7315742765) (lf 7315742765))) (node (node (lf 14161191059) (lf 774708755769425936) (lf 14161191059) (lf 14161191059)) (node (lf 64324987297813) (lf 8264916043329066860560) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 7896107282434980642868) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 6051207673089068548108) (lf 16577880275) (lf 16577880275))) (node (node (lf 48929945329673) (lf 783712101566103580) (lf 48929945329673) (lf 48929945329673)) (node (lf 1466523) (lf 6641611576436974796824) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 1130522263255973902) (lf 1810587) (lf 1810587)) (node (lf 3293443) (lf 7674728321559367811092) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522833) (lf 7305658333195195957270) (lf 77978150488493595035746308)) (node (lf 1286299) (lf 1080949679992627228) (lf 1286299) (lf 1286299)) (node (lf 12685058221) (lf 8265006119719660945432) (lf 12685058221) (lf 12685058221)) (node (lf 1827031) (lf 140754333892628) (lf 1827031) (lf 1827031))) (node (node (lf 40133852274697) (lf 3473729) (lf 130856380121176) (lf 40133852274697)) (node (lf 100617059360903) (lf 900827139535339566) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 1080950779504033822) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 138001998282822) (lf 1892455) (lf 1892455))) (node (node (lf 96216999387271) (lf 3285391) (lf 1071986465498316908) (lf 96216999387271)) (node (lf 97318524477583) (lf 1080987066810892384) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027382927) (lf 7896017206044386557996) (lf 14027382927) (lf 14027382927)) (node (lf 13503521126143666995246) (lf 107761266884616) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 99516339658901) (lf 734172511369134104) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633159703) (lf 7896071233846752313360) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038389123694614) (lf 8855401031261475225664) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577650871) (lf 792716007318929422) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1089541) (lf 3490079) (lf 118758262374436) (lf 1089541)) (node (lf 10551816850382935736334) (lf 900827138461597726) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575599) (lf 8855148809891132719132) (lf 12953575599) (lf 12953575599)) (node (lf 141302345441489) (lf 1441819) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 900799099506311300) (lf 3457353) (lf 792724804888477732) (lf 900799099506311300)) (node (lf 7181033515) (lf 900818886352986164) (lf 7181033515) (lf 7181033515)) (node (lf 48933166948361) (lf 7379508364282998194206) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 1130531062973005892) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898505) (lf 3416479) (lf 1153035867104346182) (lf 44531361898505)) (node (lf 106114751783057) (lf 6420169578360718196752) (lf 106114751783057) (lf 106114751783057)) (node (lf 1513271053890756680) (lf 8855446056262632734764) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1657386792662138960) (lf 9002758780282980319240) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 47830836371475) (lf 810731500307120152) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953510069) (lf 7895909108658213191704) (lf 12953510069) (lf 12953510069)) (node (lf 1777753) (lf 1130494775062216712) (lf 1777753) (lf 1777753)) (node (lf 17248887001) (lf 7969732108252646506510) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 11074117765) (lf 3309867) (lf 17181229094) (lf 11074117765)) (node (lf 1351843) (lf 105564055535656) (lf 1351843) (lf 1351843)) (node (lf 12953559217) (lf 7084333436405832597532) (lf 12953559217) (lf 12953559217)) (node (lf 1876131) (lf 15570526312) (lf 1876131) (lf 1876131))) (node (node (lf 24740957888517) (lf 3359067) (lf 8560262117887677497380) (lf 24740957888517)) (node (lf 11068532865973856059404) (lf 900827140072210486) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595147913) (lf 8265105202209998159902) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145161) (lf 1130531063778312272) (lf 16175145161) (lf 16175145161))) (node (node (lf 792713258540826760) (lf 734170311808974864) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 92487031301390908245950482) (lf 8855148803294062952464) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16174948553) (lf 8855337970971087274030) (lf 16174948553) (lf 16174948553)) (node (lf 141303419314385) (lf 8560181037701221892104) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 118208171532423) (lf 1008913529116033048) (lf 118208171532423) (lf 118208171532423)) (node (lf 417835) (lf 900803493189976088) (lf 417835) (lf 417835)) (node (lf 14564384921) (lf 10403020812) (lf 14564384921) (lf 14564384921)) (node (lf 1720439936224313406) (lf 118757188632596) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 9597689991) (lf 3506485) (lf 135253084520516) (lf 9597689991)) (node (lf 125905692565637) (lf 864785697394393132) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907571875973) (lf 7379562406379015110684) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258149) (lf 1130534359360454692) (lf 7047258149) (lf 7047258149))) (node (node (lf 11610988677) (lf 3260771) (lf 972885283463430212) (lf 11610988677)) (node (lf 8707655931444491223180) (lf 1008913531800387648) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1486246156182241290) (lf 900825483422728232) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 13429734148749317144620) (lf 140754334679156) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1220629) (lf 819744752043212816) (lf 1220629) (lf 1220629)) (node (lf 11363716799950764670996) (lf 7084333429808762830864) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 5973254165) (lf 8855401024664405458996) (lf 5973254165) (lf 5973254165)) (node (lf 958579) (lf 107761535320076) (lf 958579) (lf 958579))) (node (node (lf 10330573011789929414664) (lf 819744752848519196) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 2056347) (lf 7895990173451506008088) (lf 2056347) (lf 2056347)) (node (lf 2056403) (lf 1130485979774369812) (lf 2056403) (lf 2056403)) (node (lf 3482023) (lf 1153055654958497812) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 1044931880640380950) (lf 1335429)) (node (lf 1286173) (lf 774708756708950046) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 8855337958876459368472) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 1130511268676403222) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 79791760605864921497911300) (lf 3178821) (lf 129757942218856) (lf 79791760605864921497911300)) (node (lf 1035923583015338118) (lf 963877534318641198) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259987013) (lf 7379472335485979164702) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 138003206242392) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745239183) (lf 3482023) (lf 140753998577782) (lf 11745239183)) (node (lf 131403519221903) (lf 5829855753602429288464) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966907023) (lf 7896026213243641315372) (lf 14966907023) (lf 14966907023)) (node (lf 132507192058031) (lf 127552476479496) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 810733705035423890) (lf 711652308504789016) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11437512780695877238806) (lf 8265042144118633463824) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610110881943) (lf 8855446071655795523656) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023669) (lf 107761669537806) (lf 2023669) (lf 2023669)))) (node (node (node (lf 4630585349) (lf 3227941) (lf 134151425392676) (lf 4630585349)) (node (lf 86441664369572064459407374) (lf 1008895937332641822) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819226783) (lf 963856087935942684) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942032) (lf 13154607172) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1006739467) (lf 3178833) (lf 1153012775078117412) (lf 1006739467)) (node (lf 15772000427) (lf 963869282075697204) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 7084369466302363254814) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 1130538759554515012) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1225023080250851336) (lf 3539325) (lf 1153040265822011472) (lf 1225023080250851336)) (node (lf 132504104607917) (lf 7379400270195359711248) (lf 132504104607917) (lf 132504104607917)) (node (lf 12396716473473078722576) (lf 8264952088618760306734) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419363561) (lf 972874285662797832) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 84023517546408279781031942) (lf 864774695835664408) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581239) (lf 6346391613663047041048) (lf 1581239) (lf 1581239)) (node (lf 53332287348809) (lf 1130512367248523272) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153056760913527000) (lf 1153011674090078222) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 13221798021) (lf 3457325) (lf 14496956504) (lf 13221798021)) (node (lf 1351717) (lf 109964249595944) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151792) (lf 8855220867485170778140) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892515) (lf 16375513115) (lf 1892515) (lf 1892515))) (node (node (lf 9731940491) (lf 3539291) (lf 1153052357497307172) (lf 9731940491)) (node (lf 95119232770189) (lf 1008906378532118582) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906181) (lf 1008900880973791272) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742763) (lf 1130533263338471512) (lf 7315742763) (lf 7315742763))) (node (node (lf 936845489248256136) (lf 734172510832263184) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12282388627) (lf 900799095143464976) (lf 12282388627) (lf 12282388627)) (node (lf 16174948497) (lf 7084369478396991160372) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464107210014928) (lf 1153035862943596552) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7896026205551489900690) (lf 734173611149213724) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548459) (lf 6420241640352802766872) (lf 1548459) (lf 1548459)) (node (lf 14564270233) (lf 140754333827084) (lf 14564270233) (lf 14564270233)) (node (lf 141303419248833) (lf 17181081620) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 10134610055) (lf 3424567) (lf 127556637229126) (lf 10134610055)) (node (lf 1026919682161262724) (lf 963864884029186092) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027736550504451858498) (lf 7896107269240841109532) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7852564517) (lf 96768163627035) (lf 7852564517) (lf 7852564517))) (node (node (lf 17043571204107) (lf 3211625) (lf 1044949474571255888) (lf 17043571204107)) (node (lf 1433647) (lf 963880284506996808) (lf 1433647) (lf 1433647)) (node (lf 14832771213) (lf 1008916274136809512) (lf 14832771213) (lf 14832771213)) (node (lf 16175177957) (lf 81372987424776) (lf 16175177957) (lf 16175177957))) (node (node (lf 1946329107) (lf 900809545336029200) (lf 1946329107) (lf 1946329107)) (node (lf 12685058197) (lf 6715425569931664982032) (lf 12685058197) (lf 12685058197)) (node (lf 1531272257321074708) (lf 8265006136212335362102) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 16443662517) (lf 127552744914956) (lf 16443662517) (lf 16443662517))) (node (node (lf 10268893333) (lf 864776894858919964) (lf 10268893333) (lf 10268893333)) (node (lf 4362575917) (lf 7084360455804573614104) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 747682760227078164) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 114359276273686) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90117) (lf 3244301) (lf 17181098006) (lf 90117)) (node (lf 10268876937) (lf 963856087935901724) (lf 10268876937) (lf 10268876937)) (node (lf 499765) (lf 7084369463003828371480) (lf 499765) (lf 499765)) (node (lf 6510338079) (lf 1130512368053829652) (lf 6510338079) (lf 6510338079))) (node (node (lf 13356032135) (lf 3473723) (lf 127557308317776) (lf 13356032135)) (node (lf 30239724199943) (lf 1080958476085461027) (lf 30239724199943) (lf 30239724199943)) (node (lf 14430052551) (lf 8855446047466539712540) (lf 14430052551) (lf 14430052551)) (node (lf 16443613413) (lf 972868789379727398) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961376916589078724614) (lf 3178861) (lf 1062968271127281752) (lf 9961376916589078724614)) (node (lf 11142328850567594852390) (lf 1080973874818842696) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15906611341) (lf 6641611587432091074604) (lf 15906611341) (lf 15906611341)) (node (lf 1957999) (lf 1153002877594271752) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465157) (lf 963877532305375248) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702859460773) (lf 8855247882485865283600) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106488855) (lf 8265105215404137693238) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986896951) (lf 7969732107153134878732) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1597575) (lf 3473693) (lf 9002983967960930648086) (lf 1597575)) (node (lf 121506572181645) (lf 810734798842003486) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309039) (lf 6346391615862070296604) (lf 4228309039) (lf 4228309039)) (node (lf 193520556769360) (lf 1130537656955863062) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 110510650499207) (lf 3211591) (lf 135255768875116) (lf 110510650499207)) (node (lf 57727112241161) (lf 878301994975412276) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745223) (lf 7084333437505344225310) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798631) (lf 138005219508342) (lf 7986798631) (lf 7986798631))) (node (node (lf 10671480967) (lf 3277175) (lf 7969930296323065118788) (lf 10671480967)) (node (lf 8781442908838841073806) (lf 6715299469142098378768) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130856783577230) (lf 8265006130714777223212) (lf 130856783577230) (lf 130856783577230)) (node (lf 1974385) (lf 17180983304) (lf 1974385) (lf 1974385))) (node (node (lf 17044108140563) (lf 774708756306296856) (lf 17044108140563) (lf 17044108140563)) (node (lf 12819292327) (lf 5829873772398985314328) (lf 12819292327) (lf 12819292327)) (node (lf 135804116066455) (lf 1130480481410842632) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023657) (lf 130851414065166) (lf 2023657) (lf 2023657)))) (node (node (node (lf 4630683653) (lf 3260711) (lf 108862791794726) (lf 4630683653)) (node (lf 999903581552459918) (lf 1080971123556745246) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 175926223028284) (lf 6715389547731715719196) (lf 175926223028284) (lf 175926223028284)) (node (lf 827459) (lf 13959299099) (lf 827459) (lf 827459))) (node (node (lf 11476787339) (lf 3391829) (lf 140749300858916) (lf 11476787339)) (node (lf 59926403964965) (lf 1008913530995081268) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502125765) (lf 7379562407478526738462) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282160193960349040680) (lf 1130531063107223622) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 97316511015049) (lf 3473791) (lf 97316511015049) (lf 97316511015049)) (node (lf 1080961229026328720) (lf 6420178585559972954128) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101206729) (lf 8855256906177794457646) (lf 15101206729) (lf 15101206729)) (node (lf 132507191877809) (lf 7305793433487435923464) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118208171548823) (lf 900827138058944536) (lf 118208171548823) (lf 118208171548823)) (node (lf 1581209) (lf 7379409281792660979736) (lf 1581209) (lf 1581209)) (node (lf 5973286937) (lf 1044920334828765192) (lf 5973286937) (lf 5973286937)) (node (lf 25502253116) (lf 82473304375316) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 4764803079) (lf 3506479) (lf 16510222454) (lf 4764803079)) (node (lf 55528894341157) (lf 131952334995496) (lf 55528894341157) (lf 55528894341157)) (node (lf 1614019) (lf 8264952078723155656732) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 2097179) (lf 1990819) (lf 1990819))) (node (node (lf 95117487743109) (lf 3473761) (lf 1107982276497424422) (lf 95117487743109)) (node (lf 103915728511117) (lf 963875879145439267) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107668906121) (lf 900818886352863272) (lf 128107668906121) (lf 128107668906121)) (node (lf 1126030764565946538) (lf 1130533264412213352) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 3422740499) (lf 878288798419763216) (lf 3422740499) (lf 3422740499)) (node (lf 29140480991253) (lf 6641602564839673528336) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 7896071253637961613364) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 6051171644292049518604) (lf 7986913395) (lf 7986913395))) (node (node (lf 13745439023113) (lf 774708756574732316) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564827) (lf 7895981166252251250712) (lf 1564827) (lf 1564827)) (node (lf 1827037) (lf 1130494775464869902) (lf 1827037) (lf 1827037)) (node (lf 3219847) (lf 9002758786880050085908) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548871) (lf 3408145) (lf 8560027923010472411158) (lf 548871)) (node (lf 972861642219094152) (lf 1008892084880957468) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559221) (lf 8855256894083166552088) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 1130533258775068692) (lf 15101321431) (lf 15101321431))) (node (node (lf 22541129293831) (lf 3375425) (lf 17181573200) (lf 22541129293831)) (node (lf 88859811084653856798556166) (lf 819750800632234030) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503909063) (lf 900806791724859422) (lf 15503909063) (lf 15503909063)) (node (lf 16443547813) (lf 140754334040102) (lf 16443547813) (lf 16443547813))) (node (node (lf 96216999387275) (lf 3211631) (lf 1062977067220303976) (lf 96216999387275)) (node (lf 97318524510375) (lf 1080981569252753494) (lf 97318524510375) (lf 97318524510375)) (node (lf 129757137731724) (lf 8264925065921484406828) (lf 129757137731724) (lf 129757137731724)) (node (lf 7584210991) (lf 90169080578056) (lf 7584210991) (lf 7584210991))) (node (node (lf 99516071190675) (lf 1080943082922598416) (lf 99516071190675) (lf 99516071190675)) (node (lf 30239992635415) (lf 8264961079325340647440) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151174) (lf 8265042170506912530496) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13798700558169410289718) (lf 140749300662284) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1335443) (lf 3408159) (lf 107763145932836) (lf 1335443)) (node (lf 990895282651873420) (lf 878307491057238046) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516143) (lf 7379409283991684235292) (lf 516143) (lf 516143)) (node (lf 123709890961617) (lf 16845668388) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 110511187435657) (lf 3342663) (lf 135256305746036) (lf 110511187435657)) (node (lf 1333122667058069512) (lf 878307492533633076) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 57729796874309) (lf 8855220868584682405918) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 1130517868833275972) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187857) (lf 3219847) (lf 1153040265016705092) (lf 1187857)) (node (lf 106114751783085) (lf 8264825971336519286800) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750363153) (lf 8855337969871575646252) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722695761) (lf 792724803009429512) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47830836387863) (lf 878297595049787416) (lf 47830836387863) (lf 47830836387863)) (node (lf 16577388695) (lf 6641530511643681980440) (lf 16577388695) (lf 16577388695)) (node (lf 9076770979996205891734) (lf 9127026696) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2105589) (lf 792723703900438542) (lf 2105589) (lf 2105589)))) (node (node (node (lf 11074084997) (lf 3457321) (lf 129753513033766) (lf 11074084997)) (node (lf 319523) (lf 107214463729704) (lf 319523) (lf 319523)) (node (lf 12953575601) (lf 8855211860285916020764) (lf 12953575601) (lf 12953575601)) (node (lf 1925349) (lf 14496784472) (lf 1925349) (lf 1925349))) (node (node (lf 24740957888523) (lf 3408215) (lf 8781532974780047196196) (lf 24740957888523)) (node (lf 11068316684945203691532) (lf 864791188510081078) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107132035271) (lf 7896107270340352737310) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 972891879123910736) (lf 15638257865) (lf 15638257865))) (node (node (lf 114908697043081) (lf 100066497421366) (lf 114908697043081) (lf 114908697043081)) (node (lf 1466419) (lf 7379409277394614468624) (lf 1466419) (lf 1466419)) (node (lf 15101206673) (lf 8855301942174068244526) (lf 15101206673) (lf 15101206673)) (node (lf 141303419347153) (lf 1153029265873731592) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 118208171532435) (lf 963877532842246168) (lf 118208171532435) (lf 118208171532435)) (node (lf 516147) (lf 783709901133512728) (lf 516147) (lf 516147)) (node (lf 123709622509721) (lf 1130537656016338952) (lf 123709622509721) (lf 123709622509721)) (node (lf 210014640652350) (lf 11812372500) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 2617434119) (lf 3375413) (lf 118760409858116) (lf 2617434119)) (node (lf 88255274414894044026257412) (lf 810742501865848876) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940559313576148996) (lf 7896026204447548293148) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315726437) (lf 138000521789476) (lf 7315726437) (lf 7315726437))) (node (node (lf 11611021453) (lf 3162467) (lf 8560262118987189125158) (lf 11611021453)) (node (lf 130303739076749) (lf 1008911876090232867) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262138234951729288) (lf 963870381587218472) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584194661) (lf 140754334613612) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013723795) (lf 878296495001272336) (lf 12013723795) (lf 12013723795)) (node (lf 11363464594523139899412) (lf 8855211853688846254096) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 16309182611) (lf 8265042163909842763828) (lf 16309182611) (lf 16309182611)) (node (lf 16309182643) (lf 90169349013516) (lf 16309182643) (lf 16309182643))) (node (node (lf 1261021641035644936) (lf 878297595318222876) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 2056371) (lf 6715398552731947221016) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 1130533258372415502) (lf 1827027) (lf 1827027)) (node (lf 3326211) (lf 7674737328758622568468) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3162391) (lf 7674593214670058078230) (lf 1106053)) (node (lf 1302683) (lf 1080971123422527516) (lf 1302683) (lf 1302683)) (node (lf 12685058205) (lf 8855301930079440338968) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 10403102742) (lf 14967038111) (lf 14967038111))) (node (node (lf 40134926016521) (lf 3506497) (lf 134154915053656) (lf 40134926016521)) (node (lf 127005875364007) (lf 963865983540641827) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 6641602572536254922782) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 138002669371472) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731956871) (lf 3375473) (lf 140753327489132) (lf 9731956871)) (node (lf 131403519221927) (lf 1080987063388209219) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040845521) (lf 8264952087519248678956) (lf 16040845521) (lf 16040845521)) (node (lf 16175194347) (lf 108860778528776) (lf 16175194347) (lf 16175194347))) (node (node (lf 99516339626117) (lf 702645109250031640) (lf 99516339626117) (lf 99516339626117)) (node (lf 11437260579116744491030) (lf 8265006115321614434320) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311441748167) (lf 8855446067257749012544) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805995245751) (lf 90169483231246) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 872488965) (lf 3522847) (lf 127554355527716) (lf 872488965)) (node (lf 10551960965571011592206) (lf 963857187447529502) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575583) (lf 783712100156768284) (lf 12953575583) (lf 12953575583)) (node (lf 9445746397716005191888) (lf 1441947) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 900803497552822404) (lf 3539273) (lf 7231871364596804927524) (lf 900803497552822404)) (node (lf 90068884478223274941366282) (lf 900827139937992756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 7896017198347805163550) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 1130533261996294212) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361882121) (lf 3441021) (lf 8560262136579375169606) (lf 44531361882121)) (node (lf 132504104607919) (lf 6641530507245635469328) (lf 132504104607919) (lf 132504104607919)) (node (lf 1513271052884049936) (lf 7084360467899201519662) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 132507192107241) (lf 1153012773199069192) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 30238650327047) (lf 819744752580083736) (lf 30238650327047) (lf 30238650327047)) (node (lf 12282405017) (lf 8264843990133075312664) (lf 12282405017) (lf 12282405017)) (node (lf 6510288983) (lf 96766150270984) (lf 6510288983) (lf 6510288983)) (node (lf 2105577) (lf 8560027918612425900046) (lf 2105577) (lf 2105577)))) (node (node (node (lf 13221601413) (lf 3375405) (lf 13154779204) (lf 13221601413)) (node (lf 1368227) (lf 107215269134376) (lf 1368227) (lf 1368227)) (node (lf 17248559293) (lf 7379481341585722294300) (lf 17248559293) (lf 17248559293)) (node (lf 1925351) (lf 16846225512) (lf 1925351) (lf 1925351))) (node (node (lf 9887652990688889487364) (lf 3391835) (lf 8781695104366632828964) (lf 9887652990688889487364)) (node (lf 11068532865973856010252) (lf 963870386754863158) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119311039013061) (lf 8855401012569777553438) (lf 119311039013061) (lf 119311039013061)) (node (lf 1080992019110461640) (lf 1130534362313244752) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 936828446616682632) (lf 684626312694005776) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12282405043) (lf 783705503087001616) (lf 12282405043) (lf 12282405043)) (node (lf 14027399313) (lf 8265105211006091182126) (lf 14027399313) (lf 14027399313)) (node (lf 141303419314353) (lf 1153030365385375752) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 118209782210711) (lf 1080953530968047640) (lf 118209782210711) (lf 118209782210711)) (node (lf 11584834534455200006170) (lf 963853888912687128) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101272265) (lf 16845471756) (lf 15101272265) (lf 15101272265)) (node (lf 17248952545) (lf 127553281785876) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10134560903) (lf 3522869) (lf 17181474884) (lf 10134560903)) (node (lf 810742502000967812) (lf 878307491996762156) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15369543813) (lf 7896071240443822080028) (lf 15369543813) (lf 15369543813)) (node (lf 7852630117) (lf 1130537657895387172) (lf 7852630117) (lf 7852630117))) (node (node (lf 11611119757) (lf 3309923) (lf 140750643134532) (lf 11611119757)) (node (lf 8707709976289488486540) (lf 1080969474624847936) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14832771269) (lf 963875879145439272) (lf 14832771269) (lf 14832771269)) (node (lf 16175177963) (lf 76974940848136) (lf 16175177963) (lf 16175177963))) (node (node (lf 15944596496403) (lf 864780748316999696) (lf 15944596496403) (lf 15944596496403)) (node (lf 12148170917) (lf 7895990169053459496976) (lf 12148170917) (lf 12148170917)) (node (lf 7852466197) (lf 8855446060660679245876) (lf 7852466197) (lf 7852466197)) (node (lf 7852679221) (lf 108861046964236) (lf 7852679221) (lf 7852679221))) (node (node (lf 1261056275853262856) (lf 819740898585133084) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 9224227824150015983770) (lf 8264925054926368129048) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728667) (lf 10403086356) (lf 1728667) (lf 1728667)) (node (lf 3514795) (lf 90170020102166) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 1071953478404653078) (lf 1597573)) (node (lf 10478020865789331144716) (lf 878296495940796446) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592311) (lf 8265105198911463276568) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457315920) (lf 1130512368188047382) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 79791760605869319544422404) (lf 3195205) (lf 130857453863016) (lf 79791760605869319544422404)) (node (lf 1035927981061849222) (lf 1008901984982138926) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 7895981169550786134046) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 138004279984232) (lf 7986864231) (lf 7986864231))) (node (node (lf 96217938911371) (lf 3539313) (lf 7674737355146901635140) (lf 96217938911371)) (node (lf 131403384938639) (lf 684626310882066448) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040648847) (lf 8264961094718503436332) (lf 16040648847) (lf 16040648847)) (node (lf 16175194287) (lf 129751499767816) (lf 16175194287) (lf 16175194287))) (node (node (lf 810731505810817156) (lf 89620398538776) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512784544503480342) (lf 8855337954478412857360) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804250415303) (lf 8855446079352376918102) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249001705) (lf 108861181181966) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 135250937036836) (lf 1409392645)) (node (lf 105014031999119) (lf 1008893184392585246) (lf 105014031999119) (lf 105014031999119)) (node (lf 864796144030826654) (lf 1008892084880736284) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1153045214564909264) (lf 16845930564) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 2885787659) (lf 3211601) (lf 891809494249029668) (lf 2885787659)) (node (lf 11745452171) (lf 963877534721294388) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 7379517371482252951582) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 140754334285892) (lf 1908841) (lf 1908841))) (node (node (lf 1225023080250834952) (lf 3359103) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 132503030833297) (lf 7895909104260166680592) (lf 132503030833297) (lf 132503030833297)) (node (lf 1712329) (lf 8855247898978539700270) (lf 1712329) (lf 1712329)) (node (lf 132507192074449) (lf 1044931879700856840) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 87421443301523) (lf 878307490654584856) (lf 87421443301523) (lf 87421443301523)) (node (lf 1499289) (lf 6420178589958019465240) (lf 1499289) (lf 1499289)) (node (lf 53332287348761) (lf 936833943771676680) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056435) (lf 1153012773601722382) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1105927) (lf 3506477) (lf 15570698344) (lf 1105927)) (node (lf 29140078370853) (lf 117658683621416) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 6715425576528734748700) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 16846323828) (lf 1990891) (lf 1990891))) (node (node (lf 95118293049483) (lf 3318163) (lf 936845490657034278) (lf 95118293049483)) (node (lf 130303739125925) (lf 1080963977066709046) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502109321) (lf 810743593928343592) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960523) (lf 1130534362850115672) (lf 7449960523) (lf 7449960523))) (node (node (lf 936845489248239752) (lf 702640711203520528) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16308953267) (lf 963849490866176016) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353737) (lf 7896026217641687826484) (lf 132506252353737) (lf 132506252353737)) (node (lf 8892402629997261095088) (lf 8560262102494514708488) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7896026202252887867526) (lf 711654507528044572) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548443) (lf 6641602569237720039448) (lf 1548443) (lf 1548443)) (node (lf 1008925627905540248) (lf 1130485979371716622) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141303352131776) (lf 7231862348601457147924) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 11208351879) (lf 3473719) (lf 134153707094086) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 1008900880973791267) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027664485213765386246) (lf 8265042150715703230492) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6778560549) (lf 138000521805862) (lf 6778560549) (lf 6778560549))) (node (node (lf 17043571204103) (lf 3228009) (lf 1062963873080770640) (lf 17043571204103)) (node (lf 61026049810471) (lf 1008916274136809539) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906513037) (lf 1080973869248479272) (lf 15906513037) (lf 15906513037)) (node (lf 132507057823917) (lf 7231790284410349322248) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 15944596496389) (lf 900827137522073616) (lf 15944596496389) (lf 15944596496389)) (node (lf 16443220149) (lf 7084360451406527102992) (lf 16443220149) (lf 16443220149)) (node (lf 1531287650886631444) (lf 8855301946572114755638) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 16443547829) (lf 129751768203276) (lf 16443547829) (lf 16443547829))) (node (node (lf 119307280507029) (lf 878307490923020316) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362575901) (lf 7379508360984463310872) (lf 4362575901) (lf 4362575901)) (node (lf 1810589) (lf 1130494775867523092) (lf 1810589) (lf 1810589)) (node (lf 3293449) (lf 118757322850326) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155653) (lf 3162383) (lf 792723704437309462) (lf 155653)) (node (lf 119307280490633) (lf 963856087936163868) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094009373) (lf 7379517368183718068248) (lf 4094009373) (lf 4094009373)) (node (lf 778327) (lf 1130522263658627092) (lf 778327) (lf 778327))) (node (node (lf 7305658333200028598407) (lf 3506491) (lf 129756331606096) (lf 7305658333200028598407)) (node (lf 56628540203047) (lf 1080958479508570156) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503794375) (lf 783713199668396062) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 1130522264866586662) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961448974183116652550) (lf 3195245) (lf 1098997068146311256) (lf 9961448974183116652550)) (node (lf 11142328842320922066958) (lf 1008923970718318659) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 129757137731780) (lf 6715398563727063498796) (lf 129757137731780) (lf 129757137731780)) (node (lf 7584211051) (lf 82472499068936) (lf 7584211051) (lf 7584211051))) (node (node (lf 1946329093) (lf 1008885487810928656) (lf 1946329093) (lf 1946329093)) (node (lf 134702322458773) (lf 7084369458605781860368) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254295) (lf 8855401025763917086774) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986798679) (lf 8560027917512914272268) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1204363) (lf 3490077) (lf 9076770944255903072278) (lf 1204363)) (node (lf 846763051944411276) (lf 819744752982736926) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309023) (lf 6641539521041959993372) (lf 4228309023) (lf 4228309023)) (node (lf 123710025179345) (lf 140754333909014) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 110511187370119) (lf 3227975) (lf 17181802604) (lf 110511187370119)) (node (lf 57727112224777) (lf 864790088797028387) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166964745) (lf 7379481342685233922078) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 17181925552) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222791) (lf 3342711) (lf 8560226106682844512324) (lf 11745222791)) (node (lf 8781505959783715651726) (lf 7084234350616960499728) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130856783495310) (lf 8855301941074556616748) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856946281) (lf 792723703497785352) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 30238247673875) (lf 774702703288090648) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819292311) (lf 702645107438092312) (lf 12819292311) (lf 12819292311)) (node (lf 9076798002144061571270) (lf 1130481580922486792) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023641) (lf 135249460641806) (lf 2023641) (lf 2023641)))) (node (node (node (lf 4630814725) (lf 3309863) (lf 114360350015526) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 94568939094056) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223028284) (lf 7084324429206577840156) (lf 175926223028284) (lf 175926223028284)) (node (lf 843843) (lf 13959913552) (lf 843843) (lf 843843))) (node (node (lf 765696608578928779) (lf 3424597) (lf 7305793448880598712356) (lf 765696608578928779)) (node (lf 59926403964941) (lf 1080962877555081268) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147973) (lf 7896071241543333707806) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807456308923179341512744) (lf 1130537660177088582) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 114908697059465) (lf 3506559) (lf 114908697059465) (lf 114908697059465)) (node (lf 8855301943827497320592) (lf 6641539514444890226704) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16174948553) (lf 7379562416274619760686) (lf 16174948553) (lf 16174948553)) (node (lf 141303419347177) (lf 7674728314962298044424) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118207768879239) (lf 963853888912646168) (lf 118207768879239) (lf 118207768879239)) (node (lf 105565331554456) (lf 7895918115857467949080) (lf 105565331554456) (lf 105565331554456)) (node (lf 53332287234073) (lf 1130531058946473992) (lf 53332287234073) (lf 53332287234073)) (node (lf 208914994790460) (lf 7969669061156398088212) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 1543626759) (lf 3162419) (lf 2097328) (lf 1543626759)) (node (lf 88255274414894044227608610) (lf 131948912074792) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630403) (lf 8855247889082935050268) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 2097307) (lf 1597603) (lf 1597603))) (node (node (lf 9731940485) (lf 3490145) (lf 140749300875302) (lf 9731940485)) (node (lf 130304812916909) (lf 963875884313002048) (lf 130304812916909) (lf 130304812916909)) (node (lf 8560262142083443769540) (lf 1008905279020367912) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 1130537662458789992) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 89619861667856) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412517) (lf 7084324422609508073488) (lf 64324987412517) (lf 64324987412517)) (node (lf 712787) (lf 8265006135112823734324) (lf 712787) (lf 712787)) (node (lf 7852679219) (lf 81373255860236) (lf 7852679219) (lf 7852679219))) (node (node (lf 48929945346069) (lf 878296495806578716) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056383) (lf 8264916047727113371672) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 96767426281486) (lf 1810643) (lf 1810643)) (node (lf 3227907) (lf 1044931880506163220) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 155659) (lf 3440913) (lf 8781388851895389683734) (lf 155659)) (node (lf 237595) (lf 1008913529384468508) (lf 237595) (lf 237595)) (node (lf 12953559213) (lf 7379562404179991855128) (lf 12953559213) (lf 12953559213)) (node (lf 1843423) (lf 1130537656821645332) (lf 1843423) (lf 1843423))) (node (node (lf 40133315338247) (lf 3408193) (lf 127557845188696) (lf 40133315338247)) (node (lf 88859811120682653817520134) (lf 864786796906020910) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430036103) (lf 963857187447570462) (lf 14430036103) (lf 14430036103)) (node (lf 15369543845) (lf 138001864065092) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731956875) (lf 3244399) (lf 1071984266475061352) (lf 9731956875)) (node (lf 97318524510351) (lf 1080981565829988419) (lf 97318524510351) (lf 97318524510351)) (node (lf 129757137633420) (lf 7084360466799689891884) (lf 129757137633420) (lf 129757137633420)) (node (lf 7449960495) (lf 91268592222216) (lf 7449960495) (lf 7449960495))) (node (node (lf 99516339626131) (lf 1080953530431176720) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633258023) (lf 8855256889685120040976) (lf 65424633258023) (lf 65424633258023)) (node (lf 103366625961301253300994070) (lf 8855337980866691924032) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880279) (lf 82472901722126) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1597587) (lf 3440927) (lf 108862657576996) (lf 1597587)) (node (lf 8117414155484147122316) (lf 900806791724818462) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516127) (lf 7895918118056491204636) (lf 516127) (lf 516127)) (node (lf 141302345474265) (lf 11141341222) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 684626317392527492) (lf 3375433) (lf 17181868148) (lf 684626317392527492)) (node (lf 1400875) (lf 900818886352863267) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 6715425577628246376478) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 1130522266879852612) (lf 16577847527) (lf 16577847527))) (node (node (lf 9346855575561) (lf 3375485) (lf 7969930297422576746566) (lf 9346855575561)) (node (lf 97318524526737) (lf 8855121781696298680336) (lf 97318524526737) (lf 97318524526737)) (node (lf 62127843385361) (lf 8265105209906579554348) (lf 62127843385361) (lf 62127843385361)) (node (lf 1657386792662171752) (lf 7674593206973476683784) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 47832447000599) (lf 810731499300347928) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 7084252369413516525592) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 10402988040) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007273) (lf 7231862345302922264590) (lf 2007273) (lf 2007273)))) (node (node (node (lf 13221568645) (lf 3162411) (lf 130853024677926) (lf 13221568645)) (node (lf 352291) (lf 100066497314856) (lf 352291) (lf 352291)) (node (lf 17248559295) (lf 6641611578635998052380) (lf 17248559295) (lf 17248559295)) (node (lf 1990885) (lf 16846094424) (lf 1990885) (lf 1990885))) (node (node (lf 15944059559941) (lf 3424599) (lf 9076680879959936892964) (lf 15944059559941)) (node (lf 11068532865973856059428) (lf 878307492667850806) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455614601) (lf 8265042151815214858270) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175145189) (lf 1130522267685158992) (lf 16175145189) (lf 16175145189))) (node (node (lf 114910844559501) (lf 131954482479139) (lf 114910844559501) (lf 114910844559501)) (node (lf 3691421747) (lf 7895918111459421437968) (lf 3691421747) (lf 3691421747)) (node (lf 16174948497) (lf 7896107279136445759534) (lf 16174948497) (lf 16174948497)) (node (lf 141303419347121) (lf 7674737322161552801800) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 118209782145171) (lf 1008889885857439768) (lf 118209782145171) (lf 118209782145171)) (node (lf 516139) (lf 810731499300388888) (lf 516139) (lf 516139)) (node (lf 14564384969) (lf 1130538755527983112) (lf 14564384969) (lf 14564384969)) (node (lf 210014640521278) (lf 107762072190996) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 4764917767) (lf 3391797) (lf 127556503011396) (lf 4764917767)) (node (lf 99517413499013) (lf 810742495423397932) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369576645) (lf 8264961085922410414108) (lf 15369576645) (lf 15369576645)) (node (lf 7852597349) (lf 882795697320525860) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049477) (lf 3195235) (lf 1153049059096592422) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 1008911880586788928) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560262142083443769480) (lf 1008906378532012072) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7584194605) (lf 1130537662861443182) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161207443) (lf 783715955024183312) (lf 14161207443) (lf 14161207443)) (node (lf 11363716799950764785700) (lf 6641611572038928285712) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1089988771729391762) (lf 8855337974269622157364) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9224480056519836713138) (lf 91268860657676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573011789929414664) (lf 810733698323603484) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1400987) (lf 7084333434206809341976) (lf 1400987) (lf 1400987)) (node (lf 2056415) (lf 1130537656418992142) (lf 2056415) (lf 2056415)) (node (lf 3416479) (lf 7969930269934786052116) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 3277079) (lf 936845489583292438) (lf 1138821)) (node (lf 1269907) (lf 89620801191966) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 7896107267041817853976) (lf 12684992669) (lf 12684992669)) (node (lf 1826975) (lf 16845553686) (lf 1826975) (lf 1826975))) (node (node (lf 40134926082057) (lf 3522881) (lf 135254426697816) (lf 40134926082057)) (node (lf 819750800901554310) (lf 963865988708352046) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453701) (lf 6715389548831227346974) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986815079) (lf 118759067680795) (lf 7986815079) (lf 7986815079))) (node (node (lf 96217938927759) (lf 3408241) (lf 140753461706862) (lf 96217938927759)) (node (lf 105015240155279) (lf 1080987068958376032) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966988943) (lf 8855247897879028072492) (lf 14966988943) (lf 14966988943)) (node (lf 132507192090799) (lf 114358336749576) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6641530511650192507012) (lf 878287699444989976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11437512784544503578662) (lf 8855301925681393827856) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441748119) (lf 8265105225299742343240) (lf 119311441748119) (lf 119311441748119)) (node (lf 1112522164304265398) (lf 91268994875406) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1409359877) (lf 3178789) (lf 129753378816036) (lf 1409359877)) (node (lf 10551960982613777399830) (lf 963859941058854942) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 810733698323644444) (lf 12819292335) (lf 12819292335)) (node (lf 1013431976714764496) (lf 2056368) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 900803498022609030) (lf 3195211) (lf 7969741127546529169444) (lf 900803498022609030)) (node (lf 11745468587) (lf 963869282075574307) (lf 11745468587) (lf 11745468587)) (node (lf 57730333810761) (lf 8264952079822667284510) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781927) (lf 1130534361507938372) (lf 16577781927) (lf 16577781927))) (node (node (lf 1224988445433233416) (lf 3473789) (lf 1153040265150922822) (lf 1224988445433233416)) (node (lf 132503030849681) (lf 6715317483540607893520) (lf 132503030849681) (lf 132503030849681)) (node (lf 1513271053890756624) (lf 7379508373079091216430) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 141303419363565) (lf 882802293115224072) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 47832447049751) (lf 819738699561877528) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499317) (lf 8855139800492854706200) (lf 1499317) (lf 1499317)) (node (lf 5973401673) (lf 138000521560072) (lf 5973401673) (lf 5973401673)) (node (lf 2105561) (lf 8707601871202370748430) (lf 2105561) (lf 2105561)))) (node (node (node (lf 11074183301) (lf 3391789) (lf 13288996934) (lf 11074183301)) (node (lf 1400995) (lf 109962102112296) (lf 1400995) (lf 1400995)) (node (lf 141300197728433) (lf 7895990175650529263644) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990887) (lf 16846258284) (lf 1990887) (lf 1990887))) (node (node (lf 86321394720907) (lf 3440987) (lf 9076843009546522525732) (lf 86321394720907)) (node (lf 97318390292645) (lf 1008906378532012067) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035269) (lf 8855446048566051340318) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 1044953871208480856) (lf 1925227) (lf 1925227))) (node (node (lf 7674638247921714299016) (lf 878285499884830736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12148170899) (lf 819734300642836496) (lf 12148170899) (lf 12148170899)) (node (lf 16175079633) (lf 8855401021365870575662) (lf 16175079633) (lf 16175079633)) (node (lf 132506789224625) (lf 7969930263337716285448) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6715326495144419672198) (lf 1080947480969371672) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564861) (lf 1008889885857480728) (lf 1564861) (lf 1564861)) (node (lf 123709622395033) (lf 1130494775330652172) (lf 123709622395033) (lf 123709622395033)) (node (lf 17248952513) (lf 134150351650836) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11208302727) (lf 3359031) (lf 114362497499206) (lf 11208302727)) (node (lf 1026919682631049378) (lf 900827139401121836) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1026930679425286276) (lf 8265006121918684200988) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693637) (lf 1130538757407031332) (lf 7315693637) (lf 7315693637))) (node (node (lf 6346382602072256233604) (lf 3342691) (lf 140750777352262) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 1080971125838446656) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906513093) (lf 1008911876090232872) (lf 15906513093) (lf 15906513093)) (node (lf 132507057873069) (lf 5534662808028219293704) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1677893651) (lf 864770297789153296) (lf 1677893651) (lf 1677893651)) (node (lf 12148170901) (lf 8264925050528321617936) (lf 12148170901) (lf 12148170901)) (node (lf 7852302357) (lf 7379562420672666271798) (lf 7852302357) (lf 7852302357)) (node (lf 7852564533) (lf 114358605185036) (lf 7852564533) (lf 7852564533))) (node (node (lf 1261056275853246472) (lf 878301993364799516) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1548349) (lf 8855220865286147522584) (lf 1548349) (lf 1548349)) (node (lf 1126021967398977690) (lf 16845537300) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 3547567) (lf 11812388886) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 1098975076168925206) (lf 1138823)) (node (lf 1279055281468424212) (lf 783715955963707422) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4362592303) (lf 8855401009271242670104) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457315920) (lf 1130522263792844822) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 79791760605869320014209030) (lf 3227973) (lf 134155988795496) (lf 79791760605869320014209030)) (node (lf 8486322024707295297670) (lf 1080959579020197934) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852103) (lf 8264916051025648255006) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927751) (lf 138004548419692) (lf 7449927751) (lf 7449927751))) (node (node (lf 10671480971) (lf 3211639) (lf 7969885260326791331908) (lf 10671480971)) (node (lf 131404458745999) (lf 6346364587667236257808) (lf 131404458745999) (lf 131404458745999)) (node (lf 130856783577286) (lf 8855256905078282829868) (lf 130856783577286) (lf 130856783577286)) (node (lf 16040943791) (lf 130851011411976) (lf 16040943791) (lf 16040943791))) (node (node (lf 810733704834072708) (lf 83567380332568) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104730988573316399126) (lf 8265105194513416765456) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441649815) (lf 16845766683) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249001689) (lf 114358739402766) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 17181212708) (lf 2483134469)) (node (lf 855771350710796430) (lf 1008913529518686238) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581121) (lf 1080949679992406044) (lf 1581121) (lf 1581121)) (node (lf 1153045214430691536) (lf 13288128539) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 5033287691) (lf 3244369) (lf 972874287541846052) (lf 5033287691)) (node (lf 15772016811) (lf 1008905279020367907) (lf 15772016811) (lf 15772016811)) (node (lf 99135164195684672269221896) (lf 7896026205547059920926) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 57731273269289) (lf 1130517868967493702) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 79724190736521) (lf 3383707) (lf 79724190736521) (lf 79724190736521)) (node (lf 132504104607889) (lf 8264843985735028801552) (lf 132504104607889) (lf 132504104607889)) (node (lf 1843409) (lf 7084369475098456277038) (lf 1843409) (lf 1843409)) (node (lf 132507192074417) (lf 1098975075229401096) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118207768879251) (lf 900803493189935128) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953493657) (lf 6641539518842936737816) (lf 12953493657) (lf 12953493657)) (node (lf 48934106505241) (lf 1130517864806744072) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056427) (lf 972874286065451022) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1006706695) (lf 3359023) (lf 15839133804) (lf 1006706695)) (node (lf 24741763391493) (lf 117660831105064) (lf 24741763391493) (lf 24741763391493)) (node (lf 581699) (lf 7084360458003596869660) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 16509747227) (lf 1925315) (lf 1925315))) (node (node (lf 10537246859) (lf 3375457) (lf 972874287676063782) (lf 10537246859)) (node (lf 103915728511141) (lf 900825489529700416) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595131529) (lf 864786790262095912) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960491) (lf 1130537661385048152) (lf 7449960491) (lf 7449960491))) (node (node (lf 1204243) (lf 878287698908119056) (lf 1204243) (lf 1204243)) (node (lf 16308920467) (lf 1008885487810969616) (lf 16308920467) (lf 16308920467)) (node (lf 123709085524113) (lf 8264961099116549947444) (lf 123709085524113) (lf 123709085524113)) (node (lf 9445818464107209818288) (lf 1153040260990173192) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7896026205551489900678) (lf 878288799225069596) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056381) (lf 6715389545532692463640) (lf 2056381) (lf 2056381)) (node (lf 778323) (lf 9529679886) (lf 778323) (lf 778323)) (node (lf 3162371) (lf 8560027921910960783380) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 135253218738246) (lf 13355835527)) (node (lf 1368103) (lf 1008900885470511148) (lf 1368103) (lf 1368103)) (node (lf 12027736542807803314182) (lf 8855337961075482624028) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906709733) (lf 882796796832153638) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603766799) (lf 3260777) (lf 1071971072335528016) (lf 25840603766799)) (node (lf 61026049810447) (lf 1008916280780783688) (lf 61026049810447) (lf 61026049810447)) (node (lf 15906611397) (lf 1008923970718318632) (lf 15906611397) (lf 15906611397)) (node (lf 16175177901) (lf 7305577260705321746440) (lf 16175177901) (lf 16175177901))) (node (node (lf 29139004497941) (lf 963849490866135056) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148056213) (lf 7379508356586416799760) (lf 12148056213) (lf 12148056213)) (node (lf 1531287650483863572) (lf 7896107283534492270646) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 134706416615604) (lf 135249326424076) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10268893321) (lf 900809546141335580) (lf 10268893321) (lf 10268893321)) (node (lf 532541) (lf 7896017195049270280216) (lf 532541) (lf 532541)) (node (lf 1826911) (lf 96767426330644) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 130851950936086) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 548869) (lf 3211535) (lf 7231862349700968775702) (lf 548869)) (node (lf 14563877013) (lf 963877533110681628) (lf 14563877013) (lf 14563877013)) (node (lf 499757) (lf 7896026202248525037592) (lf 499757) (lf 499757)) (node (lf 6376054815) (lf 1044920335634071572) (lf 6376054815) (lf 6376054815))) (node (node (lf 1122313) (lf 3522875) (lf 130855843250256) (lf 1122313)) (node (lf 56628003266567) (lf 810743593928343587) (lf 56628003266567) (lf 56628003266567)) (node (lf 13490512007) (lf 810734797835272222) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 1130534359494672422) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961448981879765196806) (lf 3244397) (lf 1108004267401068632) (lf 9961448981879765196806)) (node (lf 11142328850567594852366) (lf 1008923977362178134) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120960239304844) (lf 7084333445201925619756) (lf 120960239304844) (lf 120960239304844)) (node (lf 7584211047) (lf 6124994647185017716744) (lf 7584211047) (lf 7584211047))) (node (node (lf 3557007381) (lf 1008885487811190800) (lf 3557007381) (lf 3557007381)) (node (lf 9002857884217955877012) (lf 7379517363785671557136) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426781003799) (lf 8855446061760190873654) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986798647) (lf 9076536751577721241612) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1335435) (lf 3522845) (lf 91270471270436) (lf 1335435)) (node (lf 990878240020267148) (lf 864780749256523806) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516151) (lf 6715326497336932417564) (lf 516151) (lf 516151)) (node (lf 141302345490649) (lf 11006148635) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 84122371432581) (lf 3260743) (lf 135255903092846) (lf 84122371432581)) (node (lf 1333088032240467976) (lf 864790095440904244) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 57729259986953) (lf 7895990176750040891422) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 891820483057057819) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745353871) (lf 3449251) (lf 1153035866970128452) (lf 11745353871)) (node (lf 8781505959783715618958) (lf 7379382255796850196496) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 7896107278036934131756) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 7969732104954111623176) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 47830433718291) (lf 783715955561054232) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282290327) (lf 6346382606463792283672) (lf 12282290327) (lf 12282290327)) (node (lf 8191327264458147414166) (lf 1130484879457419272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248985321) (lf 17181032462) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 9463472261) (lf 3326247) (lf 118758396592166) (lf 9463472261)) (node (lf 1335331) (lf 95668450738216) (lf 1335331) (lf 1335331)) (node (lf 21475369022) (lf 7895981168451274506268) (lf 21475369022) (lf 21475369022)) (node (lf 106994141370981130044981282) (lf 16846028880) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1155085) (lf 3539285) (lf 8560172045895129923620) (lf 1155085)) (node (lf 59927477723173) (lf 864791188308672547) (lf 59927477723173) (lf 59927477723173)) (node (lf 110514274869385) (lf 8265006123018195828766) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282128667113555558440) (lf 140750776483867) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114910844559503) (lf 3539327) (lf 114910844559503) (lf 114910844559503)) (node (lf 1080969475564880016) (lf 6715326490739862650896) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14027399313) (lf 7896071250339426730030) (lf 14027399313) (lf 14027399313)) (node (lf 132507057856721) (lf 7969876220142187741192) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118209782161559) (lf 963859940656201752) (lf 118209782161559) (lf 118209782161559)) (node (lf 516157) (lf 8264852997332330070040) (lf 516157) (lf 516157)) (node (lf 123709622509769) (lf 1130533257969762312) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986864223) (lf 90169885884436) (lf 7986864223) (lf 7986864223)))) (node (node (node (lf 2617368583) (lf 3277107) (lf 108864805060676) (lf 2617368583)) (node (lf 88255274378863047984037892) (lf 783720904101576748) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 7084369465202851627036) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 2097403) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293082253) (lf 3514795) (lf 1153030367398641702) (lf 95118293082253)) (node (lf 130304007577741) (lf 963875879145463872) (lf 130304007577741) (lf 130304007577741)) (node (lf 7969930299079227113608) (lf 864791188308672552) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7584194667) (lf 140754334580840) (lf 7584194667) (lf 7584194667))) (node (node (lf 12013707411) (lf 107212047712272) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412501) (lf 7895981161854204739600) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309215443) (lf 8855301945472603127860) (lf 16309215443) (lf 16309215443)) (node (lf 7986896947) (lf 6051198665889813790732) (lf 7986896947) (lf 7986896947))) (node (node (lf 48929945346057) (lf 783715955829489692) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466539) (lf 8855211858086892765208) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 1130511268139532302) (lf 2056413) (lf 2056413)) (node (lf 3260675) (lf 7305793440084505690132) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 286739) (lf 3457297) (lf 792724803948953622) (lf 286739)) (node (lf 253979) (lf 1080953531236483100) (lf 253979) (lf 253979)) (node (lf 12953559197) (lf 7896071238244798824472) (lf 12953559197) (lf 12953559197)) (node (lf 15101321375) (lf 1130538756333289492) (lf 15101321375) (lf 15101321375))) (node (node (lf 22541666230281) (lf 3440961) (lf 129756868477016) (lf 22541666230281)) (node (lf 88859811120685952352403462) (lf 878307492130979886) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503777927) (lf 1008893184392364062) (lf 15503777927) (lf 15503777927)) (node (lf 9003074085041038983332) (lf 108863463579718) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 87420906365063) (lf 3260783) (lf 140753059053672) (lf 87420906365063)) (node (lf 105015240155303) (lf 1080981571400237142) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040730823) (lf 7379508371979579588652) (lf 16040730823) (lf 16040730823)) (node (lf 7449927727) (lf 11812274184) (lf 7449927727) (lf 7449927727))) (node (node (lf 86321931657349) (lf 1080971122617221136) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633258007) (lf 7379562399781945344016) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215151126) (lf 8265105220901695832128) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 6051207674188580175886) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 7158066364012550996100) (lf 3473695) (lf 114360215797796) (lf 7158066364012550996100)) (node (lf 1302559) (lf 900806791725080606) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 8264852999531353325596) (lf 12953575607) (lf 12953575607)) (node (lf 141302345474257) (lf 16845684774) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 7379382255801213173892) (lf 3424585) (lf 17181884534) (lf 7379382255801213173892)) (node (lf 3154485291) (lf 900818892459933748) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 7084360459103108497438) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911047) (lf 1044942876092203076) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898509) (lf 3391869) (lf 8560226107782356140102) (lf 44531361898509)) (node (lf 132503030849709) (lf 5829873768000938803216) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192721) (lf 8855401020266358947884) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792662171728) (lf 7969741112153366380552) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 30238650327059) (lf 810737553325326360) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653868811560468630) (lf 7379400274593406222360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 16845438984) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007257) (lf 7305649321597894688782) (lf 2007257) (lf 2007257)))) (node (node (node (lf 10000375941) (lf 3244331) (lf 135251071254566) (lf 10000375941)) (node (lf 417827) (lf 107214597963816) (lf 417827) (lf 417827)) (node (lf 141300197744817) (lf 6715398554930970476572) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876163) (lf 15570108443) (lf 1876163) (lf 1876163))) (node (node (lf 24740957921293) (lf 3490135) (lf 8560181053094384680996) (lf 24740957921293)) (node (lf 11068532857727317475340) (lf 900819985864613942) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119310502125705) (lf 8855337962174994251806) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241481) (lf 1044949473161969744) (lf 15638241481) (lf 15638241481))) (node (node (lf 114910844559497) (lf 131952334995523) (lf 114910844559497) (lf 114910844559497)) (node (lf 7717969971) (lf 8264852992934283558928) (lf 7717969971) (lf 7717969971)) (node (lf 15101206729) (lf 8265042160611307880494) (lf 15101206729) (lf 15101206729)) (node (lf 132507057660081) (lf 7969885227341442498568) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 100615985488007) (lf 1008889885857701912) (lf 100615985488007) (lf 100615985488007)) (node (lf 516123) (lf 864774695634141208) (lf 516123) (lf 516123)) (node (lf 119311441666201) (lf 140754333794312) (lf 119311441666201) (lf 119311441666201)) (node (lf 210014103650366) (lf 114359142055956) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 4765048839) (lf 3424565) (lf 134153572876356) (lf 4765048839)) (node (lf 125906229502117) (lf 819749701120606252) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490495621) (lf 8855256896282189807644) (lf 13490495621) (lf 13490495621)) (node (lf 7047258181) (lf 972867689868099620) (lf 7047258181) (lf 7047258181))) (node (node (lf 10537246853) (lf 3228003) (lf 936856486444400708) (lf 10537246853)) (node (lf 8707709976289488486564) (lf 1008911876090257472) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560262142083443753096) (lf 1080963973643681832) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315693613) (lf 140754334629998) (lf 7315693613) (lf 7315693613))) (node (node (lf 7748434236364146507923) (lf 810737552788455440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716799950764785684) (lf 6715398548333900709904) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 7852466245) (lf 8265105214304626065460) (lf 7852466245) (lf 7852466245)) (node (lf 2007157) (lf 11812306956) (lf 2007157) (lf 2007157))) (node (node (lf 1261056275853262868) (lf 810737553593761820) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 2056363) (lf 7379481339386699038744) (lf 2056363) (lf 2056363)) (node (lf 1826971) (lf 1130538755930636302) (lf 1826971) (lf 1826971)) (node (lf 3449251) (lf 9003056024455457079316) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 3326231) (lf 972874286602321942) (lf 1204357)) (node (lf 1269899) (lf 107212987236382) (lf 1269899) (lf 1269899)) (node (lf 864795044384964764) (lf 8265042148516679974936) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1843297) (lf 138000521674774) (lf 1843297) (lf 1843297))) (node (node (lf 79791760533807327459983364) (lf 3547567) (lf 17181638744) (lf 79791760533807327459983364)) (node (lf 1035927981531652258) (lf 963865983540813870) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933166964805) (lf 7084324430306089467934) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274567) (lf 118759068229720) (lf 7047274567) (lf 7047274567))) (node (node (lf 10671497359) (lf 3457393) (lf 140753864360052) (lf 10671497359)) (node (lf 131404458762415) (lf 5756068777307456864272) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040730767) (lf 7084369473998944649260) (lf 16040730767) (lf 16040730767)) (node (lf 16175194343) (lf 118756383326216) (lf 16175194343) (lf 16175194343))) (node (node (lf 702645114753925252) (lf 734173610880778264) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11437512784544503578646) (lf 7896107262643771342864) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610110881991) (lf 8855401035659521736776) (lf 122610110881991) (lf 122610110881991)) (node (lf 17249001717) (lf 11812323342) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 130852890460196) (lf 2483101701)) (node (lf 10551960982613777399822) (lf 963857187447791646) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 864776894657396764) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564942040) (lf 13153894427) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 900803498022609028) (lf 3244363) (lf 8560036937906308562980) (lf 900803498022609028)) (node (lf 11611234443) (lf 963869287243235380) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852041) (lf 8855247890182446678046) (lf 48933703852041) (lf 48933703852041)) (node (lf 15503777959) (lf 1130537660042870852) (lf 15503777959) (lf 15503777959))) (node (node (lf 1225023080250851340) (lf 3506557) (lf 8560262142076933308496) (lf 1225023080250851340)) (node (lf 106114751766673) (lf 7084252365015470014480) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396716473473078722576) (lf 7896017207143898185774) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507192107185) (lf 936845488643768328) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84023517546404981246148614) (lf 864780748853870616) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953510041) (lf 711652306692849688) (lf 12953510041) (lf 12953510041)) (node (lf 5973401625) (lf 1130511267736879112) (lf 5973401625) (lf 5973401625)) (node (lf 1908953) (lf 9076536752677232869390) (lf 1908953) (lf 1908953)))) (node (node (node (lf 13221666949) (lf 3440941) (lf 13960085584) (lf 13221666949)) (node (lf 1466531) (lf 109955995164712) (lf 1466531) (lf 1466531)) (node (lf 17248559281) (lf 8264925057125391384604) (lf 17248559281) (lf 17248559281)) (node (lf 1892547) (lf 16846274670) (lf 1892547) (lf 1892547))) (node (node (lf 95117487743115) (lf 3490139) (lf 1153049058962374692) (lf 95117487743115)) (node (lf 97318390292621) (lf 1008906383028650038) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455598217) (lf 963864884028997672) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 1130531064315183192) (lf 7449976939) (lf 7449976939))) (node (node (lf 936845489248256140) (lf 702640709056036880) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 16308936883) (lf 864770297587630096) (lf 16308936883) (lf 16308936883)) (node (lf 15101206673) (lf 8855446057362144362542) (lf 15101206673) (lf 15101206673)) (node (lf 141303419117745) (lf 8560226073697495678984) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7895918115861830975622) (lf 1080971123154092056) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548467) (lf 1080947480969150488) (lf 1548467) (lf 1548467)) (node (lf 15101272217) (lf 96767426265100) (lf 15101272217) (lf 15101272217)) (node (lf 17248821441) (lf 135249863294996) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355786375) (lf 3408183) (lf 118760544075846) (lf 13355786375)) (node (lf 1026915284114751620) (lf 963864889196724268) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 8855301932278463594524) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 140754334023716) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 3178857) (lf 972891880533196880) (lf 1171471)) (node (lf 8707709976289488437388) (lf 963880277192015939) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027366541) (lf 963880277192015912) (lf 14027366541) (lf 14027366541)) (node (lf 15906726061) (lf 78074452492296) (lf 15906726061) (lf 15906726061))) (node (node (lf 29139004465171) (lf 878307490117713936) (lf 29139004465171) (lf 29139004465171)) (node (lf 12685058213) (lf 8855220860888101011472) (lf 12685058213) (lf 12685058213)) (node (lf 1531287650886631492) (lf 7896071254737473241142) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 958517) (lf 118756651761676) (lf 958517) (lf 958517))) (node (node (lf 84122774184073) (lf 864780749122306076) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575925) (lf 6715425574329711493144) (lf 4362575925) (lf 4362575925)) (node (lf 1843421) (lf 738675560972320788) (lf 1843421) (lf 1843421)) (node (lf 3178761) (lf 108861718052886) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 1107982275423682582) (lf 1204359)) (node (lf 1279055281468424204) (lf 878297595452440606) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4362592287) (lf 8855446045267516456984) (lf 4362592287) (lf 4362592287)) (node (lf 193520556818520) (lf 1130533258909286422) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 79791760605869320014209028) (lf 3293509) (lf 135255500439656) (lf 79791760605869320014209028)) (node (lf 22542605918217) (lf 1080971124630487086) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874311) (lf 8855211861385427648542) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 138004682637422) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745222795) (lf 3228023) (lf 8560181070686570725444) (lf 11745222795)) (node (lf 7010555477762724118670) (lf 6420151563962208682000) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122059750949006) (lf 7379562415175108132908) (lf 122059750949006) (lf 122059750949006)) (node (lf 16040911023) (lf 134149546344456) (lf 16040911023) (lf 16040911023))) (node (node (lf 810733705035423876) (lf 107212584583192) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12282388647) (lf 8855401004873196158992) (lf 12282388647) (lf 12282388647)) (node (lf 118211661586583) (lf 138004682096667) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105591) (lf 118756785979406) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 11812519974) (lf 4630618117)) (node (lf 999886538786652302) (lf 1080953531370700830) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 175926223028284) (lf 6420241642551826022428) (lf 175926223028284) (lf 175926223028284)) (node (lf 843877) (lf 13288824902) (lf 843877) (lf 843877))) (node (node (lf 9597722763) (lf 3293521) (lf 1044931881579905060) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 1008905283517022260) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527527676485861384) (lf 8264961087021922041886) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 972886377069330459) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 97316511015053) (lf 3408255) (lf 97316511015053) (lf 97316511015053)) (node (lf 864788446912544912) (lf 8855139796094808195088) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1974481) (lf 7896026214343152943150) (lf 1974481) (lf 1974481)) (node (lf 141303419363537) (lf 1107982274484158472) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 87421443301511) (lf 900809545872900120) (lf 87421443301511) (lf 87421443301511)) (node (lf 1581237) (lf 6715326495137909162008) (lf 1581237) (lf 1581237)) (node (lf 6510288969) (lf 972862740790706184) (lf 6510288969) (lf 6510288969)) (node (lf 208914994790460) (lf 140749300678670) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 1543577607) (lf 3408175) (lf 15973351534) (lf 1543577607)) (node (lf 55528357437477) (lf 123156241842216) (lf 55528357437477) (lf 55528357437477)) (node (lf 614467) (lf 7379508363183486566428) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 16510050422) (lf 1925283) (lf 1925283))) (node (node (lf 11610988683) (lf 3408225) (lf 1044931881714122790) (lf 11610988683)) (node (lf 97318390243469) (lf 900825483422752832) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311039013001) (lf 900815587817930792) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040960235) (lf 1130538760896692312) (lf 16040960235) (lf 16040960235))) (node (node (lf 1543675923) (lf 734173610343907344) (lf 1543675923) (lf 1543675923)) (node (lf 8929043885775664726162) (lf 1080943082922639376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132505178546321) (lf 8855256909476329340980) (lf 132505178546321) (lf 132505178546321)) (node (lf 9445818464106941382832) (lf 1153049057083326472) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7896026205551422750854) (lf 89620666974236) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564851) (lf 7084324427007554584600) (lf 1564851) (lf 1564851)) (node (lf 778267) (lf 10403037198) (lf 778267) (lf 778267)) (node (lf 3187075) (lf 9002749779680795328532) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3391803) (lf 17181491270) (lf 11208417415)) (node (lf 30239724216359) (lf 1008900880973979692) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821732469624815622) (lf 8265105201110486532124) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 1130511269750145062) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603750411) (lf 3309929) (lf 140751448440912) (lf 25840603750411)) (node (lf 61026049777679) (lf 1080973872671359048) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832672909) (lf 1080981565829988392) (lf 14832672909) (lf 14832672909)) (node (lf 15906676909) (lf 7674512142180183867400) (lf 15906676909) (lf 15906676909))) (node (node (lf 1946361877) (lf 963859940119330832) (lf 1946361877) (lf 1946361877)) (node (lf 16443154597) (lf 7896017190651223769104) (lf 16443154597) (lf 16443154597)) (node (lf 1761367) (lf 8265042165009354391606) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 17181016076) (lf 2023543) (lf 2023543))) (node (node (lf 119307280507017) (lf 900805692213452828) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074925) (lf 8264952076524132401176) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 138000521658388) (lf 6510338135) (lf 6510338135)) (node (lf 3178765) (lf 134150485868566) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p40444 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x88492645ad88ca131c90845ab8b5617ac2d652838d12484a8b1c46322c549de1c89276a5031a842c4847ea4ff4944031927d91fe026c3fdc8db0ff549ee0ff8073016549e63598077092149de1259270901324844045275802e004c0ea52738026075a938c69900d60a32937c843102b244440a526d89c602d2935c54b23ed49a630884830b4946ae04191aaa4cf070c30985a8a4cb1524931c60d0c7107761fe84071a1907660ee801f03b14986856903d06d23f6292fcef91e3e0da4785525d84a20144139525b883e180c8f6525982ca0652922c5d32489156e2ad85d30fa618ea92bc02501ba45a292ac2d124a724d442cc91910b1494634b86c6a49f1a3413d524d817e03d2925c11d005d49260b281d6a48f19243258720a48b1f5c31d515fa2be0c1a921c21323e20902920c8891201099e124803d0592099a91fc165033543f605f8128a1f718442fa50f9a1f643f439290f8a2ff084c8bf85f4a36f10c48db463d8bc61472120c615048118ee31e85e30c7548f64a3888787a6225c443523b872e48e64a08879924e21e2121c439048508ae108822aa46f10c439052358c1e18d2919c255056e00ba90dc063243548c60108666a45f1a9423ec45d08f948b618b8720a4571174037847ea453015c0cb522784a61ac433352258c1a147a911c6b100ea0a62910c07123e520de04c883712561fe290fc83d11ed22fe46d88bea43b481c45c521b88ba11f404c88a1914224a43fb5219856a0c7a90bc577242b24cc462c9271189484e23184db2423013423a47698cce1eec3b485f4a41f004441a89290fb924be20e84408fdb24bc3f6920d91be187a905c3fb088511ae22d846aa413117423c520792522282902d02920b60a8481f52038bd2141a900c24904cd47fe03980aea3fb2ca459181b5163147ee20187bea3f3116c33784ab08d547de3068634a3eb19bc25786c6a3e70ad40618128a3e305940cb51ef8386184c1225165886e45928f6d1df0c3d47ae1078425035208d28f4c6d10aa21d828edc41d23b5479e31091df888a475647288e7112547461098240a36f0ad41958324a36716fc30d519d8b1e08763f7882c833f083430f8573043906660cc8017033d02de128804b0d160dfc13c40b5816e004c05a47e380e602d23f0c0110fc61f82821c6211ff31f3c7cdd14b11b9206e493881a8117017c030806300ba022c7cd8ff720aa410c02d8311052b094c1d382949f4719c41334f9984a60a62045c13300be01740458ff90a223e32265c25323a9022e099806300ba022c2658f9d236e421a265c08b00ba14442878fa2811704cc030805d00b6022c82b8f9d208a0c44046c2530d6e0a62045c08b01120234030805d00b646cc7cc91d1099647942888fa08997094c35b83111f42132c8ce91de9f33018402e8f9923a2016c1d391b09f3346cc0458089011a018402e8f9923a147561d3829a9f330c4435b825308ca016c7cc8491233b475414d4f99898246747cc51e584a61aac14c51e38f16190436351e186b60fca8efc46509961aa424851dd80ae066a8edc3fd088947661608344a3af05940ed51d5838e2f428e9c253052947462888f94a36704cc031805d2365473623191cca39f118c1288059005d473629d8474a397472c3634909925224228e5c8cf11f147263aa8346919f24ac41b430f82ce0fca062c21701890c2e187830b07e520a64678828a38f17dc29e85068feb20cc31087f511d146ee8dd8828a38b1c0c19251c391ba18828e0c6b505350a76129829c82d705ac0ea51bf82ca07528dec127064946ee49e88dca373049c15a8324a36f145c28d9074a36b469c31051b3a0ae3e5c28890548487185410981270485469610891a4a363094c35b829ca35f103c22c48039242200a8cec6932339468e10891a2920f248448348738fea21ca8d6c92b113546ae35b829a919324f446451a9903e237a42ac93110a9469e8aa88de919f24f449648cd91ce233a3f7c7ef119946962fd91a3881e08aa44fc89f11b620ea8d0c40d230945062fd9140a33f21bc4938820a33b002c000866f08d61b1c8cdc89b125623e28a3c647228e240a8ccc6df0e01244e489872ea32f21bc4938932a32b0ad41905193889224da49dc0c70dca4612489c93b127a244a8c8c08f1e1d245e2168cba8fe31fc448b518f880a45da8c6d14b1259462e1d783e706514626077822aa30f095412b83f2a30b0ad41795183911a207e498881e909b45bc22047df8fbe213415951818242090a8bfc16d048121b6498886ca2fb119c2fa517b8aca163a8bcc0f104da0bd28bbc6ed0f8545d61a99173856a10441f95171841a08728b7d155111945b62098191045145ae1a382f2a2d308ac11384130335459e13f903ea2cb084c0e08240a2c71a2423a483d925220f28b0c0fd1f2d22563fa889491d71f7c4758646a2bf1f3c4a188619232218242ec93d10b945760b2802ea2b7084c12151598e5e455e3e1891522ab24c44975153841e107c222823722a3222c8a7c93d105145364a2883191ce20c28a5c93d1275452632388f7228f24a44755145888a450e49d893d1115450610880f3082a08aa412c41d0fe70fec1068445019e224c10f84498fe62092223c81f1262202a114c21104510f1e22483c7088d44fe10683fb043944f61078603083e08d289dc41b088d) (q (ReplayFast.packedGroup 6 0x40c49818fc6a6533e4c104932892031fac4804f839ed2160c7c15329a63e080c817931526524c3c99880a102ae148499c892b204d4ce6816845d245e228c99bc06704963f1c7b58ff302be00ec05c87e0a66b24c40ab533391ee1b02998cb97265f40b481885831fe54cb6342850aa63f013403b931ea65701dc48c5329809a4c84993c67f08e94c9633f932391de1482990d02f264201dc93f5321a05e49fc026931f89224c763248474a31710d48c5531b8c2a08fa31fc63f08d51cce39986d2a6333ebc24a8faca62f1f7444c53159f2604bc7b5530fa5ce005c03981fd124d2106420828ea18f466c98750c5a18e433c25590c4a6273e142558f80a62322fc47f530f8cde1b12986c6af09214a6e7d9849f1f5d42de7d984ab1f5942ce85b84ab2165487690e85368cb7196c94d50c7893e125486353038ae240aa97fc92b205124f649e922ea59700ec3f052818bd6147a93fd033093e40b2908c7410681462606a802ea30324fc8aa918ea2d3183c8ad4fa38bf2089a49ec8ab108e0a2a498c52112570c4c494c6b11f31249e0eb81db086e18548ad4923921a1c42490c6b70921246635484909223129c93f48f5842245a2479c047260523c603892fe91df1a9c96548e7827e4842472c45d2501236e3a0922c91b309247d14231841e08c211bc20f046d235e2fd918884cb0924132426b849209aa134c24904d1087e106821e8437083410d4239841e08e211ac20f046908ce1078232851f092c147447f88ba11fa145c24b05150a261258288912f10e48c0448188ba1202419c8971065209e44b88269023225c408488391ce220a444c8e711c9214644488508fd722243f547fd91121ff23f4c8db0fd122a646d88a891632464458484b9232212a407c919101d22be49388ae90df249c437488192622202432c93110c9221649e888490eb24f443a484f9222213a46ac911124513c649084f08fcf24843f348bd924222f243fc92b10fd2006495880086a324a41a847dd92521f72323c8f50c8d234e479864691a323c432348b791de191a2f0c8d90bc122d646a85e0910b23442f0488391ae1782440c8d30bc113c645b84f090ff22d427843d3910a0f4a434c88107a5219e44183d290cb21fc1e9435190ca0d42428c86906a1213e43383508567214415947e7909e0aca008c7e700211f963f280108fbb1f7400847e98fd200423f5c7eb00214a9e03492a6a61717e491a526d841249b294dc06f253549e62329278a5231294948524f84a2493a911c2532445099e33b8266a45f01bc91751ef842647ba265c07f099505be10a816e8edb1eec3b642bf84aa0afa14bc253052d08961088224844f0844113422d842208b213dc25104f509e6128827884eb094413a427784a209da371c7bd0dc51246232849086bf095c1af456d88ce15b2139c25104e508fe109823e848b084c122423d842608f2984c4090f810eb603f83aca53301fc94c52ab80f64aaa8d8c08323614c1e034806f1f510a660178657053111e634b845d250e11e2982c1bb005d4c0e0a480aca5cf01cc0fe80b28fc707f43f1428d8d32092c973828c85ef01d4129831105310bc617883d905ed4c0638d875aa5ff050c05652718e4a1b02937c06b04964b3c9379270a5fb050c94652fb832a009407a52f98232055a97bc5e30a3d45d621a9174a5eb0134059529f80ea4a7a423c889108d0816102804925d14bce1cf83f2a5e304a419f90fd068e030c3a682f4a5df184428f52eda43e1b12975c04d09b649ea974c07501654b9e90f86c6a38323fc36043ad84a60eb48e052e5a50a1b12971c7e111450ea612983a90d6a0a5a970c6150a390a6e129829b05320e7c18552578bf6495a94fc253253d4b7e46f88c39262230a968c0610d8e4b4496b49258b0a0e4449252dda30610fa969c45d25a54b6e125828ca5b304b404c51e38d2e11f2492c69904960a344238889120224948f151ab84a646aa96bc03503d2026a96ac11f005d4b4e2c1847ea3570e9c8d5529f8d6a4a7a920c7fd24821b12968d2410ff94b3e0af81e5036d4ad610192b4a59b14642fa50438dae23b63888647121624ac47648178c02410a007c69b0dae1e2c48e89251256222447688170c8e003c0db52cb8e7a1b4a482c92b12094b269478520900b24a4402490d92422432963c20525694a5e33f929690fb24f443e83d2a58b10441c352c381e6065a44dc89b254d4b0623d80968c7f18fc23e447b8ffa2224455845d08f54afe1028049015d4a4e037929325354af612991aaa57707dc05952b9809202b2949d293108d4ade20682eca56b012405952b38f2216aa23ac46308e9226e08288091149027e44d892b00de027a409c92910254ac617c8710a52b018c94a809aa55f1b5c3784241848243f2956c15f036d4aae18891e48cb7196c45452a989fe17d2953c69d08f94a460319290a54b131436952a3925623b432352a184a60a6a04fc8a3245d027694a809680030274000809ea53f0ea414d51d783f2475a94bc463252d4a7640f882aa52f015c94b529b84961a9414652998d56132a94bc4d908e94a563fe9293911222ac917529188ba1a842c0847ea51f0c4c8f2528d841202d2945c7630f150b8e17182d707e54a268d688a28cb7236c42245998cb61c822cac5990b2a17d2943c6c7250b481c47b521185c6) (ReplayFast.packedGroup 6 0x431e3088522a17701d4056500b8c221692803c8cf04d13f7603b84d101613f6e30a91d09f73013426e80b09f6f06447dac4131f6717ec1144fb18d8a23e48d6846a9f5f19c43634fad915223fc7d4c6991ed13e3e34c82a305153e2637e875a9f0b18f42834929863624a27c0d0c71af93d9e03692d2800b00147c9463f807e18fa7b1c61f1102237a31fc533117622e48d692070c7d23f63c588d511f924c615e8666913b17ac29147978f2e1cd434746e18b0a1e2a0dbc5ef0a3d041694492a6818301d44984005800a041403a92ff08ee1482006c6e101820afa002c005020a01d400689312175003600684cf206100160828075001a124c817889d20524c54816892b11e6134426392bd206e0784819902b07121a4c394866f0d8223ec45e85711f8e07dc7f980650a6223e447b91ad102647e400285b3036d2276814810500ea24ac44e8521001a134481948a5a3361b0244ed02f001a041403a892b113a124c81684c7206e40ac349866f0d8223ec45e8532913b40bc3949036901310cc22c4105820a40a20aec5fb26410416082800d02ba138c404903090830be41a14809a07a15bc3d3903882bb1374815410786c20f12082c00d205e041442081071f523ecc7d88faf20164c1c26d8fad092617640ae8149200e3d8a0aec66f013e35f47b1815d11ee481c23f88f300e63e3c2c487a51f6d057644e86c11f6a1c8c173926f1f71041e4208105001a40bc7ee84e5204e124c805902d245e481c47b810702564c54819902b113a19bc81a86c105ce1c8c9128348820f124c805845d245e228c45588a5101205748198493245e481c47b88a51012228c8d68067201622747b381491f02041c08182f905fe000c8fc90c921960b9c39b83429f030524249922f240e23dc10488ab108e019c7c0902b1fe619bc0d581a90d822e2414787230772433a7c0cb290f4a3fcc2c4903a9ecf48bc45191ad205635f47b3415d8412211c033824b00e623cc98a8f8502ba040c05c8f678f6a3e220aed1ad00ce092c11781d703b249240ae8389051e03fc3f08fdb1f02010c7b34fdb9afa00ec7ed527988ae1d041a3526f88ae0d227eec4db206121067c99027020a402c4204f8580e623cc7c280b9020608bc0eb924902ba3f7401d87eaa19f0be41a34841a05e003424990cf24de16c40068493205a4cbc7f9922f207a229c46a879f0f5640ec4209038a4df01cc4799315205a117491788a3114a2024033824b1ed602e4081822f03ae49240ae92cb1f8d43561ec822aa19f00340fe820300ce16c4249902d1f8e4cbc7f9922f114e2054967839120761e7c81e489d8cd61cac3604805a2861f3a082d0271f2600342679031001a01dc249902f21aa433c47993152066019c7b580b91afa00fc44c889d100a200c45e810501a614cc17c82c10e460d04912c4572079433e10190cea1ab0034263902aa1a70e442c2926ea19f15c47e350cda1821e7c86150c58c2e1f6a806c47d0e524b92803c09f1af93eae47b8f87a40e48ba7c1c69708fa19bc9434f698cde1b1a006c00d00ea489405a80b3008e248499a4d7d807e47e2420c391251500367c99029204e4c3c9128841001a4cac8168069016a052409586a5245e228c45288ab235a20244238f691f06148498d86a711de1cf43258d7d07120a3c17c87209afb3e1c66581a91af93e1e0d681ab19753e0e60a85890b0640ec3d090309ed33da405c810505fe403447786690cfe401c516c03f08d5069e0d6847e801b3e4c9878841001a4014912920514590036813930f244a21040d380b502563eac5168149205a4314032922f114a229c4048815219a040c083800d017209fc0dc8f830b121e947c350cd908240bc91788a711aa228c805845d00ca4c3c81981a903563dac99b9329009240ac8b19039207a1e7c945903aa18b30542c4858320761e948184faba61e3fca0d3c841244a4c3c8178077261a02d4059812b006201340238049034d28b67d59351216d069e98d8ff300ca43148668ccb145e069c51680b91ed543360329033204e068c0d58f6b2056092c57b80b9262d431603289c1204e3dac81b933701720bfc4038104a16f2f4467b81ab19153eae5e88cf7035a33a2420c841205e489485b932b263219fc9918faaa16f4a6c99890b69083489442080751242431403a80b3008e02d49648156a18b210403a8921244a40bc97a90c4a1674cec0824841a1662104814902f264a4cfa859c84124fd402e34c86a5219d2106912930f205e01dc93c8919261a1244348900b00ca02cc05a804d008e04ac85993130172434c17f90cd020a0e444048840a19b435425590cca1a7434c25590caa0174bd48055331809a01dc059522584124892990c40f04514c0e219823ca44b3e4c9879321268e48949a49302a44b40bc290922526364cc49a780fd265e35346ca871b0a5e365a9a8c43704794d3e9978ccaa69b2e1c0da8b96a6970d540b75347a6064d1c9a4c14920514d1e03b933d808e02c2990d02f26424cf29a2c07501614c869909303008e4c9a93fd27f205d4d0e2fd8226a60708249815317a62e47e29a0d2f70a0d28b60818a2d26754cf699e933fa05a1254815533d80ee246481584ab20654cee40487e4a017402c2559006a65300fc34b91f9251211fa981c20326524c0a911c31324454ce645e889ca607))) (q (ReplayFast.packedGroup 6 0x4ce699c846aa96f19ac15186c4a96b38cc3a68e64a96710243e154b1a2a2110a046c083011952be446843ea95b12e433882a526ad52ae42c8890a677128499d549b8042008c353949a8e6719f43538732a95319f436954a783ce160c9ba54a5994e06a469f54a388ca14723e2c1810f89528610a821708c60134017549f82320552a4ec7a30b51526e33e83e90be61b7c33387ad0f461db2a4cc5b31305525e39a870088ff018c23f54958a8e056aa49c46308ca13aaa48c2150422065aa47c6950d8d52363a386d28d871c94361400184ce20ec3fd8000a9170e9c93a54898c060f22956c57f0712017c0f192ac8533094c14c548788ca1492a41c215042e520aa42c5170a15520e13b82510c9e00baa40c41f088551fe0d58232a5371adc041929aa8fb1bcc37c8666a8f7119c23285a6a8f31ef42fa54778aa211bc27754758396074401754738c020834440547188c61412a37c08f027551b621b861303a64742a35c437038208f2a34c613038608faa33c61303864742a32c437039e08f2a31d4512352187aa30d45123521882a2fd1bb0c45517640888e8a8b7024c09d545981de08b21e4c23705a746ec30f42cf85a60f241675457a296453c216941d046e1c0c07b8524a8ab184429254538a7e148aa28c405019e087aa27d1251eae126c897544d82261234290544b80ae4f723e2c7770f8a4854a2354498c16172431a54478aca16dc2bd540187f25002a22c5410a0d510e2a08508a8831a2c13d43278c2212342924323864e0f84191543f8c2206f42e885a8a833104ca0c543d8bae504aa1dc5f922d950e64a087cca86f450c3e65387855a4e1aa1ac0e9044d50ce43a886aa8632174180542f8d6a0a5aa16c77706dd50ae2b4816ea853123428f53b78fae4edaa13c049016108e6304842d0f1208e2a12c07b23a5508e157827f0605508695e8520a7ef4fdc499541f8e165076216941b8c121f3aa0cc1910449505e3438276a82b1bb4a0387c28b3319542cc54138bf249aaa08c3a700fe46fa11cc1b50fa2453411c51c581ee4712a07c5f924c55036861911328171a1c13a48639062218a8cbd19706d950262a08156a80f0abc496893510ba21643f88303059a0a84396485b90b6112410d540581d24692a01c43106661162a00c2af05a14ffe2fc93f090af21bc42b53fd869a4fee3bb93a6a7f31c0c3e753f7918a15ea9fac7e911a51bd637d86f50ccd4fce21087cca7e31f4c93253ef8bae4fb63e993eb8a9218ea9f4c4030eee1f022c7c8cd0b1d4f9e2a58638a7c7155c2fb863481c7038c9f153e58e161f3a9f1c0d7005d4f8608680c4a7bf141c9eec68508e94f6e4418936a7b321343e0487390e6231a9ebc44127ab45bc3e145618fa615829d3c403274e1f029e9c87910594f463588296a79f17e411453cd8c1a152431a53c7882a4f1a9e5d14b0f9d437e14f90dea793209c46345618ac218ea9e3c5f926fd4f163438278a7871fc43985397881a0cac9cb53c18a9a056a1cac27f0729498e2a59262a77f182c2e58636a77b16c493553bb8b9647da489c70b12254ee63eb85d7276f183431b487b90c221ea9dac9371112186a9d9c6fd01d60bca9d8c119236d244e48987cea75f183c8b252538dda463c92982cca47b1e241a6923ca71710e49c553ad885a1f349d5d14d046d4ea60be9170a74f465c1b753a58e06350c07b91b6a7470f8417753a1919a1f429cfd18d0f814e7644189448aef23142bb539b8c16172431b523da47a1f429ccc331272f10c422c539588620c929c9c5f926414e461618864a71f1e243e6538d869a21f29c5c11522d14e2608a8324a70f09f419053858d560a5a9c1d37d03d54e0602580b2919b23344a2537f81ce08aa9bec81f10314dee02a8272a6f31a0413a4f9984ea09cc32480131f314dde2fc822aa6eb018425286a50136228423f532b89a24caa8aec07922b9022e33880370ff21fdc467883d11b209a47c783ff055e219a000c09b01160002433c69900c23e3c96d834d08460c1c4308866a6e704ac90d492980f624a29b8c6990d8d4dbe1b082688e771cec369536d911611129b5c44f07e54a9633f92a4a6d3027c23553598d1a4d629a7c055269d4d9e309915aa5371a3402c929a870b0154345838504f14d96465858aa6c7130c23a53618c964d7e15f83f2a5b300cc02e92d8a6bb05941be819aa6b70dfc13c535980b211d29abc0330d2604cc9aac7292483490404c459789e6164e2cb85930be94d4e17f8f8ea01b1a4c80652c980b24b228b1c05722c54d3e340934986fa09e29a3c67b08d54cee34e933aa67f1d5426a86d2a67700cc099921aa66f1aa436953359f0e1fda998c08305354cbe994829b0c9209e413b837305aa0c2c1f983a323a54ca616e837704e54c9616a83f2a3930c5422591c8a63300cc096931780ba4a9c4508096a62b1f748ffc7ff01a507fe0ff91fea627231445a530f8d1609e2803d00711f14c1e2f185a8a5ff10448c252f581d61422972c1bd02dd4b8e34082769f573eac36252d383ee02b2965d18d0f9d4b26355868125374a847cc827922ea09da945c68d04f14a261f082f29007200c3f2528789c21d54369527f809a135c05852258d1a09da8fcc2df04ed433e0af80b90076433a8cdc07303fa02b2867c45d25c63d9a865c04b04e543263f588ab0901) (q (ReplayFast.packedGroup 6 0x561e0c68193005d56168a88230838307041225583a2a208daac0c41d083e32a2abfd47523a155f607e8cd48e33173438c55778ef61b3c1379576aaf715b42fa52c3809e4b0aabcc08f1a0155de37f9502aaeb42a48508725214955ce60d81b5178d55c608d802eaadf062c017556d9812360c0d58cbeaad70d5c3b6556994fa2a04333556796222c5433355658ede1f02ab1c355005d5586180838b0461557e446881f28a14f5e1fe955127ad55768aa87c2aab71dbc1c355598bf6104c46b8229112e495caabc18d005d5536190954d064952f62f494bd0a155556841902f054241127d0cf951f260a847d04931a30e24c41f95553976647ac6175551883e106c65f554f80a24b8aaa1c41d2a85553603d92a0aa97460c1e355499f2e33d46a48d79284a459aaa3c27f1f2955167c98fa1054a0a8477b95271f29550e20d8d40aa8304cc7b7553f86ae0fcaa9ec46308ca1392a9dc0fd046d54e60da8230a9fb53f41c34839920e20e2a9bc3f3230e0ae4333553584de0bc2a99d4b123d554c62088373264954be2fd908b09f608aaa96c27f21c954ae13f95299e1e40fca93c07523a55496952910eaa470f441815521868a4192a8fc34920c954761b983f2aa37031c28555198dda4172a8bc53b0a11545620d884caa27181c11b55118a76142aa87c8d511a1543620a80f305e5542e1a39064aa130ae437151f980a247e2a83c1b50c0e08d2a82c7030605540e236868eaa03463c8c99450a9ff1bb485254fd87ce0bd2a7dd175068d53e63b892a2a9ef1bb488954f585e20bd415a8346a9e71c4c38b8666a9e31e343c7947ca9df104c11454ed8a8a1d7aa75c0f70a4e431a9b4c411065e09bc15a82ee857b0af43714719890616aa38ac7150e32199a489c42b12254d5e2969368a4a7102492947978f361e5a747c4b926ad18fe24a863e873712641cd44e189c23a3a737c49f1cdd52de34c94b6a9d30ff49eb4001807a0002998c6b72661226e034889aa01b127c8064f8189563e027c1c4991f05495e00a9256a7cb10ac9f254c78866531aa0bc5ff282d433e34990ce9d0719b4a4746798cf23a0a23ec06308f91f1620187c4a87f15a4a1f547f8c0e51fa9d6c6092759539e20093a8a7670cec9d9533f8cfe4cfa9a9c06126a54d1e01e934686a3093c1a84851849e2142427c24f109d0ace12682b28fbf09343ef47e7849a1f9a278c45f09e121fe22f887ea9b71824a6d538f884e4e3aa6ac60d29a9539630694cca5db17dc97651b580ee46d2a71c045268d4a9635492a4a82307e4a08537f882a4dfa473c04f11cd239603688e4a9c310cc8b448d78422235a44bc213112d091630a8244a44b0164912492181062482927c059249d537e2199466a9bb24e444a91daa9b710b43e654d982fe535e2049170a71f18149c754d58a7a148a938c5f724e1534e1fc843e848b10e40938244a9a3180430f532da65a141aa67c5ff0c3d4d460e99350a99b17dc29e8632a33b467411a54cba2961f3c3e585df071a21f2a64c607035608d2a63c33708b153163018621102e2374381914f236e03dc11b4917884e245aa61c60f0fb218e2a50c615293b045c8ad549b8c3e52467cd87cca82f16cc8bd53378842244a976c53d0a1549c62a4863292232444291526f8bf608aa918c409043d480e29f850a922343f403e851c873700e433789110d2e19bc92888f7240e16dc23f439987360f2c1cc5201806e19c44884f8f80c23e3a8dac4cd2679433e33592709d5f19fc2d64e97898a11d2747c6ab268a15643694e8386d209a2737c06f201939b6976828a9ca338e472584971c7d227e33d889e927b01bc49e489f808a227a709c0232461227e235889f240124f6352893c9c0f381c590817f1665381e0c38181162d37de337846a9bcb46d43e14dd7a34e1f0a3a3c53b0a3d19f61da83c103b10bae02882ea89c7016473e43e380f60f8a1f6c74d24dd0f8e10b8213062204a2175c68705d609da1d5c3ab0406082427183e304a652846f243e3875607f410485ef0be60f8c6eb949d26550f8e6eb84e307c619f41f683aa8cfb050c71943ed8412080c7dc8de487c70eac2f78dd70a3e19f41f683e309c21d1c3698e330d4e0f0c0a78329068d138e038807500ee138c6ebce331bee37f471444e38bde138a1d5c3ab1c65138ea4d8524875737f46eb82150426384c03981d703aa0eac1d38e2909c637da6fec04b1cf9138e2f785f309c637cc3db85a489c717bc2f984d109c616926fcc5d30c6937ce3a4867d266d375e6f980b51bae011c024804d2406137c6f2cde51c9537ce6eb80471c6601342f4814f0a0d375e0d085e91bae37cc71988f11bf202cc47985070bde17cc26e84db2942131c2d382531bee00126fcc0771c6623c46eb81b69bef38b41508e509be739f47194dd79bae053c7194de59be615c471c4dd789ea02d4056849309be1384266805b00e201d4a488df91bee1a1c73e827705d6375c7578e070ae23b526ebc24b0d3237946eb8e971d1e433c6fe4df79bee39b42b88e6f05423b52736ce6d05423aba6fbce07054237da73ec2e1282d37e67418e7d0ae237e2a45c1fd2916466a9adc68b26b553064778524a97f279c0678a6688fb126c23e533d82964cf241bc837240152f610885e9042e03d40298504a9770a7c04c429580fe0a52a5cc609046d) (ReplayFast.packedGroup 6 0x1024adb43e382e60f8c1df92212c4a0ed4b055549903607ca910cd4919ea331c07e8411025638d4aa48e331f2e0d4c1d983f3182248848c8562582e60efc6a483e32c4a459e1da91671af158d60398071047958ce13f8f2a85b70b6c1f95631a3a201e48ad562f815a55140248224ac5b05bc2f591d0ac5740fc7cb82ff20bd551602380ac9f2b120cb144f33808e02ba1f1cf9502e60efc1da8cf51a9209f409591d3284a01fc11e8cc701fa37841f195312a893ca67948f329f2b0ed47ca56298c22147291ccc11025654a46c7938f24720e627cad62502e60efc6a48d7904fe04ac1a383c11822023c786962b198e58a407e8f94ac5702d47ed919b00e6005ca9481daac5301c4094801511e1589e0478f0cac4b05cc1df8cf4ac4724fc9c75621802a04a2b0fc607085a4e3c0da95c8ac3b10a4b04538388124e0c8b8561b926e1124a6c56198ba250baaefc61523a2577c8ad43e387c6377ab0bc07303b5585602382ecac27049c18f56118efe1f42b07c07f1255581e15a831f232a03dc3819607297120664618818ac1b01d4950560ba3a6509403f823ca29b45349f256098e1654ecb03d14d283905ce21e8172ac0b34046ab8d872c07023c13f96019e82549c87255ff811e3d02afec60527c957ee2e181f4abf349d48cd51bd865e0ad48de5173887245ca9b4c6fb26d146f621c91bca2f716dc8bd55f783424742796c2a91e5a3ccc8d8829723a63d4c3248013093211d47a555f5a7a24f5aaebc60923d50d3e2498723271e09fc15482a7049219c4aeb834f147654a4582434fabea1f2c1ca870f069e4ccaafac7830f0e4cce4759332abaf0ac43868302aba704ac5f98c092a7609fc9c78bc7183654a405a8c1701260aa47968f332b4b4f448d8942528a93cb63da942f1e5a1d5c795556581e6554e2fd850aaa53184c36885cd0a8a120c27684e5009a02b4039812329f74a042d3542fa85e46c48e9807f0b5505ce8a08172a7af46c4a1285209e5b3cb425a8f2e9e533ca41508f5e96275794a0e49018e06514a155c41b087d05ce09595290fb63994733906529f60f04a9487db1cca569483283c71122212c4469155103e222c8a7812b07fa559485695d32bee023c79195d727ae05cc6368c2f0c12554a0b9c6e520ca04ac0478f23016a124c15a8e67082248c48b88173018e00ec06482f504b209b4a9882a7055602b418b824b0d76016c8549575219e2c4c48055d79cce10e48b983751fb215d4839804d233623c411e55d387fa10841e3888d22aa207c445914b229e307c60489cd139e2ecc91891710f8600ec06482430dd61b9c5e38609046a06cca6d81790ee21e1c9fa55a5aa521f6caeb5529aa520cbc15a841107fa0f1c832888d22aa559483087b520b215cc3e18fcb0dca0df41775529876a54a2aadc1712ab554a6a9495a4873306b43c48398ab4b1c8c210812b07820ff421f9065111622348a7914b103e4554ab290ad2b4a57dc0478f23016a124c36890a10cda549c828824b05421a6481e86c106fa09b416f88f91fb223c48cd80ad1efe3e9c801805b00ee00ec05c907f02be11743f055a597e630245ea953b271e09fc5e38c1b20a2184c8e9942503a208faa94c3c10f661ed43cf87ab08420f1c446881f1116452c8a7812b2b4a4164ae995f7011e54a4787827d240a0df41368fcb233607947fa55d397e630245ea953b22ce4e3c5e391b123a6306c0e885aaab4b0ff421083c7111e206c448884b101e223440f888b229e1d5cae995f72bea5364ad255f5811e452c20895f507be0f84a6c8c5718da09fc9c782a718fe096430983872b1605c406381eb026a068407b823eabeb452c21094d918ae31b413f938f2bea184c63f55f7a9b230eaae9d14b229e10445f98c0917662f54a9d938f246245c413f8bc7183605c430995f507be0e1c12c82a7010e04b409995d3284a3e72afac87510ba456c8e880f7034257ce18083d1072557c61fe87c0abdf02d479155ed993a54ec68551bd8e3646f2af5c77f29b557a61ef83552bcf492c8ad55e58e065752a8dc53f2a353e2e7c5812d1f7d578e3088920abc31b4427655df8376492aaeec6fd05e15006a559400abb7120c2735545aa8a4e147ca55d981fa5582aebc12b2a15575607b9452aba740fc786875705be41140998f6caba301c403c820aab9f1f6c83253d987fa4f62ae6c4830a41572e95e85aaab93453411a55c58c2a1c6cae255c78bca1432ae2c12728a5570e12b9562ab830a4c8ca55bf884221328e2d41d238a52e2adec1c3048956ce71a95b2ab7739947339174ab73464c91855b7a2aa207c91887c3018e1b9497f55b58bc6142aad9ce3322e956ae3de82b907e55696ad295aaaac3083c8a7885d2ac221f2ad8c7030a4556be3089452aa771824a9d55ada9960c0aad5d4b9185d4c160df9304ab5301c4058557daafa355aad3c0f30449569661780fd18ad568e41595a1903e45c2acfd2dd22e1562613f9588ab3b0cfc3ae559b993a5144617558fab1e346a925c1232495566621f91510469565e15682eeab2b10a411b52d5824a4b52ac9c4092b2645c2ab8c30107a20e72090c1212ae151660c99458aa2703f42149512ab27464c984559190b2208aac7d45118d956362a88f88ab170bd43a682ecab1310748ed82af286350c44454217842e147429184870251)))) (q (q (ReplayFast.packedGroup 6 0x1f04a6d941d0dde1ba43b8878711d9566e6088cf50352575c416881b2cce05c47da558f82e65a9aaafc3bf02e6557c68d8d792b1e55448c194d2aabf0efc1e0817502e65a9c203955f198e59bcacd555faabe1094b5481a923d608c42fe80f72d3d557e2038c111766557c14256a7ad4e3272b54c82b229e207c445945129a631d2b53c4251a462f941fe96a588864544aeb56a38c2245f2b50c53b1f295a7e38d9452ad3b049c28f568b857603740625579aaf2307ab42c48329f71844a7d567f835a06a4668565f8e0603dc1915421a8420c8ab25c81b1059589e8a287ceabdb0aec062432184aa094c19055e18dda5a1aaecd3d30725574ea0e842d0c124eaaa9fc6870e0153de2ec95e0a8b318143e7471d8e3a1c7c33341cfa296073ca00c7032839073e212820f229e452ca5c923901ee21f415683248393073c0e4802ea6fb049c12292a19ef601fc18f5239884e1824a6d838f0469438e3dd953e9ef74a841924175876a05d279fcf191e1a0a847854f3b9eda3de477982a31e753cf677b8f0d05fe3c7279dcf6d1ef23bcc7b58f751ef600dc33882690972233c47c94b686f7597c5f94175825605cc0ba840b06f60de419f8fcb20c241943da8f098ae641620bacf09077e04ac0b9966307820cfc83287ab0f6a1e7c3d981749e5b30240478cec9e1305cc09583bf2cc60f047849581078e57b4445888d07f25a149be881f055e592caec959a9e1335246918d79198e10ac15784072d153a56b4e90e29b675004a69434f8bf6104ca2c4175a9ee05cc1178f2d055e10ac095833f080e05d467a8a6119da297c21f888b229656b430a853f271e1c0c67e875b0a3a584c245947c82eb05cc11794f71e5a0abc2038723085604ac19f95d3011e0d3c6bc843f111622344479155103614fc0ba8f3f1e763cf479c8f370d2a19b425a853126221b020bad14b15b22b541b080b52a4e54a46c186050b6e1f343e787c103ea3a5486e91010d461e04386866d02ea59fa1a7c173085608bc79684072ba6023c157812b067e48e421f888b1122452c42e887510960d3c05a8db32c663cfc43e91d3071e01fc784523984fe04acb139239016a58caae9cc11087e222c448914f2296212cae94f2d885604ac6918be51a3633641fe843f011e09fc44588912296217443a884b271e0d3c6968d29016a3cb2b4ec38f10f953de0958173067e35245f98d4119c20f1c047888b22964e3c6a994f70fb61ed4a948bf31a9e02d42e18f38a9ef35240b983c7111a45546858ce117e6023c203812b067e3d0405a87c30dca47a4a7b569b8ad217d2af3c61522fa579ab4cc59328a95a5e4169695903607baaabc413042217ec7db88d724ae555ca7756938102147ab48c53f0a3d5a3e10885fb22f9240648095acad1b250c9f2568b841e03f4a9d93ad105620bc43288612d130e341805687925a1f0ab42d58107f21114445914b229e32a45f994c9297250746a9968381ee1c0cad7537dab020fe4222888b2296453c0959683055e4df465f85fb271e56b41158cd10e0614fc3088910ad0732a45f995d71a8157a630a95e8ad0302040ed567f90fa59f64288646acf70f4ca9d55ed9a460ff414291512bd958e630385b72c7153dea7b8d5687a720c41e95679905a206c0f555f3835209fcaf95677818e4692b3ad14b29b559ce19f9064ab5b10ac42e95acace30fec142888d103e5852b37c81f111a0a16210844485070a1414193f4acdb01e40ea566b855e0b2ab34c50500a64932b33c08f03d55996214953aacc70d14ae75661a2de4c22b2fc08f19c15976219915aacb714b409d56598ef61de4a7956578c2a514ab2ac81f29b1594e30a9164aca3452cafe564f8a8a5782b26c7d50685592eac78cbf2c932074215937da29e54ea8cec6072339437e9be81f4a17f06fc98d4f259e4a42fc86f8f3aac8f15a42d74f259e4a0a8c15290b0ac8b4f4487248fb920e23eab21c3fb2c2b05fc8b852a18e3e4a8418f55f9811e58ca795cf4121ca0a7c86142db88220dcc16d4f259e4a0a847955221882209b4b0a5167803600b40cb43e38d621c820b9c3e322ce10c40b984351af210e4663812b19ea0f04608808f0352488419787db1e4657e4801522187c6459c2188173086a35e421c8cc70782304491095d6aa935524416516787c60efc8b383a32c4e10eab20c1ab1e09589ea1291d300fe4c6a8b3d16702e60efc6a483e302560d1c67a9641086e35e413f83c11822589c0b983c119ea0f8c21b8d7904fe04ac91c80b4ac830ed421d563fa4964c6ab1ec4850a41459e0b983bf1a92459c67a563b8dfa589629f875cac27159c3c687792ad51f9e37a86e38dc6199a3f2c7e70fc9551e07e9546a91709fc82843e3876a0efc0b9962507c61c0c663963d1af10f8e1f1948b02e60efcb129612ac7315948ce5613998e10b430482b5064a03dc11b9221905648848a08c74a91705cc1df83e3065e33d4b0987db2c4a0ed46bc83c1198e04ac608808f03523c8ca459002ac2705cc1df83e32c7658e41f182b52c2658ee1df81732c4a331c1f1832f056a0ed46bc963b06521c0cb1ed5c903520f04608563b8fb604946638cf5025635e41e08c11011e06a4791900324ea02b2b1cd5b7198d58de0d095c9885a1824ae4941cac4b090c1f1560b8ba216aab03c4991e9956de2169606a443) (q (ReplayFast.packedGroup 6 0x200e3858401283a24fc4a2881f106248c48b881750172060c0bb80d30202200a43dc6150772090c12e8b8117160d34213843316ba2e845ba870b04fe21eaaecc409103e455491887c3018e5bf27fec70b1ff9527630a84332939217eaec95d68fa31c2c304820f069a109cb8882af127e20ac42f87d1046a0e4418156cda31a1f0ab65c34d2e215b0692e937b0449215e42b836a9f173e2c7a0556daae655b2b5ac53b0a09384eb7f8e130ccd58860389621015d59feb1a966caae759fcab956a781da063c112564b9ede3c3c0968f96ac8b012c0565635804a007c0944e139c2600a409456098a36145c27243ab87560bd2b02c25b19e957ce106820f185d569e88a827f2c8955fe2fd818f2e3d55f68a2938ea2a70ff49f4916f125d21ee8e8915b034203dc1c9887b06092af615796ca8e0f184cabf437b882a569a12fc1a92d9908c60f5964b046109760b9825d04be35cc1bd8173196a45040b9842d2c1234e43048ac1157a318c20496c31aca454c22280fb01f2222c446914f2296207c8aa823529b65074b7a917126121f0c0af87630e0a1c1c06686eb27e90dee0b9825f1ae60974095837b07864e5c0b98ce517fe023c69c870b0772357413f960120a23c8c91190a884bf09748a0825f26ae55e6210953b87ee1114a8fc88d275345549f45357add631d2796c2a321c90dee8328243068d097e1e1825f2282097212fc25d272e097a184c27f2a4e414212fc25f07725bbc1848f232a4e4144b75935686130dec796870b04fe42a49e8905084bf0f0c60f825d081a097c15a843106560ee46c3834d084e5ad4641880919aa5a9cadb81a9105a09f4b82425faaf2307c12e840d02560c249d48cd504be0ee4b0253a988663c8cb1a962e8613355c2158d01183e320c9d48309103a06848a7953b19aa10cc7ed535798ae09fc636425f84ba0cac6ab842b2a7620bcabe882d10f2218468095f30772361a12ec25d025610f4a8f425d82e65ca46b2817319ca5b041e18bff011e103c6898d7302561bb446b90a51e4654bc8d28273217602b4280903d20a201dc839825d04be4d5c83f572b84b640f2b94c17302565cacb948cf50692364c691940d84b65032b94d72f07725ca468d834d07864e9c5f2572982e6096cb3b9728ae5f0ee4676972d07862f52b96c34d274d5caeb9596eb18915caeb9596ef04b65cb2a06c6ed28195cb60b9903d281653fab95d6ef02e6320c69880cf04b65ca67bf925d207959e62138609035259e411a572784b640a2b92c2ff21c95c8e1fb836eae43222ca69571f81de089ab8ec1d304891a8e34f86a30f955c6e1fe87c2ae33159c2fa57178f1a159c2d257158ede1ee285fc78d0f1e1bd23b4d24b217e00ba359c6b30ed15c4e0c09446ae230abc1ff88649013103c404570f8dfa5432b86c82b10da0dbab85c015004a066a1b2c7bf10aa21941b282ccaabb1bb4203955cadc7466436f96e2ae13185410891870bf6235c8bf95e6ae0f552ca73570590f20e4ab81d15105555aeeb5d9170ae0311cc28456af88025abcb5c56ff804e008409456fd8dca0bc29c6c42327195b46b68836aad6710040be96b329cd1dae3b5856906bd5b0e1958431081a5b0ab52c42d2d490db61a6836cadf7178c29156278842589ab7cc56b0ed95bde3ce87a90ed95bd69188c62add35ba43e756f3a29e452c8e253a78eee06049d353a988024ea460f56b582fa5ad2b78c91124055bbe61d81732dd63392b76c48309d95baeb5c919327d15ba62049144adcf4b74a7356e58a7e3e22b57c1872d5d5b8e3248720adc3037ca3a56df835a48eab5ac4012d6a45c2b6ec433081a1162b6dc70b22295b16b62888aadaf453c8a58175283a03dcb6b56d9858a21f27b2c1871ec95b5e3818328a33f467c10d56d58d52199aacec6e52b395b4e2b28578ada321bc43456cf8856109c6a056cd884a21d48a78393046209f407b831ead2b5a5441052fb809e4beab65c4230e16181491e523b884e1e2491d938e8fd705dc0c187ea8f931c0c3bf87c8ad930bbc02896c78d0209e2b62d14f02e95b0e15a893b127e20ac8e24309811e05f49c1430586120f3418256c182e6318c68995011ae55afe39387c2ad7b1b94284542d830e50b2b12c71b2c495aee1b49308ad7310040c39170a7f7061c9fd493b8812207c8aa893aa38b10b48e256b780920652b5ac821104e21bc49c836b0f86096437282eeaa0f1094a83493ba46224ec3e1528b80b24a2ab59c82110de0daab58c86f10595abe8cf836ead5b005c00f80acad5758746b9530f85e60bbc028930ead5304c478756a7abae307ab3ad675111557560bf8ef8ab1f1854062917d005d557e1fc82cca97318548be53458352408251ec029003603d251cc609085a08d23b8c047268905d621694b882e705d412183b50ee20efc0b9812b0692573a3b8c3bf02ea05cc3b88d1b197e35e41e0955129a63024445914f29921c6c6c186112baa52e23b8c3bf2abe0f04ac784070826084439181750ee228f451c8cc7178e323c142808f11162234448888f22964554407881b11ae17ec92b938f0f861f04115822919a21b943b780c702e206341be961328de07ac0fa802f0a4e06842d885c3199a1b4424495030b561c54acdc79f0eb11dc60ba82f9084a566ca69888b111a453c8a591552bae101c4e689cf0f86) (ReplayFast.packedGroup 6 0x1ed419f82f9024e049408f8315061a0c4415e97572ea614641fa863d0a3a141428594710bda014cb94924c8a3342148419045210e3c54335869309761b0490f8f8e87eb0ed45c3974f0a32119407b9759216e584c245866707ea19a478e8f0d1e323c6c78f8f210dae092c34f84b50d821d8c52b9148a16f0ed41b0867d269a3c6478284b5216d5d66ba685050a125d442f280c7249a10249189275103e16a4446828528ed2e1e28c846501ee0d84aaa8f3f096e5d649a6961309160fd61fa80190ca211d21fac4b706c2199c23995c3005e15a42d491bf070e0fd4209924d1e7604ccb9d8b27171e5a945c3534d896e186424894770c920f1c23a888b00a6453c79d81332e764d341195759ae9a1414284924d0bca031c93a85a928ee0f1c446881f246256340478baeaeaf0d848408f17211a393482384b921a20a8c803573191aa1e2a830c7d5042e14fc1da87ab0f661ed43ad86e520ae3c3c82d905909724184b9885012a813e0e0318f82aeab170459245b98b722ca2ba9d35921a238ec2b78e5aa0c341842b79052a5cb15a4972573f87f20a12610c17518415bbe300842123d951de2e0908f8b66303a818c42127b1401e8468f17211e411c818866b296e00dc8034217842e1ed4b2751f38c023dde210892587fa47b2342c0591eed085e3da86852e7e51dc4928753090a01f428c84650a8a13bc19784110faa15141e083b50f3e1eacba996ff216a47cc10b843b04de5bbaba9c41104260474ae19753070e490c0cb816907c20f942fa84ff2b155d4e128826f05aa473cb7c87e6ae7f51dc49286850e9a1514926973f09861422b9fc46528ee1a143ea833f124a1d3415e8311249a1d4c24285450e460d842778e8f244a5cfc79d57518b822e92b9fd22507821e7c3d5850b08da1794ab586672e9e5cfc2e08950ae9f17044cd54778f6a1a143a99476ae77170458c558d8b822c5aa4dc6012935249634285450ea6119403e84832b1a1f543a68493076a1e7c3da92bd09de5cec093811f062a0cbc186867d244a5ca47268e531c5638546d78e2f1cc20a9402f8924ae77559419f558dab1a104c0c98053044942f685e90dd053e3ce2abdc3552af51a162a286d12e9e1a14ac6c7b509dd1a162a286d10eb61a14ac6850104ee5cec1da92bcae9f1ed43689476aaf70fac1ab957aae9b17ec28240c38826084403e8465044a08ac1ba85e707e6461c061958696af2d4c5ab974b885653a2ba4c3fd29015d1e30187f504655cc65c39731171d5d16072802eae8710a466e52e586aa4b92ba0cb6f2a0e2dcab9fd55502663cfab9dd0572052416c81f905f1ede5cec787573d802a004c094573b80c252b2a9bc4112a6d5ce62d9925aae6f207c10f5735a25a44dc2538f549d1f423478b8e8f0546411ab54c3df07aa0e1aab7c0492ade02ca7b0cf612d523dd40968f14ad5304bc0988ef2a37701dc02580b09f3b46ec11a4f619f3a3d840998ef6aa3b3e5cb54905685a7180c1698234a9fb107cac150eb809656a2868c3772a3942d69788411067d424e7e890930aea41aa797d2252c8a13ba793d0d11e4e0a841528f2e9e4f3c9c15190b4a1a343447ad829f21d53dde208805300ae53f2747cf77211a42048489047211e3c5c33580611d1d550682b95411e1d5cce24886550ad95cbe1aa972eae63106ca74572f831605ba5aacb552a0e2d6ab94c4130422558e8c3956307e545be8b783c6ae0b1bf429f9564addf438c3f356cf81d249bab46c603046d569e31091bb046d568e2149488872b108c1ca43c98c06107c1e455239112188aa21c5c5012214ac25e5415867e1d6aa06c5ff0b154fe62038d06a38b452c8a782b5065a10d48e253c5ad724a74a835399822e51a2929c01f0026067256ac437294129fe21494c890070974401840f24a635cc6728b81293a32d49cc842d0c1234e41dc8d5d14fe0cdc56a4a7f99ca34e46ae8d731a2629fc430968ca4a7200ca0283b904ba2e2c12e972d2ddd21ee176885f85e601549e248038786200c9298d1310f652746b98ce50772357465a842d0c122ffcaeb8831128a217c69c811927f246da42fd5d7105e2184385827f2a46217a929c80324a60f0c5ff52539006318c43d949d1ae633941dc8d5d196a10b4b8286092bae20bc4188861128a150453f8d3902324fe4a104a7f8e16508a401c3c310062ecc1dc972d18d9200e1e192532b46505453f83b910f6527412e8803272e2b54654967917e52b5638595a690070b0456a8ad9197e200cb618d40a4a70f0cad1941514fe0ee443d949d281a510c9298c9ca81b503468d55a3877221eca4e83c319da323c2008bd502fa568caeb5415877221eca4e8c831a0233546c396790786307a53fc87b293a0ee419b83312e5209741e196cf14fe30bc6368c490fa2315a53fca7f2e5d494eb3c8be494ff494c53f8bf32cf2350253fd41514f629fc401572f991e336467087d119d95ca6b6795f3190634c46ab8d8708020abc1a6887d103a5ae2b8fd61b231d5c1619b83311a2634e4a0ac70b080a5052b7ed3e52deb4ea449f56b1a44a502c92e8508a887096c861922528164974a215253991e3274654825b055e494a43dc87b04ba2d3c5c08b3d16ba0ee45c596ef2cf30d340be96b110be0a7cb3c56b1869a10040be95d72d620daab77c3c31655217e21681a910bd))) (q (ReplayFast.packedGroup 6 0x4fc74792030a12179423192252ad63cec5ab84932dda1214a81846f0c020764a3b835707fa10841e394e92062479c445888d0ce614cc8a7881f117608dc48289970cce00bc36a816f0de205c4164917120663c2c81382a317492d5eae194832aaa3cfc21083c70c3212dc445914f046e329465d95891931265e51a85bb132d22fe10b854d02b21d0419a93d70faa0f043da87ab0ea61d3409587232df6054c06396e11e5e514c28290c70bfa4894644849328ee2d5c21083c7179e3e84aaa94e911165cdc29986e92b16452c45c88bf27e6242447f869b0e22433c17f9048991332241fe8421078e2f3c8f3888b174a453c79f84b7185631e41fa8bae99133224aaa8f3f096e30342dd8d88ae6f2e9c2dd8c46a90716fc2e08c0c82b3085c2a68ff902b130862138d3c979f0fec7254159842e15341e087d502b6056408c9737076a1ecca128c2105d6481466e85b1179e14042774bcf8dca53a45e74c21842e15343ea815902320ed4a12843b0f66044c07b815b018e1d6c381800d184248141bb9482ae6f1ed482c5729880a5cdc415548386e64894028948307e6179c2824ba5974a16ec61c56e5867603ac0ad4ff9822e0562610c60119ba1f3c49f8945103e20c49188c2099bb10842158cdc99cf18047fc861e979f33c42e28bce991333cc673961f19115b8630a811728a5570e2e085bf17a1568e7a384ab1eb5565620387c0a783101410f52e5838e4aca8fed3c1042d438e40f9084a1bb0ff492d50db9bae187a849c5bf0b662be282dcaf915a2587c5184f3d8bb217442484e4ba5ba087a0c5c18b25c9249e79b829f21b51a1626185da8b7303f4ad142178f6a085a1fac41f29910dd620f920a85af248429042bd81fa565210bc3c1124e0af43428339065e085c3a087572df61cfc16b8521011a1d4c3a68723076a10ec1ba8e4b07ea431c2dc43f58a420cbc0468f6105be0fd486395c29c970ce43a087570a420cbc04687530906392c849973b20b6222c8a79741227a47f479e4e4b8a42120c197808d06723d8406382df07ea2d5ea3b975116370ff41e39183043d0fd686e955486eb0d84725953107e90b5e2088211045653bc16b8375076a10ec1f9473f8bda148a342c3c1042e5b9439f951d0d0a4a04b70879f20b2402c2dc468587821f5410b96e50e7e54745ab82172dca1cfc493951d057a104439a89290e361ecc2328483090e13bc3d583b50f3e1a14046843b20b22c6c9028e3304de0dcca7990e32df248cab72c7b32dca0af2b70c54509da1ce429056598c22169ab27c5eb0a4958f60408490abd3007400980f49f3b3e74310534d8d6e199a849c5b317212e5e68b961f1a410d5e12b835696af2d5482c4b1b96b616ec58d4b27a18e1242371c4b916b10d5e1f383570dc516e62dc8b270b762e5a15ec53f05792d562df934c857b0f043d983b50f56085c39182bd0e6a1c6c3a093d11e5e547479385198b822c6a15ec9270faa0f043d9879f076a1eac10b87230a425bec95e8b570e9a0cfc17c82bd16aa3cbc28c90c70a0a570c9ac8f3f21ba5ca2797c36107ea0df4912909296ab148495e84650e460d84b1e8483090e3cbc1fa851928ee0f1c445914f16aa514ca8185eb2ad64374ba7866696ab5cec5aa913d1e7e47f60f391fca1bb3cfc0988fa096af148495e94212a3a1d6c3728f2716ad3ef61d685a4924f1ed410b90dd0e7e185428f87ab042e3ef486e89270e82104439a89290e7e1854232975322b64c6c1f0808105e65b8498649278e7e1ce4b2784ef0906121ca49874108221cd449496590f3e0f04342846d29e64c6caf496f9124d4a16867928508f9570e2df85b319ed56363bd826f0d1d1f9e33382b90fcd54a630091e6a20f0fec8f34f0d9e8e3c347ad4fbd8c2a085c7de874b0e6a148a882c40522e1440e121833ea0b70f1ca3b4fbd8c2a085cb2e8243067e085c30a965d0486437438187390e7e1eac1da879f0f6a0f049e8951d20b63c3c7938fbd20b212ec5ac50dd842e595a7dec49309de54a49128f252b1643dc79c91032202441c7de90dd220a04c402e8673051a1e245ad558ba8ee0f1c21088058c022012921c169032d401e2f285049253094480344798bb213b210bc2170e82146c39f87390e6a1e7c3da892920b2415c82d8f0f20ba418c82a8f27097219ac2c084788b7317142dc50b588ca41862f6851c9e4f3c3c82d82a3207d121624286b8861b12cc8914217861a418419787570ea61d343ea8411042e03dc391836107820ed43d587b5284a3c9cb1a973d2aca5d5c0cb90b507ea0e1c03e83e70a3a58a4ac585fd28ee031c1e3888b111a2244449914f103e203c44492310c425634610852b026a023c0ba8bc29e4f0c34830832f076a50943da87ab0f3e0f043ab87530e9a1f54208821701ee1c8c1b08615023a048ca5195652ea6570cbab838702e247c40cb924302d20f842d4958b018e0fd4a3b83c707fa2234448881f101e45c4ac69751026a023c0498bae87eb3c9c1fa5757a6b20b7c284575381e21a142845729896e4d362e08b26a43f18f4a3850b7ab0e08a2843c6010c4142161fd821e970f2e1c894849b2265401e12a82ee9e3b2e1c7a38f0d89323d3a5c3c4a709664472186c3c10faa085c391853f20c21d343a9830c87eb420478b908d0972401a18ad3590a110c36a5e879f0f56) (q (ReplayFast.packedGroup 6 0x23ac3b1878108fd3aae1518e8888ff365c23f84df1b95002635086c111ee481c00491e29bcf1a843bf87a908ee11741f585ed0be23b5c75685a50cde379c343868b1db23b7439286d70ec61b0447c88f72546481c12588e51d0a132c70e4de78cde0fac3de87bb04a2199c4a68ed91b9b54fc74c4dbd914a11aa4a6c7250dae25345878781266536a62b78ea09b4b3aec770856f1de11ea63d487b31d49337e67d870b19bd123e1f783dd091d1cee39d84a109363aaa39dcdbd092a36da1f5c3eb07e3124c9ac43eb87d60fc47208daf093638ea353c6a70e751ea617585e72a7e553c28642eb8bce141c17585048d7b5df46dc84991b6d166e3a58458891f052c0a782f287d70fac03885ed07e2147c1f8849307de0f742cd80b50296053c720848f093238ecbc092248b37123c10483f109264d64bba448f891e394c1f5807107e2124c2f686812981123e1f580710bda0fc42478e530d4e1492247c3eb00461ef43dd82510cce1a0474d43eb80960fc424983ef07ba02cc05883eb08c6193c32b8277091e4cf40a782f30b365dd4a468ed71d86125c758459b892646d21f5c493009602c405983ef07d6166c1048da4891f0824247459ba67a051406243eb8096124c05980b107d617c4128802f0d7a166c6d2933d0f5255bc0fe816e9b4b124c1f89359091d248e25a849d1d85166e2f38922891f123c2cd8ec1092a3b322cdc4a9092e3af2247cea91d56127475643f18926179c1f8848f2376166c491cdfd123f053c47ec1490a15166e24983f1091e46ec2a0859a8f530fbc1ee827304f21a1c17946bda4f64b1c0b7459b89260fc42479789009601dc05982091d2612d474c43f187e25e1c249859b26b23ac2271c5e709c65b7c285459b87e2124c25c84bb0b361afc35e82a326b23aac7568e8d1cfe54fc3d287af011a4af44908eb31d723adc17c8313071215fc3b18eb50f161b5c491891e8b374d642cd46918dae1c94378459b9d563ab43488eb71b4a39fc95e89210712143c2bf859b1d6a3ae434987a90ec623f26d2c6990a1e3ad43d488f7107a4d4c2888de68f531b0c359ceb32a7e3a32348c7a91d75123e1f8849326b236da1f8c4650f7a1eec1288da90cce123c12887bb0f7a11946d486670d5e1a442f685e707e21acc9a69789095612bc259866f08b6124cbbc8dc11b7a36c46e68dc90a22369417f8db504965dfca9f8dc70dae1c4448592a30ec61ebc6e5577984a211941f783eb0be2012c8dd82772ef249ec963816f005e038c9f057799d9a053c74c4da9af1212ac25784b308d2124c6d48dbd2ef2012c03b91b5841202ca6d4c68b0d0e19bc22d8511236a016c040808300ee36a46d88dc11b8e372c6d286990a1e372436b82ff2f161e946e6578b84961d8c1c88647108f211c14751b58d0e11a42f391b500a214328dac6490a221a1c2488daf08ca0fbc1ee8251237646d4059814f018a0bcc017818b04e55e26729978784a21a04b6a534d8f7a1eec232934ca4131604904447b88f6026a9aec05526b95e1627a8dc6834b06943f057838f6a1d82bc0c4f505e54b5e99a92d68cb7196c91556d58f7a1eec23296d4aa7f1d3ca9f4033806604cc04c553f8f7a54fabbfc7bd0e461c946e3953f85c254fabbec4a709663aa2361c66b0d855dee76b84a71b815de6bbc8ead09563b32bbcc4af096a3aaabbbce4d096a391abbad7750932128c75657759d8212bc75457738b9a1692bb8c1f7247d5dbe7618eb10936371299cc66f0cda3ada29cc675267214e2bb6c66f09324942bb5c40f04495da62c086a10f151206036858909015d9e35387390da55d9639386d705921bc2908c45724215d8e1be925c9cdb1a6473657619e7e0a941519026aebf53448ea82aaad2b05fcb4a9614a4cb17dc932575d881a0ce422c575b8e16205abacc52f01fa569ababc5592ea71bf43ae5751883e180c8f3574f880e1bb46f255a78c06569aba0c6031bc95cde4468893103e455444496f9833e4c22b76c17f29ae5b968d4958aa577183c21991d0a26b137c99e512b80e6012495d5121a2563d4c89084b1226944aeb728f5d093644aab72c497094a3d2ab70c49720e552ee01b94baadbf0b7c912554f85be553a915c6a5245509ae022826a9e370b2478d56bd87fa567aaf6c88d078d562e2d994cea86f10843029437078d56262fb939aaad745149f95427829e02c27cdc6030c423e6ca6d5253a4a6509aa9ccc1f0b7e3062a81d5a90a49532e67d8bd701222d7a383c4330e0d531e0d4842505a5469e30d91a72611531646f9457903e455491894b3018e5af29fbd4d7253a08d29ebd4e7253a53229eac34d2dbd495e2a191f6a47b5b141e352018c020ff421091e6a3fb0ff48f2c6ed27aa534a7d0d6b104b640ba79dcf9b0c453cbe9f4877727ed2c9e03d91e4842f2c9c29041598856526a061c159042e15347978457066a1d041da80e90826054c11581170c7a10ec061491d923a1e2a797c21702b203a48fe4e8f854a4802644c21124ad2e9621295388ee305243b84679808219e25abc40d298d265e08f95ec917f0d74b7c48678546219a045c2a301151b5621694c48a67109ca6544858c12515a1abc427247905660ac82170a9a5b920acc3b5042e056419a87530e9a1d043ea83c10a9a04ac39183610f561e7c3da93d7117e03dc08b8113021a) (ReplayFast.packedGroup 6 0x37662318da90bee2bf4a62861e9bab375457e86311af9375629384090c46237c40f96eb2c2a2acc1e089c29b9b118c8354dcb99c6170484988df138618842fe860328f6070c5184da988c651c428386e5018e369eadc94b29b4b15bc2b895929afb118c8394ce3a2aa207c9848a658ae6535a516c46508c612dc252911a929b1544a9e493d9afa12ac452490987464bca47dcc3502fe2f32472c0752569226e02e8131097202620d3c83d240e069c96d484d8e5633ea41bc063006e20da3e3c6710d891ea605c812d11351d0e20794028d73101c8bb468b8cea28b22c1c68b211a420424f90768b0316047fb858520f916062c1858120011ad635a8fcd0ade3f5235ac5730ae241ba359c15f241d1a2e3459083094641d2345c4b5093a41e204fc495013e538a235c4dd0cfe23ba004c46b1c8e002402c868d239918fe47d90ce89c7102442694b2899318d43ed446b8012149c2718e3485d71c9c95740098012149c175437f86221cfa004c37f001211ac76187b31d9111aebc38e5306ff0dfc2358e46891f01cc969446b801239042878e5687d70a8c0308e6c86ff391c247868b0d2611ac39286d70cd60fac35988f911ee46b441e89091c6a0dfc35a84c91b6e372c51685751b4618fc6d346b5a5620232264c37f235a11ac33583eb09924d4c73f8e89145a15d46ea8dfb0c7f0b7cbb144c988d60dfc1f586b50c7e092c15184c886ff1eec1bf46b58a2237b2264c6930e4a1b5c3b784c90f4a1e7c6d244c98ede19ac35d86b50ec64a8c52b8a6509921d5c3dc46b58a2237ba359c46b0cd62532345c0090d163aa4748814f0d66137c76085711c060e142b78ec48d67012c38185ed2a051a2e1d68e348c7f14446f1448f8012390223fc8f9235a37da235c47f1c690eb6266814f23750e6e034812f0c7d07de03491e28013002417541458da254f2004c3eb001205143e3869703ee0e1471d91f50ae223dc9038f671be20e6c70783ad245e37ea1cdc697241107de3e38697028a00242d887a908ee0fac99c839b1d6e1b1c47b92071ece38642b98e0103ee13ac1be847c87371f1c0a2800907361a5c1f5856f0ae2372c70681f723ea388c47b92071ecd051600487a9028a3ac423583850ae23822235c7a9028a3ac4004856f1dc9051634b814500120fac2358db7054639fc74686b92a7e3ad475990cf11ee481c9488f671d720eb470c446b8f7611ac1bfc68b06fe1df2235c00908d654fc6d4446b801236a4004846b0ade3ba2235c009028a11ac2b78eab1b9511ae00486b908d61a5c1f5856f250a3bb2235c56f1b95051605b87a9028a394a0fbc07300960f742f381f72c8a47c40a5822a828b00240a28eb70ae2383402a837d08d61a1c247937a828b05143cf8ea5029e11ac6e64145828a0024359856f0ae6386470081fd26b91ace004869707d63d9c45388d50ade3ae473f876307225da20a2c00926721a5c1f586b3028a3d9c45388d50ade15cc75c8e010ec65da41c4960d0c9201520a2c00900960fbc1f281450ade38620a2c07523360e9c0a2814f1ef6549a359c69700120fac35a83ad0d663d9c70b922305ee38849538dda8d67002434b83eb115223fc36087430ade1aca3a1c7250ade3ad49118e8c8d731d0c1f14009801239843d280091dbe1e7c770447d8eee338a235c04b06fa080c018d6ad03350026004846b1c761ebc39186a10f520fac35c803104022394337935d127a372c6ec88f7240e11f26ecc723129b0fac360447d8d4211f249ec66f0e461a842ba86c111ee481c23e8da691cb1ea439186b904021ebc772857526ba382235cce5307d61a8433786c111ee481c4728e1488d73ab400487230f523b5c35c8dc1007219bc1f58e9908d654fc3a191ad1db23b6c47c90ce801300243da8e4c8d73012c756866f0d420fac05b8edd0d8223dc903857511ca381470e837d2ee10f8e3de831307c500c602584df24f5002600487a91dce3b847778ebb1d4a0fac3de80310c921c8417c83131d1624f41518dcf09be08240f840318cde0fac0188df7113246b490388f911ca494471286b9129a583c745494d8546373c0a7919a8d731ef43dd801b0096489c6e782a31d1500c6018803f04ee0b7c6ec40098f8e1ae400487251d4a54fc77540098012192435c894d00aa37367788ebb0aea384202ac055269125363e386b90d420fac1c28ebb1c2219bc0218dbc8d731f1c3bf87030f5211dc00486b90d420fac2f685f10f6a3ab42d2866f1b9a3b6439286c111ee481c4728e1d00fe0e9c8eb8e050aea1eac76e47c78f52394a004cde700121ebc12887bb0f7a199c00d82790f52394c1f5845d0d424ce43e3837d1caa54fc6ff8e8d0aea3a823e3c725129a1734581447faa7e3952004cde70f521a1c0048e550e4a11fa0f8c14f016900263d48de70d161a1c32786690d420fac1ee85e704a200247718eb31dd21b0447b92070aea23949538e0b1c3e37ac02a81fb02ca01e401780bf045647c2004c7a90d1619a4350845d07d61b5c0048eb11d6e1b043b188f911ee4a8c903824b11ca39fc2658e1880131ea46f3868b0efe149c23b83eb0bda17c400485af0f6a06842e685d10b9233ec6cc8c1909961f1c30d8e8b1dce3bc447082a30aea206c0f840098d1619a46f387a907d6002423fc7b51dcd002636b86a108ba1b0447b92070012))))) (q (q (q (ReplayFast.packedGroup 6 0x4fa455d4dcd842e387c23284630c3e18842938dcd09cd38962ff83c7112622242d9861e9b9b424c23284630a4e37343e44e23912a0f1a70fcaf92126533a551c3fd1c3e1084222846525ca22341e0915527d22a8a70fce1f07fa379c155888d22aa4fa4710c3c11585387e30083fd0556222c8a593f30efe382270ec60127e537e62fd8df89bcf17dc6f34e19a83a258a708c32b2341383e8a087009c1b08cc5004a9f948603f454f4e0b88664d9a702c1c30b4d37e611989fa9bd710c490c44978036008c0584217842e382c24e84971bd638046fc4deb842e382c25184971c0a124c32b864f08c637ac8364e0b88c6125c2329066892f085c24b84af0952119470090789c0b085c23284632dc241fa701c5f90c6d37e623284631bf2447c25a911a9bf3128c24e9124945b178c114421788ca41dc00d8023092628b40588463042e380c0a79101093243c210bc01b0046124c51680b10cae193c23186d3042e124c32786571bf21b4a10bce0502861cf410b4e05a1ee12548784df98036008c6fc8a2c9c07380c8918499226d380e24f8495225137e62a680b0970f4b7c2bc46a18d421202516c46308ca37e45c384930cae193c369846508c628b46fc8b870ea244825c3cb87094a12ec258911e9bf328b47018df90ea2382c23284631c0a125c2518f489bf311942319120945b28b46fc4e0b88ca118c7864e039c06118c2328f1d1eb6124c32786570da5380e32786570926119470584971c05382e23184650926195c3278f431e8e128c3698f489c131194233900a9c0b3d0c2578f509c0712bc3698f509bf311942318df91e8e3d3c24a8f549bf311942318df9094212b488e4df988ca118c891849b2259281e2338601084e188446e914b271e1f34503877f0ba2499a6fbc603084a3e726e6c6d109c9372e21c915a8c5317dc11986270c5214f46e58dcd0ba6379e29e91f69b9b189c50085f90cba195c23284670c1a17d4830851f0e420c6471a4dcb8c4e08cc9f885f90ab628026bec5f728e11d2e30694a28c5f1d2c3ab82ee8c5b18342fa4629842228042a785ef0bd237e2313c46508c6189a119c46508c608cc6e586279afa18a43138e511c7e1254315462988ca390424c84951c02394a313cdcd1afa119c314862f0c4e18b42fa462f88ca37dc70085828c53119c314862f0be937366be846520fe37b424b862b212d35f66be846508c638ec83990671c7212746f3906a9b9708cc24984650046006c2318dfb1c02372c833906920da129c78880b1029e414a6e5c2331c0637ec24b8e051b96237c3118dcc9c0b08cc70184991bf638042a090829c0708cc24984651bf641d4700907909663c4c2328023003602c40a790549c03124c32b864f08ca380483a8deb20fd380670084971c061edc84b4e039c02125c24986570c9e1ec46f590809c03124c32b864f08c641cc6f590689bf708cc23284631bda37c43d88df720ce12748354df78952125483b4df188ca118c6f89067093e41b26f8c495095641e26f6c46508c641cc24a907e945b28b423284631bd937be25996069bdb37b47a1849d1e8937b625484971e9928b62588a2c9bd71d4436946198c32535a6d4c6bf01261cc409c870301ee521a6d2c24d049e2192318c4292eb114e619792fe846708cc29c8da91bd618c4b758da5139637bc6f6821908ca00b400d846309ce02ac4e8819702fe3fb26f7cdeb0c6214e411982191bda37bc7e785d922cd37be0bf85d913a137b66f586312dd6272c2a382328c5718ac7228e471bce422a318c631046537ae29c90870466118c46f881f22aa48c4a5980c70dca545a6f1c5471bb136a6119853b1bc535f66d48d7d08c618a43178e3b1c7245f26f1c5391b53118c83446318a9e36a229cc233081218c429c8dd50b6217342e985d9160e27442b28de29bcf18b4313917c9bb3119430a8dd89bc758540bf8ddb904223142bc4dd9822e147a6eac6310b62376446f94d08a7308cc31885b10a4e102410c865d0cae193c016801b0cc2118cb758dcb11be37542ec94d1032e272c4e8812b2c2a05fc413893929661b9497a95690dda14e402282771f8d37562e986318a4e119423184e50da218c4293846308ca139c011801b1baa02b46ed8da98bee36a26edc5270cba195c32786612ace274432e86570c9e198423194d9104e24e4a59918f0dca4bd4ab44dd58a4e118c232863109ce02ac6d485f71b9b5bac4e5c98902e62b0a318c52708c61804a62852708c6119427284e70c3e18c436887c98b662c3c2e0852f139602aca4c46318c62102440f91552df118c6293893f08ce49a43e48f94846711946ea8afd046625ec31885270a5e3764581893f1b5218f4381871b1522180421587ce8c63375457e90870c62237c6718dcb1b993766293846328ad18668c994b28467375457e863108c608cc8358dcb11be18626e5c81f22aa535c2ba93088c33188c30f85271bb508ce6ea8afd0c6211942338ce30b82424c6e5882b1386149c30c86110a3e59649cc80f7034208cc5184dd58bee14f46d446318b623752315c6311cca18aa6eacdd51bb6378c51882130c5637626f1c6030a7a2bf26edcda90bee37663008afc9bab37642938dd51bc618ac6ed8afc8c5718c4312862b1cce45f26f1c5271bb62bf43188e649bb7187c8d388df103e15d4a6b4dd59baa) (q (ReplayFast.packedGroup 6 0x38340a384630bce1b942868a3d07ba008c72092bf045139062318e0d08ca1af453a86ed0a7e2c0a70dc5ed028a521a70cc0b10d7938360a290b49b530fbc6d44dd5893e12e47a14927924e40ba6e5c7d30c7105160a28d7d8c5207ea540c56503023cba534c43723a12836719917d07ba0fbc00482ec93eb175c6f349dd8b82270a39ac7d50e850c76893913109363d620a2c145063a118c4fa89dd2e9a1cd439b90fe8a271194231851293eb08cc0a28703102e108421389fb077227d2289c0911e96144c7a949dd8a7e0c720a2c4630a4e2834282974d028a08cc293870308ca376497b89dd01ee574a4f5c1151b950516293831d0e06257429582331402051438d85b11d6627aa50dc5b1028928365068dfb063a1bf437287031afa2a046ea8945106224fc8aa831d0f86101c50d896b2cca1c6c5344dd58c020c74381941d0f9e10ac38d8a1e9afb27944ee840715fb5b34a0e4a0d863a1b9437e8dfb141a1cd439b880915fa2a7e54f87c295fb0c7437286fd1bf6283439a8737101224b48a5831d0e0618043e7842108561c6c5474a9f87fa101c5394a0d863a1c0c4f28601080e1c6c3e189eb125a10ac9e54983903e4f024aac46314191cee20f94d28a2712647af431d8e06197432b84630e42144c706873b063a260c4aa81fb0c1a471c2fb8d7d05ce3a4c719917c92ab290c2168816863b1974289864f08ca118c18e895493071974327851308c611944aac95525ee25ee380850492ab144c32b865d0e42193c23181190f93390454f431d8cae197439085131c1a1cec52187c9063a0c6c18c95b68f93383c509846508c64bdc28f85070c1a03ac0fd8dd515f91cee32b865d0e42144c706864f08ca1cec3068d7d0a3e0c7418d83190e02383cadb8b148e771cec0fd852f0cae197439085131c1a1f242d887030c462374471914b0fe2507458a84632e9a1b94397473b8cae197439085130c9e1194231873b02324bdc283850501d61c0239dc7030f92197432b87210a2638344b1842d0c121cec0fd8e19128a20c444489550bb22bf48d9897a92ab16c44aa862329922bf42e689828e7738344b18465005a008c00d84630c1a17dc2eb85d30b92147c4aa897b015e260c0eb8319035638cc8be873b1c3536a600482ee942f10b46734847908e22aa289c53d0a251af635e976e8a27195c32e87210a82144c3e487030a4e14ec12181fb0b62188c46e88e32296203c3f88e191f3a090c2328485148636a450b4f9d88ca12145184a07940e27d27a3c00907de0f7419582ee9c1f118c2fd80f30a0d383623286152d3937ae1958dea8f931c0c32e86570e421f247078e0c9c831c04ba64e0d8486085c5818a31283a24fc8aa91410d7229d23e4c65d0cae1c8410b8e0d1bce1194231853b09ca390408c87470c22118c23284e509ce379c0fd87b3212e1f248454e4183f61ecc84582331c812a7e32e864f08c628f43808508941b17ec506498f953e263a78ec3f705553c661fb97032a0d3c361fa8ef1a2a25202774cee913852ace9f48ab29be337c4232846320d241d424c90829ddf45448ed4eedae9e2792775c1b520053ba62dd8af89dcf0fecba84ee587fa5d4275cc4631d7241ca76ec2331425381611989ea92bb08cc4ae4b158466277257ecafd131e14ac5814afd8a5e14a44bd4a6188ca118c530944f09322bc62538f4494c31194231911b1bde44ba4e8d61502fe437a4e5c29f205d262621493d68af7096c1a696b284f7119423385d10c263812100d6b9279215ea0fdcedd139607ec76e898914c227440478023003602b413d8af107fa2c541008421087e223c40d81f50b62085c57e8ee38da2524a583c5c3154702540fa47a18eee3f520fdc36104f62bc4100864f0cc22a8c76185d115fa1df458387771faa07ec3d04a8188c617ec2ac8a0d81d2141a13dc233141a103c32e86570c9e00b400d8661077e2a0413d956907863b8c073819b04493b8e4c48a610046006c4e880ad23213b863be8ac38eee40e213dca61077e2a04561864f00360b0413d972695032b0c1198a0d081e084458a865d0c9e00b4011801b0cc200a419e83330672112c4c482bf150209ec530825b1c560fcc1af83b713a202b40478f0a962b2c5476ec233141a3ad623185fb01d2511258acb151dba2a044e583610036193c13d865d0e021bb475a90349dbb08cc8a08a0c8d6b1ad47e84ec98a82056a75ac25b14c108061008ec91d6a2832764cec90bce178cb474ec9840227440b881811d913b362fd80e904593b26a778ac29d8b17eca1a4e2189363c62100caab1c420d84100864f0036118c2e885d90f5e2c1c57e87a104f215d41b4902a8f4311942318fff20de41ec24c8589213a1e848554ec38bb22aaa75ed18322e13aee19e84589d73119483f8e010932428275bd1a90c453ad60bf89d09d6710ac6734eab9cce39948be4e899e460a7c8284aab8c9e198455583611d121df43bb90ac9d5314bc3104e899546379c1e18af1042e2b84555846508c64fa449b88890fb61b442728527210d394655d86209c8325742978a129c7f24b49f44e398ae23f62555caa304660f0c5554e0f8cba193c231853b1c1e5d32555cdf9155645b44fd4e1f8a0e0b9c3804abba752237a551c3fd050a0f046f3888d22aa2a8c9f48ac29547224c444888d22aa0f045518dcd0bfe) (ReplayFast.packedGroup 6 0x118c1fe80ad09ce149c8f34233805a00a42e089ba805b00a48f989ab11ba453c1198df9005908ce0a284650a4e275c28e402d805247cc4d588dd229e08cc4fd8211005a2bd4332898f297200a48f9802d15ea26ac46f9155046627ec2f6862f07de3aaa317c5ed046600a44fd846708ca008c00d8463153e1b94ba685510c5e3aaa332c0291356237c8aa823313f6084423384650046006c231861122fa399c1f78a9f0dca5d342a8862f8ea202bc35e8ae087df08448be83ef0012051423284150c5e1472016c0291356238c40788dd2296453c300823313f6084430b87232e9e4f943ed8a73151e00b473396a2805b0ad4014846712ee26ec332802d0046006c4c780ad14a6023c09c813b1b9e03dc063958e93af184430a898e9357051423289aa938753448ea81409357187c31185fd0a4e14724cfc3f70885263e01489bb14562804574474b88724e2232ec7db0a29195e30989ea88cf195c2338217005214543d88df10a9a1f6a32bc62708cf35f4014846715c2378c0148a2b085a26ec0a284650a8e3e542908ae901ee16eca4444678e96195c2338b030a8228c44e1814508ca00b4011851d0a42184408c81d715f22a440d58ffc88cf1d2c32b8a31028a11942a684670a3a03dc3088ee90791195e32e8465028a151c290811901ee180458a86570792286c76e474b8c2a1d2a4aac61f0b6237323a5c9eb1bc62a44210874b0b36339a3a5c70b160615346ec4661a352585232ec55312a9193e293874a8a2b37b475c4513828a1194293962882830fec14240298282145419b862903f6051432785130c0219740148a3d14ba19824aec0f72c5519864cf86568cbb197431481fb0c9e180431088dd2296144c28a8141028a19849f293b1143d198632e862903f6180431088dd2296144c4ae93e50cc1257632e862903f61b540a04661a29e11944d5842d090a53243088a988a27144c3278a43085a18a40fd86030cba050428a8337028a119431088dd229e452c11b823529b603dca2a8b0f0b12415232ec1410a2a144c0a284650a4e18f49bf8edd028214540a2852708ca18f49bf851508ca05142938521023203dc28e85fd0c9e195e58a8e05229a05d2327d49d0a2b14540a0914112b914560a081450c9e10c419591b70a2a2d5c6fd45158bf603cc70785151419193e6eb8e010a26051432e86570c9e119401680230036198470985250a421844293853b03ae02bc53a89d71486263c5878b030356024477a4a758c5207ec53a8a1f13562a6421694c90b76517a700c141228237ec2198b578282051432b8b5706560ad41dc954c9baf29746eb8dfb8a263b726ebc145028200a451e8b578c5207ec29782991c0929d631481fb14c314bc14c4a5da282050252cc08f0271293e30093e4853310acbad40298282051432b802908620cac15a83b72a9900a60168023003600a414c4a4b9f7e5c9488a4a3d88620cac8ca4a13a09e429c17f8fa493bb03dc233c14508ca119a4cfc0f7028a58ac702494d88665d72289c3c30a25244e07382ec8a2705043ea833907720514232851316ae1d14489894d0a3a18446f6905a929b05043ea833921fd244e2a685128e8b157c4a645138046006c056865702821f5419c83b90e8a0a7432783bf04f23cac011801b015a267c5278a4b27aa2974489851314262962489c5cd1dc51d160a083b9028a195c21882b52a99119e2a685208283050423385270c5207ec489874492cf1014b0a459b8b62085c4ee414192260502289ca590a26259a0a0c4670c520f0c0a0968f03f614ec2cd86110bb6085a509c7b7042d280621694c893cb3ca414f82a521d92656744903c922714fc23347c98f6242ba3a2cedd0c0208cc7764675841e10b4b3d45a18c02244a281c1190645119e1e1865d0c9e118c33a87c90cea140c2338463046627942fd85a10a0d19d6281940504662792281c14508ca118c2818f848b43119401184630da2551427445038b42119c0a284650a42140c09f874520ad140e0a284650c7a118c28286e50a424b84233862903f6008c00d802901ea04a420784310a0619d42d8897b880e25ae6eb94d0929b1b443af474588ca051429080f71f2a4b8423180c7280a04f427487450da22c3c5218a132e5251fa3a2cdfb13291686391850288cf119c281c65d0c9e118c4bd814508ca18f2233c14508ca487c4b585a10dca18a40fd894d126e22242338745067a38cc10b85b10282140c8be85fd0c3d25ae0a2846508c63e124a6c7c32966101c4f247458b420514232801b08c600a407a8f848b430504b4785fd08c65d34372895508ce085c2d8862903f616842958e011be116864b5840721b50c76232846314c21d1418e44678c5207ec0a0846314ea1804203823314025d34b4786e50f8624dc444846508ce187c2d890931c121684b2c4141828a11940a090608ceb25343a2874908b10506314853f0282085c0fd859b8a4e14ec53a8b030c025d3a0a0c5ed0bce05043d88eaa828338341ee83e50cba193c51e81410b361c020a0ca3d1c3638342f384650046006c231850d02823a7433a84931c3119d62318e8d08ca3a6c74886750012051401186971cd63a7c02287251f620a9489a8db4947b386c70685e708c6051c7208f4b0a1a3d0c51e4f4b8cba193c3a787009e87179c8d184fb1ca93906706853b1c36))) (q (ReplayFast.packedGroup 6 0x29605480a5005d29ce940926894bb1e440e3960a94a702fc027801a9487456c518c3d5045528ae038813d257d1b7eaa594508d5f1b7c357864e8b23108430293a10b21287e8448fa502623c82223c135088e087a50dc60913ad283640e892d13f527ae5e789eb09c5281e23780ef0a0d119e29e930b042218342fb85d30b92175c15884670bea45a428f931b02da10dcb4049fba46252cc4f5c0c713bb1b9497649d7885a26ee8a7914b02ea1f3c07b870329a90e0e2fb93e685d301441748383288126ae358831312120a5a00dc01b22b91c1e00d8706931f006c85b4977803654da3f3c01b0fcd258e00d956292ab006cac341c9803607223b4c01b0ed124c600d93049247006ca7848fd803642fa47dc01b2c7d1c7600d871c90ff006caab47e3803653ca3a8c01b2bbd1c5600d95588e0b006c96a46f58036492a090c01b02411b6e00d89308d87006c37a46bd80361c5233dc01b28e9199e00d947c81c7006c0714665803648ca327c01b0ccd00be00d802e8c5f0184045837e8c57127c90e81f68c5304c490d46278aca3cba2eac03700be026a28ac601125a24dc8a588890f9e1ca43104513a31a536a264c89505550f8e19680b085630ac4332437f80c252ea158ce351cce0ac42cd837f08ae1ed43ab879f07c60a8426485150a2607c40fe82031cc2393470a90d31be9145615086990976129c2598ec11d5a143c76d851526a614446f44515907a23dc36184f51db1144e15086991b82128c2578db91b6e143c6e48513119e23e436197848a270a8427a8dc704ce13dc6d144c985421a6436388f911ee23fc467883d0ff613247308daf24ee07c40fe8e1489930a8403080371f1e52ec46c82f9025647621f1ce6705621d5c3cf87ab0f6a166c124837f0a2a13247178e611cb639341f187631cae144c1528daf00ea23940a78df524fe15c471d45138d2a523c52b8cfb0c9e23e2264c5ed0be2132474285132ef6175476044c98bda17c425184af0976132428985d51b71144e03a81f1029e07f493f86272ee913267408e7f1b6201dc02694268563399c33282b106ff1eac31542b18cf6399c1bf86290cca1b6c35e8e2f00c20024158937111f223dc47f88cf107a1fec7c784230f3e39d46d0803704d2236404d834d2e2221dc1cb81e70f6a3b7a158c66506fe18a433d86db1c5e144c31784c90cca0dfc71786990496233c15892a28c5f0dfc31486650cf61b6c52b44c986fe199433d86db0f061af2158ce6706fe145426486290cca19ec36d8e2f0d32002436388f711fe20f43fd8f8f0e1a0ac47698e711b3e00dc13488d9113618ba36dc00905460a9473446bd8cf619943148e670a2a0dfc26480090d7a39c4743867100c20a3235ec67b0cca18a473380090e0a018436d86bd0f3e39d2382c37f1c5d1b6e349800900c24b6c41e88f71d061af43d58e728d7b19c4146467b9b5e19943148e670a2a0dfc26485ed0a4600241ee85ed07ca01c435e867b1c6a115c70a91d11c5e391c72b8e2b00d64bc4394867105420be473646bd8fc619ee0a18e348ccb1454729464f8e0a4a8a314ce670a2a193c74d87b508ae3b442f685e71dae12a425b89231d62371403b804d0c6a18a2327c64f1ccd19760a4928c8c9f1ed4bbb46298fb602c43a688fc8993132474d8e930c9e12d4314464f89923a4c74d80091cd619c473d82a10d321c0c3d5879f0d8e3a8475188f911ee233c41e867924ee37fc70b912b11fe1fec47b883d11f2233c74d80091cd619c473d82a11b3a36d401b8f8f1136236413482af0c5f101c43344c98bda179c22b8741099118ae00486710cda39ca1bfce6706fe38d43a083e286ff0dfc71a46298f6a3a621bfd06106fe02322ead1ab0ba913263da84c88c4f17b42f8929f0bab16a4490459b801238aa28ac7b31ccd052e0a58f328a2723e49b84467803617e4306811d08ce0f941ee91d111ae45741144467803614f42fc82110c1a17d423380ef2496125e0b4917f07aa08a2233c5f90a16141ca258fa288cb107c5e744638a16512c28343c9a3b64544b32431d8a5e479a167c25b059d09ee00d80d92e8908ce00d80e1231107ee0c088fa805351dc0144145802e49ca014cd8f0b6e3042011cbfd2b162ffa00dc01b11ba18a40fd86010c42144c4aa401b88ca006c011862903f6452c70e877f229e051489e81a12c1608cc014827b0776416a13dcec30035085e124867b008a4fd20a2c0290466006c7618a30805308cc0a280291d6a2c52014c145004618a40fd821711ba10848a780290c0209ea10bc01b042e174431481fb0c0225520a2c145005318a4014865c828b085c2d8862903f6008c119814508ca0c74293852b12c6148407b83c8863b124c0a2846508c614fc31e8497063a14121f7c6db0e2221fc485427b93ba08da119cd7d028a119430a851d0a4e006c8b282330c02008c210801b220e281a119c01b155616c400d862903f6534446e88df229645542ec82330f6a1452119c01b04f62acc57c916d271e178c8b28ad0805b0454a3540238052006c0118ae90ba22aaa011c029004628ac00d961f07762b32011c029003609ec574802d03f616cca6888dd2296008a016c01b0052379c2ea862715c1008e9c796531599006e00d81fb1bce18ac00d81fb028a193a00dc233005a1084300859b0b62119c23280230036) (q (ReplayFast.packedGroup 6 0x12b47f34a71893612847f449cb9dfa3bec24a8efe8db71ebc92f4633812257ea2a1c5630af1105e2e189d087db18342a1863286c72194a5743298032009c7d980f4811304ac0448a711489098e523812b2dfe458450a422191160f1a044c4170256196432882530032008412882211ed63db40448dc705420a7c7bc8ef31fba3ee49438f731ee2027c7ba4089876a094c20b82211eda09447b5812b003200841c48a4904c60ee41dd80ad13363bcc7b7809101120d2452a828d0da23de2110c12b0032009c07a83b906520884209836314920fb413183bb149204ac00c802104a202b436d925f0f563c8a36dc99b0256094c1c480910112295436d89cb03d23f247e5828d06921b447e949cba0b2411c1a4828d0da2423236dc2510f5e1ed493043ed949209447e383bb0302266a1b1c12b077200841288dc706920d8c36d83ed1e151b6e1288253204e0a8c819875320790d8e09583b91b8e0d2412986db06c60a7c824875320a11b6e129802104a21aecbb083ed877623ca1b1c12b003200841dd8dc4865304ac00c802701ea0ee42fd82110cb2194412980210cc6095c12882290652371c19f84350db638ac717829f1b5e080c479432982560ee41088363082e1964328825304aa198c12b825114a2291c21a86db1c6a38ac71783490e460f1c73382b111220fb43a087530926203c72a83291ca619dc07b83eb02690d8e1dc812b0032009c20b82f9139603d410882af04aa095c19f8dc71c6238d452883f9083a534c445914f10fa0d8c1f984372cca28521b1c251205208842098fcb06c629224e5cdd31ba23dbc6f4833e882f04ac12884171b9237646e089cb148e103c19f8a5115865d2a6eccdc9082e10d412180c704a609546e08a15234a10b452894d32dae222a6e6d4fd078d372620b8a4495870b2481449cb818e49bc6e0474f84b62b0a20bc12b1b8e372406780c70256094c1288dd907660edc19f8349086a105c6e6813313961d543a7976121320b2481949cb84a609444e59044882f04ac00c82550042095c12880b1040615449a1841713de096c6f68e2b07e537b6a5a94bc882f4d0c20b4dd98256006401080ad1bb210bc2288ded011e36bc6d691869bdb031c8d28db89bb304ac00c8021015a094c12883491b9a04cc049808f137e154436895549b9b094c1288f3f1e161d2478d4dc9825629c600c80211b92373450c8a71015a268c0478daf1b5a37646f4c42f1bc711448c34dd9803200846e2c0ad1b8a3c8a538c12b04a609541d983b714d60cfc1a48a71086a107c1fb843f1116453c38d83291baf03dc0ba4dcd886e0eec109812b0032008405689a3011e36bc8c38451220537260958dc784a640fc128902904a6481400c8021053e3c3c93680ad1f72416410190530ae23f2a6e2c25304a23c3c79f87530691370652280cf13bd36e64c880cf134536de1a683969b6304e4a2e8620864b05cc5cc4321864a0c840904d9fade623723a3c61109061d1a1c1c60f070535ee20f94b105792b3621c916883ff1504285414b83fe361c0a58d7b07fa2b342fd8421088a53a444986e51112142ca8885271b0216fc3114cef835616ec1694b0f822e4c6a568c439022a08f2566cacd19822b4417c81ff029603a48a09662959b45040a58d7b1a3a0fe40ff8d870c06107c222888b229e452c11b82351c3a1f3c07b870303fe361c0a58d7b23e63b942c28527218e36120ffc1ff1bcd28aea7d852103421c0cae441ff8f6a2b343d785d718162e342e98d81012217246c285f91e4642b40ff87772006357c0d5841329de33049bb860f145608fa566d4131d8a5b3c0b884131abe16c42e486271b09052e6d8814b159a1f5c6c34acd961e33046cf8609159a187c2d985bf1b0a360430884831f6e121471f8d5e959b2c3c6608d9f081e2374471914f2296203c0ba8acd283a03dc68e870319de3edc6db8d5f2d82149c098825b218e00147854db799de34746cf840f1f6e46946af96c1018e096ca2d902f0a7636026cfc5fb1b3e36c26dac5bb035610b41694d9f961e33046058db51b0e367c5878cc1181636d46c386032346031c31088e3101e51bc6774db58fae052e0a583c31815052e0a58d870bf2503c5c6860d0c6e18e42a18d8101224a34791414b829636c6a028b8c82972c3c66086031b621884470881b11ba452c8a781e1081e08442168175283a532407b87031b0a515424684831b020ac42fd85c50122164c86381f51eba05c40a5822c9b632c3c66094051b3e2e326d1d45d0271367e21686030a4e14ac6c08d9f046e532407b8d850c223686241851e9b3f180c8a7883111ba2514a0e87031f2a36142dd861e9b3b17349344d7d8c1a14f431c4b0f95b62c3c6c38d7d11be455421993e91abe1854b18887e961f103c2fc9377161e08a26becd7d1816103c56d85c111ae322438394cf1b0935f6a6f8d851afa16cc2ff920c9afb45549f48fb71abd2d5e2b481cb0b512c562dd94ce83ff585c00b81fe961f4aec52994e0960710ccb8447ed8c021fb49f44a91a88e2a44a644af98906596257ac2b501b6047c0624ae987f63af40a048978c1e225a559c5d315652b861fb96e695a3090c6a14acd82ea59949d2941c9567150c31d4aab883e5a5c11a4a9f8842526a100c18704012a660d59638952323144164a8f874e549a53ac2e50e01) (ReplayFast.packedGroup 6 0x25fc208843d0a9e2646210899092ff10f42a783b507da0fec4bf89e313fa1084221888b22964e3c4d98f0d1449278e21083fb0886222c8a5938f14de1fcc4b849c788361fca4c8c3fb04ae0944559955b15d125fe21e854f076a0fb41fd8ad3138e29dc20d96a50fe628d44fe897e87db35f44c883ed13c6283c7028a091c1317048f94e058fa60e0c4ec8e01883e37ee1fe860913af275c9b649fd8c1e155c2fb83830f6a18d24f7c6e52e35278e4f1957913dd278e1f6825504a20f1c44691552e361b944f180eb08220bd24acce2311d10fb66be89fd12b2283c32c8651078e224c4448e01141217dc4ef8dfb0da61ecc3db83ec9c0314bc84349fd9afa27f400c8021015a094c1288df113bd27f66be8991003200843db86d113fa02bc4ef80951e2e4fb42e28a089bff1f4c9384dc984a609449028dc58f6641926dcc3fd2a2a1f026d7c41b2a7535f61dd89f108360f04a9d89ee958b40841c8911895872b0c7b743cbaa760f2c9d34ab3acc2110a557c3fb25ba590a544c1752cbe5072535c1a92d29272e4fd888c863f094c12a8439063d26fe30087ce934f0abc38595ac92f33f1481183692011257e2e089c69297170430f47d98cbe1944a4b44fb9b5e13ea226c3bf0fb210c44bc894b14ce1134522494b880e25e44a587d90862257c5448a47069a096c8cb959492bf25e44af844d84fe1f64129844d21c9257e4bc87d9086628544af8a4892f31f64217825114de2a84526825b089a430a4afc20f08061f6420c834d055e221c49c93e892a3180c15e494b92f2257c3ec894b078610bc2188a8b0866008401581d5134e06a4801494b92a225e4301895f0fb210bc2198419048e008401589bf0f9a50749f287630d361c0c38689cb0eea0f0c0ea8a6b1366252c4688cef2e6129ae12990e507224082525c7031495272e4bc895f12a21f64218842f0866094c010802715422b144e581291495272e1e18745135e2abc2e294c6937f25e43ec842f128a20c44df8aa10786575c4d749bf928a20c4b32893f103e1f6421789bf12e20f0c4d9940529ce27c24dfc945106224fc10787d908320d34b8883c32bae268a4bcc7d908661ddc510495f889a1f624a8c1950eee2afa3ecce3508a51f163e787270c41114e832825504ae114c2f7431f822a0c7a3d8c4ab1f611e861e180ac8e9f1f6493246b584aa095c20685ef9c660fca27dc4fb135d15762fb8d7c89f7061c4c841958a9e1f5c2f7940f0a9e17bc2ae84fb13ea194433182510efa06544d789a30e9e266a0cac02b0032065432886630efa1ad43d089be8abb157492247a18ca200640108493012a02cc23a8ab28d6b1944331877d0f6229222f7c4fb0a9e27d43288019004200ac33185ef081e065435a85d30efa02bc4df847515661f1404887a08f8b006401380f5005606544d78951132236e47b246b58a9e1f5c35a860f29991ad62a783b90a9e17bc228802113ea153c3eb863b09f6006401385ef081e03d41ea865904aa02b435a895f2c9604a428b954c8d6b153c31bc7d72b1117be27d854f13ea094c00c8255004200ac12b8251004e0ee42f7863701ea1ad42f285e30bce17a41f9843308620754b7f89790b52112c3d192050f8a25924bcc54f04aa1ad42f482570bce0fcc21984312dfe13ec00c80270c6e03d44fa802112be112c3e2c0ad2c951ad62f793b70a9d18de2a787d70d6917be4fa8019005625e40cd93ce89f7153c3eb86b50a9e1f5c206825504ae09443e289790c7617dc31b85ed0bde0fcc225892909f60bb24bcc02b13ea00640ca854f0fae0ee432880210cc609442e485d30efa26fc0ed8475015e4aec5598dff12bf27d44b789511b92257a3e2c54f081a0954128833701d60bb22a7c9f50a9e26dc5538651003200ac331877d03361ec22a7c9f5003200ac4bc819b1d8a27d44bc854f0f8a25424bcc9f50ca200640158663032a1df46e287b12ce227ba3d0c96f12b205f43d047c58bf2006401589f51bce066c11484150ba617242d887c512f225bc5358ac492f3008432c84910ca2006423a8ec5131a02bc4bc81810aaa272a535c7d3281d1f163e28a6b150229da3e2c6ed1d8a25bc3e2897e8a9f153c2ad8651003227d423a802b0336198c3be812b004202bc3e98251137e2acc6ffc09124c226ba559cf111df215d478f49bf803200ac0cd86510cc61df44df8aaf0f6306043d046db8bf2495a2a7c54f025627d41298019004200ac1288de70ba61ec40cd80af1be2292452a899b01221b6a538c34705e1153e2a786b58c1a17e49cd821113ea00640158663033615b411483dd0be9153e559812b14e218ec01589f50032065432886630efa371435a854f08e929c601589f50032065432c86510042198c2e485d30efa371424880af08ea36bc5388fd50eee2aba35acdaf0d6937164fa8dc4956719643288dff15661b4a6ffc12b13ea37ee00c8021015a37e612982511be137d62fb850a9be35d8479f9049053e40ca6f6c6590ca2094c128903d20a20a8414f90a120ca4a1c79149e38dda278a6f4c3c314a137662eb85f724d527ee40f915513f537264bf8959085a4f5a0e9c25304ae10dc0e98791075d371e20f953a9b8b26bcb7589909b5f05fc0c089ee94e329c40c08daf012225926d7cefd1df612643db8f0094e325bc4f780912ba9272e4e58a711fd6)))) (q (q (ReplayFast.packedGroup 6 0x219c27f8879111a39bc6db843f20fa06840f381ad00fa090484a844b0986164c6c4462f81ee397475a8f2100c212e409994ad0c5d3ad6150867120c6050c75a907d00de40348538319054241f40378671201a429c8319279215d3ad60269063028601c474e4eb18a2241f2756cf7d0a02428a755c7b721293a7626380b09d37425435d90711d3a13940a78e9f209e3a6c0248ea29d373a6c85d4ea38ae23f5a750c0750096244a74ec4cd21123a748278e9f854240ec05b856f21553a7603b866f2446429c3948693127a3df44798e9b8ae2080c7eb4e998d2e5db42b888f71fae481c2478f6720013a4e03c807d0b013a460f481e71fae294c8004e8d865e4612518c23f047a178c51846258bea164c31285da9073005c00981da8cef19dc13388392ec93a262038e87a2de1f0a742c4210c025ba2740c81f2d7139fe2ab81569cf70bc473bd28b0a1139d62978ee49ce70fec8f64e7187fa52c2736c3fb111622348a7881f227a07948b84e6b8e06210a503c5fb140d39a61fb8f0c9cb7002494d4e57842645ca348c66b0d2137be2558dee9cab0cecbab4e5380124b22240c33b0901123e024848e96af184c5ab41f983f24d720fbc49f03ed31be0a58c6e9b530f746d44e478dee5422720c0091cd137a60048e6a9b67002473b428384960a0a569c4232ac1022e030808a957b084caf347159f6e1c5254ac4232ae12a2e1ff8abc94eb1004b5d4a5b883a36ca1abc60506ad263e209898e8fcf1f8c3f343e987d255ea52ac4092859282621c937c85b7002416d49b3801254c2489c009265d211600490d090871504863483f86b61db23cac52b0a5e33ea397c0f70c831844b4f45c7856a5c3a2c4c41f2e85120607595dc88a703ac178428f882a244a0efc1a1069a48ea0a3c25320a2094481e82ff20ca3e9c19d8143027e051c7918f7f21160a7c03094ad148a42841648749214904a620e843d05f21c8c0ef8129294209547338e6504ae0fcc8328251207a10f432c86510cc60d144bb841514ee2acc1f641298e463994733865f0cb2095412b81df07e604a439090a884d709547338e6504ae0fcc22884528253094c828865f0ca20084013872305fe41947d38129028e422c3938a752149077e2e3870b00d7094c828826b215e077c1c8806b086a1cbc54641dfa006120414781de89030e94128903d04a641442e380210056282421c81d51bd207f414f8f22851f1204397406b84d642bc5458ac900d6077a135c25320a2094481e826b051e2942240c2f900d642bc147c5c70e0610641ea87a3214255d439487252a5e138c1f6426b85421e8c850406b886a10e41fe8251207a094c8288419004200ac03583910886400c44581d5229e07f4791829f14722852035c43508720ff42e3825320a21a7c20c8a2500d652c451c406b8afe094c828806b051e20fc4218845119e2354454878b0902190483f848304a240f4328801908ea54ec83991fd04d5077e12990510cb2008401586630e5e10e421a81df0f2a400c857839115a628940d585850b1226cc84b8f3d20fd1cbe3978a4693372a2c50e80210056077c7758a948e5f171c20c8ded21164194393834109c645041f645c79c8242a472085c7089e417a2e3ce410fb6171c2a787b30e5e29422e3c19504a641342fc943b0f661e7c3da83b50e5e429c848899b149a0e341c8923b0b86296c2e38a549c83391c7208e4d8fb61ed46f34e478cbe196491b4e41a0ca197c32c922c9c77197c32c825320a2236c8264e2da61a147a715c34d2e45387e1fd841f0c063b9c222812f2b051ad6218832b0d69386e1fb831c9c2f030c0b949f193e2033c5374e0d884254a2539c48314e5171e2e3925694132bcc3858a8c8b97172c9dd81c328d214442d542e787aa095412882e701d60bd2397c25304a2413481b82a121350b9e397844f05ce149c2a5814f2282383c5288a1513be3b9c52f42e785ce383432f865911b6194429096fb02a616b470f491b83fa08242d4472f886e0b9c3728e0d065a197c32c88db089e10648a08e171c32149c2a5814f1c361cbc7078a628e5f1c2c99b872f0c02246c50488952415386e7078a469c334c6c32c80210056054c2908e1903b602ac2484e19803200840e184830165385e1298a8d14a22bcc564870b04fe4132706c44f08320f540a1813f1c1938562a787da9c1b095412882f5228203dc08b8e0d07da27da707c25304a21ecc6f84e0d8dca52cc496914f1c1a094c12894e915da29446f387b71be13836a74968d144d2ace204959f06d24f6253bc1d3154d2886129825504ae38b48288e2f26d5278e22b9050935f102422288931112562c53b497f8eea1dcc32344fb8b0a536a0e9c3ed12fe5bac4f184fb135e44fcb76881f156e223446f913b12962a8430181d31441278e1fd83bb1542106cacf83bb1542106c1fd8ab30ae6270a4d1c3fb083e180c3f2d73708890a0613f82810fc926461298251207637c4813839103fa3fca4bfc6510cc61df40158019033a153c1f6825304a22afc3bb81871fbe3f8c7f88a5f05421ecc7f7454f92fe17244f1897f07da10f42a783b513221f4c3059271132359c44d9841b132210444d14e058676055a6fac41f23f9274e12b82512589268e4d191fd13a535f62eb94e4946b155c6fa497f92fe278e21e83c10a9d25fe21e854f07da) (q (ReplayFast.packedGroup 6 0x40ec15282a11e42239482740418d1a0152019d06300d2427c01980358d2e19dc83e403380be418c034909f1fae397c7308033209e022c7908041006a40ec02c868d2652396c48991f904ee41f403d807f1efa0b542538fa5200226ac09681e301390106019904f00be022c7908069213e0a94020408b809a136c10492e88083017c02087af215501068318033209e017c034909f1fae19e441a88130082076c24984a720fa46ac95e8921255a4002020cfd70cf2233c47c80691f5e427a019c069213e3f5c125809920760a841f8866b1e42018402080531efa022c8558679106a20ec3fd803325b242247d28f871d61022e3d7805e8083092c04c903b00d2427c15083f10cd63c840308fd70082017c72e86a71efa0a2c855868908ea130c269907d21124cec040808b00650a2e0308069213e0a847eb8679106a20ec3fd803321120a2c1f546a78496026481d8069213e0a841f8866b1e4219c47eb86a72156472c33c46a780d2427c1508fd70082017c344847509ee130c844907d0d3b09040408fa48cd73f5c020805f20c6013426d928325fa082497580b30cba295c8558fa52002016c7be867901721aca1f8c0992076017c8318069213e0fc40edcf21009a076a1f8c069213e018425384b920fa4224145c4f521460a2c164843e851701a484f82a11fae010413e88d9106a20f4145850f0a22284a04cc3f10131076e2498209016607c403b9089093e41f204cc68d00be01a484f80990546484c7904099a0c6016434682771cbe09e44d98e7d214647e47be935b2156017c034909f1fae026479084db251a08240f8833b109a422204cc66d00c200ec363828d11ee23fc1c4883d0ff60a2c04d809925b20be40f081e302563e94800823b2cfd017e8318069213e3f5c72f909503b63c8425d866b20fa19dc02f903b00b24d6c72d90ab209e19b415192d080bf01a484f90630cd641f433b909503b63c8425d8fd70ce20a9402f92d1209d017e034909f03b63c84152867120c619ac83e86771fae42540f484bb006a46ac0419001041624ac5e8808d00be429c26083112112287c9aa46778d321a4c82790a7010624aa335c069213e3f5c84a81db1e4219dc81d805926b619aa33bc1e91d1d076e84a867720761a7483e8069213e1a5c353867120c61f2445488ff0d8e1b04150904f2446429c39490cf03b51f26034909f0d2e01348318f6720024b9c8cd84d702861d5684481f71f491a7684a867720763f5c034909f20c6013435384c70d3a01dc05881491efa050c7d280b9016619c4020824925ce40040af80650eaa0a8482792232bc6248444e891a8eab295c1dd87e1257a23e49b8904e8d4f01348318069213e124c25184b520fa422434ec077284d19de84a8fd7016e19ae2b990aa8c5313d485144e18cd63ab221fc4f71ef9076e85184f5211101a60349062813b4c5c85340698f9201a2040c4a10c5101a60ed8fa50cfe3f5c84a80811e423abc02684dd11de41f4853845d00d21a7404284f709c2053c7be904f016200ec05c824b00e640042c0815f21910216757867f09ba4c8a040d09503b63f5c01a81e901023e9433f80850eaa13dc26a86a7254a3df4853907d094a4c62042cfa5010e422450f84b700ba41f49528753215d017602e80970fee481c9179317209e4a3c85340819fae42540f4803503b63e9402e8087010a4004040807f20fa413c252843f143e027221fc67f09ee13543538f7d2632429a042cfd7212a07a401a81db010e06841058087212a10fc81d865b209e021414f86a9098a2f4499f84b72111196e7d2805d010e1aac041933f20fa160450f84a5258110fe04390951f4a553c7be812d0cee02142d585810d562ca499f815283b73f5c0ed801300f201c403e807b20023c8483e904f03c600d421f903b20c64b8cb6387c9212a3a4c2528867114248aa0edceab1cbe076c81d867720fa394c82780591fae196c790803503d2129483192e32d8e4cd4433d54f1efa018472f8097025604cc4d991c9211119de26293588cb70b1c83141db9fae076c82792ab20c5076e83182c71e420a7c32d907d098a146c28890a72112076c09f8f7d0cee37cc851465ba0c60b1c79080410cb6219c2528eaa90cf0a7c94a465b83d23aaa317c6a520c60b1c790829f03b612849b9443fa0c60b1c790829f006e19fc009807900fa400483e94a7212a136423a43eb9f0e41f20edd0630482427c1638f21053e00dc0308e6107d610fc26284d920fa4254a5390010c5e3f5c02b816503b615fc32d922b26ea0e2445581e1237e1ff411d80331efa239cb84819683b7418c120909f058e3c8414f8037087e131483e84d9212a529c80083eb0c5e3f5c0b280611cbe398443387f70066026c7be81e11d22239c92481db086e461a433d0630482427c1638f21087e131483e83eb1f0d18be8318241213e0b1c790829f212a018496b443f8482427c83182c71e420a7c1f5867f16b204cc7be805308e90fae25b8eaa858f01c40a18fb88483418c3178f7d00a604fc28090a30e5609047908071058e124c05842c780e2418c09f805305421a6433886c511ee3e1c74e907c848318bc7be9063027e1404851872b05421a6433880f71cba397c7308061006e12e4a5b83eb11f223dc47f82f9119e20f43fd88d904d24b6c04d82c705860d34211886910ca) (ReplayFast.packedGroup 6 0xcc84f8041209e0a8c1508f2120763a6c02580b70412133c26f88f1215641f48448fa50e560e6c7be82df24ba15d41be8fd6808300fc00090710066427c3378041006a40ec1528f211d3601d4911820911e6137c8538f7d21121c9449e4041800241c4019909f0cde397c020892b214e1a4c392891300a23df4452868a808300048388e5f1cc20074009807b01063e9483e932900820b7c16a8f7d1356017c3454041a65209cc13b83730c92192c1858297057e242201fc00120e200cc84f866f007e3c8401c804120c600d46de8e611cbe00cc84f90630546413c152903b00ba428c39290af214e016418993d1002648441cf83a326524c9202ec68705c239f413a801500260ddc1b9829b0616194c15f890923a5010600090710066427c337804120fa0174363867720c501760009071007e3c8401c803308fe427a020c00120e200fc79080331f06427a01ac033006a427a01fc03f20fa01048278033213e0004838906324461dc48538f7d00ba425410492fd03e201a202ec041209e239402e8fd680d33e948448729073500fe8318041209e2484af1807504a600048388771011a265c01f909500d23a8a045c359285501a6024912b005e05a42d4403f811a0be435b82f71f4a2484102859d1fae40040af80650ee23df405c800120e200fc22d8e5f1d424a3481d812b049242ca020c00120e2010481d804b016e42ac034907d00ee02cc104856f212901a60009071008240ec019909f20c637f485180691efa1a2c44c920700964b9c80086991ece425494692fd029e1d52034c033213e01a4831800120e2197474f909480d3010481d8069010b428c040cdfd20c501a6020903b0066427c34c800120e219bc03486c511f246b43458f7d010241f48dd814920c5020600090710066427c34c866f1f5601a6020903b009600cc84f800120e21cac8319089075a053c0f8907d016201a48d6868b1efa0b7caf48fb704e501a603788a323c50106019909f0542010447c80011f5241c2031c00120e200cc84f82a11f59017e08290a680bb00042b89070808346b40204055a45e41f2020c00129c641c201ed223214d00ce3d990ae800300cc01e909f00023c8426e9063058e021410181f0807b0004790803d09ae015402f9063008203048274041807a017445488ff008240ec338849305424dc202fc0011e42418c019805700e2050c10180ac80bb0004790803d09ae422426d90950926015483e869700663d9c0fb90011f4a123c0a1906280ab00047908eaf098e00f484f40018066000484f8055269e40ea02ac0330002427c33f805700aa3a5c83e4055806e00cc000909f252e425404384a500aa0a7c831904f25561aac94c8fa5267e400450f81e70cb6017202ac0330002427c94b9095094a018c23b803700aa40042c081e708f5015602a904f00024a6484f40558066000484f867f00ae015484484d508e9015601b80330002427c94b9095294e1a9480080811f4a01e43174001807a00cc23680012112041c045904f00be41f434b82a5006e02047d2807b00d1000601e84930066134c27b84f5212a3df4851805520760a9400081e10131015601e846d00aa00ca045c03d092600cc34c82a301161fe43fb88cf240e027426984c109ee13d484a907d1efa428c7b38267200207e481d409d807a11b4019809d020f015481d409da112022c3fb883d1f1e0be43fd88ff0ff2233c1518699007a124c043803711b21f1c120906305821c8c39590af2146115c28081530689022e03082a3007a124c0438033008240ec01b837f0136078404584d3212a02660f3900102ca015c27b84f311ea47c2045d0890482287a020c0410065017e041805e80d3418c01980571cbe01a41528913207501a6034892b214d01a602f907d0d2e021c01e84930d7600cc02b8e5f00d242542768913207613dc7be808b2002079c7b388a10ba9022e129803300ae0594a0883a723a60be409087a91f4901a6031803d09a64224806933b09c1017e01e84931cbe13048448059214e1a4c39490631cb640ec15280370f8e23fc3fd889b1f4a0c4404640599256418a01ec033007a010481d403d80be413c01e8f2100d201643da90ae80b301640198057212a022c800931d099501a60f08e8f07764af483e405f807a3c8401b80590066458c855866d00c2017c0f08207212a12ec93e937080bf418c01e8f2100c200dc02c803322c642ac33686bb00be425425d9371051a23e41c487b9119e115c083826880bf017c01e8f210066015c72f8e6108ea192403484a7097241f48448597092101a6019805727ba428c01e8f2100c21a6402c8e5f1cc22f4404c806909ee13cc0b48f7d0c4a099c83e8835034e059480040999e42018434c803700b200cc8b190ab0cda4224120872b143e490202fc03d1e4201640198057003e017c83e807d23ba01a40cb83792112287cb6786e2811712ec0f38bd080d3015c8ee819706f213dc279822a80bf007c0308699006e01640199163215619b42538bd100be42240348fa500f240040d3883526de4772034d06300d22d64096843e80d304ac0a688371efa0b24314405f8d3200dc34e403d84920164019805711ca4b9c95a8203209e400402d807100ee02d47d2907d20c611740f8814921123df424f81f7017200f45e888a3034a4a4a02cc0330082))) (q (ReplayFast.packedGroup 6 0x8407e948b1449008633186510cbe1964709825300320084128899b132a1d1c05840998896026205bc3390666291c50a8a45055e101c07e80891bbe37845268ad3103a51444ef840f02d1027e02a843304d50276067827f1ed901ae9da93e880d30d34432405580aa027402f8253003200841289051207a29444ca8ded0542428439e87491fba3ee431e850480ab017c1fe8069065e45041f6806b148e10749ec80552b3d01ae04e8251207a094c8288019004226546f682a1211642847ee8fb920fe027c839406980d60ff404e805f00b2022419f80b700d2106c22293d929d2222c446914b020901a6128903d04a600640108a4d14de096c4ca8aa100d202b2082c6e504a641441fe8251020e04141c68e1c820f094c00c802104a229144ca8ded0e3602b41048107212d02de044825300320084128802707da03d47bf8e1f1b8227c40678a19132a106c4d7843928ce02b2035c09d00d6016405b8a7d02e62afc52f82512e5502de0358aed00be065c02c409d80d6017c02c809d15da02dc0cbc32f153610740b9953b157d02de035809d00b2017c53e87530032008452f81730112383c55f8ad7015a096c3cf8990813b017c02c809d0c021d5c3a080b70a562b747ca8ae50b66187c3f688dd154e452c9c783b5159102de3ab875304a60944aaa8a50813b0ff4706805900be1d5c3a687410ea61c8c123852b016e10841e3903123e653a4445809d0fe60fb4083c65100325d3423a8f950b66257c0348777156d02de02c852b07fa017c3a98723048e0b0421094e9088a4f64445809da29619cc30087cf1c3a1a6c36b82eb0ec6240c48288eb11f2117c23086c11c9e2212035c06b0a9e4ffc02f406b80d6017c02c8107013a289c4db8019004200ac2ad85c9015e2b7457281d70122590204ec0b70bf2017c307809d1b95041e9f6805e816f01ac02f805913ee26dc00c80210056156c0578add0122065caea409d8a92017a035d3ef00bf01ac02f8409080e283c8a08a8480bf01ac02f8b11013a2bcc2a7914106920276035805f162202742058194813b01ac02f8b110896027202fc06b020e2bcc02f8211081e02dc0b4c44b230d017e035810715e6016412a8251141e05a40d2832b14c62a740d380c705ea1b9451087c304fe24b456d914f085e254402f8a3e834f094c918881d229e254451f8213086618548c3915b0b3638bc07b829f088d06960358a0f00b2006401380f5150a033c6e88dd3230e113c7bf416980d6041c2288af2820f01ac02c8421020e2b6c222888b22964e3c70686011616149c29587cf15fe05363818f94820f01ac02c8421088a222c8a594e927b219cc21e8617129e094c123808905821f6c3008e1d20a21f3c3b186a3255e1b5c8a341059cc640f49c890a48183374c6f1406b81023934060808100b204142ae825d0a5e422c6f68a51211637b4128903d1cce399412990510cb21944331825707da04a4035918705c625dc1728f7f14ee42941338ab3106a106c41e83c70512224434c869f278504168a080c181020d2202fc45700bd02de22b8e66813b02748c387d71cc902763eb8e668103112c04040999bbe37848c3408188ae09aa02cc05912e6112c2288457010102161df8194810325940408e65230d0206129801900423a2c6d9829f0f42373a02fc2530032084c8c385ed1d1636cc8e8829f2336373a02cc059084226341fe8441111a455404083ed231e017c4b480838822074a040d14112d2018e376971a80bf0ff4220888d22aa5c6c40f825504a21b94376896905ea4504063923107d9016602c833912d22594199896d0896114402f825b077e25ba02fc25100be38a48c3405f84a6390413f83b912e1016602c896d065e018c4b489650032008402f80ad00d225bc12d896f0ca2198c1288ee080d3104c0c883292831018e4b289730032008402f80ad0782074a02fc25304a2383c4ca405d8c1e15546e5405992e6107417c83fd088a223440f9155067e45041f694d7261201560b8876f13a6074a022cdc51e4d010e1fe96a480834af47de403d86560ad450440398d7e024c25f403582be01943ee403380ca02e485940018066427c0009071006a12cc79084ab211212bc84a8493041207c483140358066000401e90711e4200e484f847f00660004831803520e201047b4909e807f28b48e8403da0c6010400090710066427c3378055214600fc844872b007a1ec47c08043008a3df47eb903b05be0df4865403d8066427c34c8693007a413a01fc041007e00cc84f800100b241c202acdfd207601748539223209e018c0009071007e017c855856f212a133c02a405f8e6e000483880410d064664160889e80bb00048388dfd207601140208033213e19bc3498fb10066427c0009071008200fc394908900b3137c0a784cd212a3a6483e4041807e00cc84f80010082428c02c90a700ba3c84034872920c6422426f8e9a80bb017c8278033213e397c73082a520c6017481d40698082428c02f904f007e00cc84f800120e201d4034903b20c63a6c26784df041241f484488f31efa4d1c1cd88991f4a481c18891e3151e01b480040698082021202fc033213e0a8c1508f21010240ea02cc033213e418c02c904f05460a847908dfd207501668318033213e397c730805d244640ec1528f208083418c01f800120e2) (q (ReplayFast.packedGroup 6 0x2ac0a943ad841e118422f86091456220407b882b02e90eae2418a048747118422f8e230bc10e7e2418a2a8737286c445438b8aee22d21bfc46108ba06ac2c64379811e07d216cc2d910890d8e21082af07f20d8a028c2b507ae0d641778e8d00a200ba1bbd3e918490d9622f846111010cc62048de4865317049f48f2f126e1774192c88912950c8603e8918863f08cc86a80c48617183c17bc1c923a10bae1e682c51c950b9e30a85fb034a0b9c1f283dd23a2006c11442e78422125c2fa42e5881e2c0a134c29f04d10b8ea6c85c11d6d0b8637e8e10858f0fe470642c38a7a147a15fc3251ad50a8644988891116452c21086010f8a53a214dc789153d0a5e306853d0a3901be0378847245d0a361468181030e2eba146cc5f02fe2fea145c0712c8a4dfc13942898ec61b8213dc76d04ef1794285426b827a551200cc01914a5029600c80a484cf006435742638032119a119c0190465098600c827a8037006400d425780321c1a12ac0192da9094e00c898e84a300643f34249803225520e4c0190391091e00c87688483006449842098032248a103c01911f9081600c88fa83f3006438e41f7803221fa0f8c0190fc5076e00c875083af006455e41d380321c520d3c0190e09069600c86f482430064090419580321b0a094c0190d7903d600c867a81c7006433340c18032038a04cc0190c9d00be00c802e804317dc07493df146900660108dc900310226112822707aa178c8e840858856457a015c5292e9d00660108257010a03d452880c112ca38d400c89df0252106c20e8a4d148e022472b81d28033008407a8a510182259471a80190832106c04c8194803300648a08a44803303d452883fd088a222c01082512052419471880850032095401582c1034a21f415782c3148e417421c87d9064106960608965011229340108253207e41941c6879f0001030607a8a51010a008412a8251063e0304523841d034a277c1478a45055e534c718888d22aa5b3c074841315860d9452441a581ea29440428021063e291c20e812981ea2944010825102522914a69902929d2223416489828183008412a825107f20fec522828f13bd021650a802104aa09440428a5f034a294422680c1081a031c17786e51b4e38d44ef86b501ce098c4b241a5841e00841298251083e0ff40948a451346277c814903f29d2111456182c311162234432914f01d244f44b2838b032b0224526412987fa008412894e9088a1b9444689292bb210544ef40858042197c328808514c603d4528854f22822914380951881eb008412a8251089a0304206914105de031c4ef86e51b4d021607a808514a103d69ff854e8183008412a8251256e1132040c4132d9d01668f591512275008602c808101ea03040108a50810703a42fd8615022e290a010ca630042197c3288129148e0cb4522870129fd016607a802100b206541968a51148e107404186e529d22942041c0eb04aa09440b4808305e9065602c80f50182008432f86510e0205a470a8a5082d31504074955280b303d406080210cbe1944198833708aa113ca028a63148a291c380805913be1bb420382af03fe52cc063925481eb0304010865f0ca203d40b48149032a0cdc22a844f0e0201640ff4195804205a40a48195034a069a0cac0c101ea05a40ca81a7804205a406080f50292197c328870125da1f6a0cac0210286053c32f86590ca2198c12b82e7065a1c843ed873f12ee06520d2c25504a20f6c1d5419782be00ec01941699c1e03d6010825304a2065c07a8168832f030401086590ca2094c128814f0a8e1b4c082416984a609444ca802101821964328814302d21b4c26e84d1268105a61298251028f40f4083d0a10542414207ac14913290306060816901ea00842a6865101d217ec90185070e6e041c2d6852081830304010833d06760cd40a38a67151a28744f384070a9e0f1c30497371535051e0cb81690042094c1289051207a051c15090a90e7a42820cbc0f5004215343a0874d2df6247c3a98df902d103060108ad5294205a407a854d04a203040a48e190e061d0439e8e3b207a0a84850416980420cf419d8335148e2914528841d07f24db40b4861500420cd4523833b148a0abc19e8a5107f203d40cb89011499065e0b48ad5004105a60cb81691115065e010833d14a20cec52283f9066a24bc5234169804205a43a98a15041e0cd4523833b148a0abc19e8a5107f210748a7914b10fa182420e87cf0e1a536c3b3869b1292094c1238251032e28e491c810105fe03fc0b19027209219c446988d10fd2098442741698042285419e8a51066a291c20e833b148a051ca69888b2296506a07ac1690042045c07b833d06760cd407a8a45142a16240cbd6c529a505a6010833d01ea2942083c25304a21d343a4810593ca3ca485c82a321ad03d601081430183094c12889950ea637c205bc60b0b9237fa058c601004d027e30a8522813b44ec0d495848133084420a918680bf453c50640598bce17a48c340558c0635ea013c52f2e9d008602f80550faa017c02a83390666016432f86590ca2094c00c8663004e027c70980b70112008407a8099013a27c4aa394be813b374422580c0813302241298a19143a276404e8a248043016402f80550672022404f86630ca2197c19986591c2602dc129840f0132) (ReplayFast.packedGroup 6 0x24fc71e8880897f02fc10595d1008e00ba1d6c5bf0b623edc30083ad08c2117c5588a2f27d2083c9ed43ad8c0212fc46e892d0c424fa42938a2309060eb225fc46108ba117c25f42338322062ca0c8233038a028410543ab83de17041d5414d829a1f3a25fc885090638f2223c46d03e10eae1d589532d9e501420989b92af226c21edc88523850eae1d5860108c2117c8a089a5004e27541ed862111ba221473187d5240226e21edc5270a5627043a38a0705cf047417343ab8c02118422f8999041e221444088dd127e20ac310941d02ea149c18fc70301ee431a0f7c3db075607bc223831f0aee12fc26b8998897f15dc30984bf137210ccb1884dd03ee26c22bbc60108c2117c7b185d11c910c7e223860109ae162c18f857709ba0efc511431f82e20c7a2c5c4dd088e180422d846108ba117c7b1861f11c622c48f98aa908265b3c4ba944315be17342418ebe888f1804230845f088e3edc26e8ab8863f116c2308b870c3d07be1d583db00722c1401c81ef1476182418f8aef2e920ff44459627229e1c0c0ba80f72b5e00e42708843130d0c7e01c81ef14761824107858b139e0ef418f458b807207bc51d858b03022b040b99405130d162e304820f08c2117c989859683df00e4309858b02e2166c57794df0866273c8e881a10b2e20640f7459b8842162c0b883fd08862234461859788b611842bc458b807213747da8ac08aef184c22d845d1c1610ccbb580bf23a2095c029906b0b3a419a00cc01923a114b63ea83391011135e230845f041e180c7b144d38ad2072c0c6934a879f1c0c08c8842875700e4505860108c2117c26b83ab079e15dc4ed43cf845e0e0a1d5c4d713f200e4505860107b6281422d846108ba117c7b1861f079e083c46e88e319ce526c4ed914b11621c0c3bf94df1326510c4ff84d313d24f9450883ab0a8a4b82269ca05041e276c309845b08ba0eac093964f0b4a3a9c269852089af00e450584bf8c0214b21edc58b07b6276c25f84d72ca627ca1edc58b00720f6c50544d78c0a118422e84d687170424518431f80720e2c560410f84560f54084823d037e0c7c1204109821e0424017458b897e162c2cb85ff22823edcabf859f08b611742cd838b0eee38dc7248e3d1cb21a249b1459b9552166c511459f88c2117c30f84dd1ec623a453683cf112a534a2cdc43303b5165e2c583db841e0f6a2c5c0391f6e13745604589aba208f226ac439024208f21c5c45b08c2117c3bb838a897f12fc01c89cf09aa1e244da84dd076a26c22bbc20f1ec513562ff846108ba503426a87ef079e50e2296c3fd0a59111e2238f628a5b118422f91ed079e3d8a270c7db04b912fe01c84e1141600e425f89872d9e104c5408ac0897f15fc01c845b08c2111c0b984bf158223040c0857889c30f6c2bf84478072116c22e8e491c7a1a1471b43db897e2374a67437f867a46ba01cc55d0fae11fc01c83db08c2117456f8ae70b6a0dfc4dc8605088e28a49d78acb09af109c3c4858b0fde50e2223c039041e11fc573837f13720f6c56f85b509ba119c55483b315950dfe01c847f15ce0dfc4fc83db15be16d422344bf88c2117c302888486ff11fc01c8ae707b62b7c2da845b08c2135c1bf88cb118615e21bfc47f00722b9c30283db15be16d4230845d06fe163451481a1035a183c25f44d78bf200e40b8818129de2aa226ac46108ba135225fca69159512462ab923488ff17246f344558fae380a1c1c95b13f252744ed4039807237641c14021aafe00821c1c039092217dc9de83830a9617dca24847f097e276c2a585f7289213821c1c54b0bee512423f8383246a1e742d8800108aa1346502878909a112fe25f84d689c328dc30284db841a0e8a25fc609041e118422f8885103a590a10ec21d0b1912f650d8a0c892300e42fb812b092217dc3da926288ff118423f8ec52d9e05c420989b1097a16c479744bd88fe17e4095849088ff17e49de80830bf2152ca2496cf082612f423f84dd144512f651b8dc7157100e601c84978fa64992057c4fb07e100e66f384db09c227d425f80af1332116c2d883db138214b42e489c9092e22b401c899c892f181c20f89ba815f16c426d83db015e28bc23f85c915ed02be27085b1097e18344fa83db0a5a024425e84971166031c408813901ee14f48e382c3015e3c5226dc4bf09c227d46f383db0a9e098c2d883db09b614b42bb8993135216061fd841d139611122bbc5b10a7a17dc0488497018e471c99692131e29153e2fb82130c1a091409394d505861c7cb1e859f056217d2270c9f512a638044b082632ce2256a26fd4d5261a0b0a25fc9f507b62c044ea84df1482098c25f44df9bce16c42e4847f161912fe25f85c313a9137622d846127d21ddc90b44db93fe11544e044d7940a11fc4c944d586ca4d9225ec45b08ba024425e44bf897e2842268cad513e5130e3048884897f11544ea44978122116c22e813b097a22bc4064491a4d6254a057c04d00ee02ba23fc60706fe08741fa447b8312091a233c46108be18149ce938e88ab116c230817f1bb6590a227c6e50eb1113624196592c5253ec2b385690e7258240f884710349111e22d846102fe376ca6c443f8c1e17e431c442f89ca13b402680f487e3083c230845f0bc220cc11a43ed8bf218d21f5c585286d0f6e2e98de6879b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x119c2c4cb9f0b1213422c5c4091c19162659d8577949e0a268a5828888cf11842338039129a2d32233cb6700722d342338b9f09bb1ae4496914b27ca13461218b7288cf00e45a686151676101410684670a7e57148a5885d16e610ac15787cf10fa1c0c29180f709a211862308b9089b70c843ac44d188561f34157842b06020e341dc8b8888c3108459d90312d7a15cc8f9445b80ca03fc0cbc81f032d0a26204881d11ba058e49696f8807325f414482c102c62e7c01c8b730e165724a0f893f103e25144188175020203fc0cb91411675065e003840929ae087c0af803b2629058e144803916e61824216820f12fa116c5c883c729ba0ff4445888d229e452c51c81750f9a1f3c080869b05fa1c34261886502c61d9c2308007261252cc0cb86732cf9116e14483390772116a144c03916e62d9c15784d117220fe4216820f29a6222c43e84c3229e28e40ba860922961f3c3e6869b0ece1c3407b8703000e534c446915512fa53545ce959523e653a414486ef2a1d135ea0f955d127d13465b3840700722dcc15783bf16fe0ee45c48e3f098710b4107914f229648e443e445b8faa0f0c22d4467903a23744968a0d2612067c5ce4461ae0a2cea02cc94501ee20c40ba403980b200e44be82f916fe2e4422f8b9d0c1210b41fb89d688bf001c304842d07ee1114445914b0f9e1f3434d93d929d20a843b9877520851176b609028807300e402c845d173a4e4c3eb8b7f272e2d9c5ad937b2e55117602c8b7f080600e439a8b9f08ba2d9c376896b0b820f0c594445d88620ad4195950d2de61b94b43445b965208bc5c481d92689065e0038401088a223440f93d929d248c4a6b86d701721fac4bf403980b22dfc59d840105f21824216897d032e2e441e3888d103e48f45e780392b31065e59d82f912fa5b0c5b38197173e0fc619983db8faa419202cc60900b10f2e15083c6832f001c20286b90dda24b449b8da7229e11240688a3902ea065c8b843ab880a0eaa02cc3b5077e0f045c48b9100b22ca21d5d73729a507be01c9230832f057c0194039800e065c89f4007800e083422f846100721804441893703de209ca3988df07471024b7c41ef800e00e4106846108be18042f0418d8f1e1e3404c4039807207bc4e7818d15de59c400343838c2a045c2a0852283df07bc01c86090c0a28ec5829399130e00e40c68aef000e05cc560836587f61084111c4451d0222320f7c0070072063426d8aee831b00e4003845b08c20f0c4e7817f031a261c0b98ac12d72208446283a2831b001c01c83c3139e063440e94d8831b00e4111949d1475001e01c800703de063451d820f06ca2c142db89cf08ce0eec56c423b8bf608ea1b2c007007207bc1b289cf0b862bec0c68a3b041e118422f8609085a220449f853b02990d9601c8007031a28ec50581ef0b62088c49693e9158208cc0b989868477154c10886110e8e281c2fa810d022615a40174223841e118422f84c28323184c108853b0e8e17d450385690349063601c80071416088c9a18039000e282c11181ef02e20d941f083ab158206440c68193139e08142db823b160a031407a436582e200e4003836515de282c11183ab1582104c0c8818d032608ac4e785e322b60e0c084898686cb001c01c8a0b044610ccbb591a30bc6456cb1881710072001c50583ab1582047412442238072001c50581ef06ca05c411183cb15de006458285b7139e45b41d58ac0803310cc30980191c150f2e01c80070796273c003803914160e0c0748986879700e40038a0b06ca088c0b8845b08c245b4560861522ca2b643bb857d10e638aa1b2c039000e282c0f785b10bf603bc06e822929de0f5c1ea8ac1075606044e782412c5a0d921c1c039000e05cc1e58ac086cb55fc06e84c104821622057c6052c4d001e00383db140a17fc1c189db06ca2844057852f09ae188446e914b149e4e3c4f481c113e50f6e003838313b60d9450880af0a5e135cade94df13d227e420e975a8707001c1b28a11015e14bc230845f041e180c1ed40af800e256c1b28a1108c211741f88a05015e276c1c1824309a227a4587870b03421642057c00703de0fc45028601015d0fc6300800706ca284426b846108be4e644ed820f085a220449f87cf27ca0f3c4f44365800e07bc1b285bf13fd0d9600381ef06ca16cc5024365800e151426b81ef0b6211742418a5d13e61804213814d07e224fc4ed83650386113476344d7800e264c2e081ee898b123426043f18c02083c21683f106ca068449f95eb0b55130606e80ef005d0eb63768e888757116c230877727d248542be400783de0eac2d98006815f118422f820f273a02ba087cec501d217ec08743a38eee15f2087d57f0312043a003c60108be11840038a37041e2214440882b125a450453c84070d721f0c58686e502d226041d6895115ce1cd454b4007800e2b9c04bc40f0866002e46b861505ce456a003c4c10b8227244c0843d0c02116c2df8af701560e8c71b80390016001c322864308ba38f47318dab098a1f6c04b8e4f0e461fec8e044c188b611741d68e3d1c6e17044e485bf15ee13042638e431b5604c46ee957f05cd02be21680ae875b18041d143ab875607bc2d885bf075a537c0e1946728da10641e084d709062ac456f8daf159d135e300846108ba117c2d5877f0f9a) (q (ReplayFast.packedGroup 6 0x30721c7c4330faa0e3c5d8840f0a5a0efc5f18bd317fa096c6d99708871f0efcb758bfc851700e41df828b071e4504227852f1ae25bac640444f8c02188446f881f089e0a64328444f9ae2539c640438f851600e41df87d5067214b4300838f0a4e14ac227862f0c8a3532317c42b0c5e1b443b0875f0dca1c0c96594b28c5f00e467b8467816a57fa227c64518f10e3e300862111be207c328842b102e1c0cb1d428b807210cc227828b071e002e207800a85170a2c2978d2e871f18041c7444f88661f54233844e8bc310acb65444f8faa00e41df86010c5e149c29585e10c963424215844e8bc3180462a8c470bc231e2317c6010072188446f881f0c5e5144a738d108c5f180431088df22aa4fa46304629acaa17b646f894a889f18042048d270da2113a2f0c42b0da2101c227c94b0613237446f914b22aa1f3c3e18703089d0a2e68482991a5d01d63ea880880ab00e403a8055183633446c781731ade0ff420f84e10c125a941e496272b32267c6c18d530e0606844458891086a453c8a5884b02ea536c07b877f231633f413e808f054e096c69682b5065e5bca02ac0750072015417c860106120a2c20f83fd063a17843ed8c1d1612399473396a50c4a3614697917508be35c22f0c28b00ea180401c80550612107c1fe831d05f217b44e2871b0c4a2f8c1978ee50a4e14ac2f08c148c4b001c20f973f29d24f6444586730dd2452c70e941d0ec61a6c47645ed9c120a2a2f0c6d11f110a2e01c807500aa0c243008c0f05161f6c6c88e651cce14bc01386211a42237446f914f22aa575c6bb917527d2358a145cc0f05f20a2c69082b5065e17842f3d14f2de6575c21a8d7685171c8c6078ae31296001c20388dd11be452c8aa828b283917760038407085a188440b88dd11be452c8aa828ba9b656543e187630d3619cc37488ec80ab00e4184805522820a2c6a38c550bab387c232428b885a03f41e485d480ab00e4300830907e2101c1458c0f00aa2fc2145c42d080e17741458d468bbb10b42038d7b01fa1756a3b94888b2f31cc02a8c5487e334241e48d20861318046628bc507fa1084145c5c123d901d601c80750516334418496c3228231fa184c1731ade34b4184825d1b36540463f840f19fa5b0412d845720510c26184873518fd0c266688609085a306c0b98d6f02fa4fdc1dc956c851700e46a98cd1085205cc6b786432cc901d6184860300720a2c1f88075183a14bc01386d517c501d61458309086201d415a832b1b3e18d203ac03905160c241f88597081e180c21685d50bba14bc01395a71f36188440b8cd701ee1dfc46e870308ae023c8a78f232bae58bc0398d1900ea462a2eec40f0422180c67f85dd0a4e179c8a7914b1472575c0ba941d29b606846c280f70e061dfc39f85212662462a2eec62111c6203cb3b946e8bab103c30185dd004e0efc67f96c12e4e35c22cbc0390b2e5b0c640852f0da9165e30180390bba0e3e013864b19010c2601c828b0c020c24669838f0a5e10348a0832b0c4230b41edc93b11bd0c263ea93970e86193a145c03905160c248a085968613180431786390612355462a852f0c42237446f914f103e1894a7385ec861310b42ea428b80720f6c184828b17e210acb3280fd275a20bc430914117c6101c157867506020ee41c68c06851700e4145830907b6103c3ea83b903b2400c0d48d3f19d603f40478fa71e46235c478428b80720c241ed862905150c265e28ca7191a023c3ea83b91e460c2465e43db87b60ce4327865317622fc45f1964928a1194e1ed83390c9e1f541dc81d90c4a400c41581a9103e31aca288d188ca33154a738d368c9f18045e28c2d1936192e2e094628c8b1bf48f44643905a21e41dc8d832ada0d341c9827f19f918e65f8961d183918d6300894a8c5f329c5308cd28c530ce430083b90c4a453c41888dd128a1884a0e85270faa1c0cba94625acca575c69f45ed876234da2f3c6010bc323744a545dd8c0234bc297862111ba453caeb83b91a31165e300838f085a165c0138c1d1aaa175607e85c12911165e684961d1a5d0e3e64d802719a50c2e86190cb1e810a2e01c87d5077207641458bc517c62fc460380fd080e0abc9d68675071e4082145c1d920420efca5281d9204200e414581a92c063232145c039197a34646758d5b01fa023c12d8fbf1e82430cb9e85fb051501fea1291d300fe4c0a05fd14b2bd5013e2fc93770452013c21b830b017e45a2028c19500a111860ec8ff48073118459d80390c022e742cb85911721118623080390c022e742cb8b91084247f49ff8b9e8b2f165c2cfc7d70ab9165e01c860117391456a91893689bb10848a293e48073145459d803908c345045b3403988c22e7c01c84dd169911862308b9d0a2a4ffc59d45158a2a165c5c8459b8076034a2cbc461173a16464fd95ec8b1310e48dc451588c22e742fb8039169a14f412189fb29862dcc49f93e5173d134606e824088c311848a084d085430a848ed44d180722d345b385151722134421091fd173e101c01c8b4d0c2a118470691db29d2149c44586e522961f3c2fd85050e06480c291805305cd14565b3840700722d34230824316e610ac2c48b9f0dda1ae438591570a2a1cb22c4c7d500722d342198467881e399cb84446180722d342c484670faa1182233c039169a) (ReplayFast.packedGroup 6 0x363c227803883e70b5416e83f2813b10cc0ed818f01da5daa02fc4d90eb1015620f809c806b00d401c800b00aa017c5f882431c022f1202fc3c923b62f1444689fb04c62ec201ac00b00aa00d40f9805f0ada1084a69888d22aa222c1d685e713de136a2f3ca1b19a5136e29e860d2d3e1c6c3e9855b09b60a5a2b6c3c70ca6222a122c711121a19aa0f9c0390016015401a81f3084245041fe8445111622344fd8a1b185907ce8a082450342164461c8421011e0f1c447881b27b207ac2b981f289bf1eec8f0449782de00ba1cdc78b11aa197a02fc243006b015400580350736017c24b8ca7064237ea24bc3c7111a27ec322405f892e476c2c0888b10ba194c157860d083a15542fb87d30ab64fac26f82b100be179c10880c7122217d452d87030dca0c1c28280f708ea147c326930d003e15b224bc60f083a15542fb93cd04c6174ca7486e50a0a142caf48053249a38b4a6a439b806a015400584970c963424653839b0e75192e19091db0c96222c8fe86528c9700e48ed888b10ba14f430683211a5e334c15780fd060e1c0ca74891113b9125e01a80390016125c6aa8d092a0219161318c54892f00d402a800b0b02098c20e8c4723fa320201ac00b092e00d21f4c6f10277241c33540358016015401a91410b22315201ac0550016160401a800b00aa14f401c974b0dca559432c403580aa002c2c0800b00aa00e429e841d0c1a17dc21e826323b6280c640888b111a2244385914b22aa203c3f887cb2be25c6c3b786730dca1b9c97680c701e2191409d8c790e56174ca72953b18c210441f4864b02e215cc1c382df0f664402003c007006900ce00380328503001c1404217800e085a338c00729f10a0e00382828023001c008466f800e1f72007c007001d19ae00388b68ccf001c4694663800e4a8a323c0070c8d197e00388d08cbb001c475465b800e1fa232cc3c918590c8620f841d194d015602a800b0b3e303a02ac32100a9194e50d8c9a8bcf4bb49ee91c689bf1834009973d09bd150e3bb91fa85c30efc199840d0dfa0ad417096c90ec105b6366847480bf30b4304842d0c1a15542fb803918aa599441889450f9e1c0ca29829712225cf48e3932d26c5015602a800b00be05b2161c7790ef607c202fc03918e60b0c662805f1a8e150c6909451143620722a1c6fd056a0cbc2f3881d29ce48c46b180c70a71017e02f9664858715542fb8c730c1e084c9f685d30b620ac4a6c817f1042209c462893929661b9428285f508d2150a0b6c05518e6002c0b682c28c9f10940d4853182fe4fda161c4bd198905b6005803900aa31cc6c8864f0c1e084c2fb853d0a9e049c12294d50586121ca808d210a62031c07880df1b4e00bc372816d0a0a4aa423686518f7607e2327c03918e63644a808d211a8e1c2c215860f0bee2b8c29e89fb127e202c48a87cb0a62031c07892311b4e209c37286eb0dce24e4984876f0c8a36240bf96eb1ac60fa409d872b0c97104430782130ba618ec32585f524860e1c3d982df1fc9192e1a38da88277001c322876302761cc4047869522923a0a322c0912cb514c697686e52c3652ca02ac0550643167c005407d8fae57ba02ac0550016191403e8cc50c1a5a7c07b8175105645542ad860d2d3e1c6c14b83210e3615543e987590dca192a03ec00b0c8a01540038d472e0a34841578039080e331407e872315c6185c327807d092614c445d8609143619d49d68085125a1d9c387870d25461bbc3e1407d9a8e5c1469082af0c1a17e410882b10bea183466280391a8e03f430480850e06514c14b963500fa5cca327c60d198a00e46a380fd0aaa1f4c6ff8fc10ba658846c480911eb1191600580550c8a364429e864f198a286c496864a8c9f1b9437695651a41192e29e860d27d21f0c6b18407069e3484079837b2aca2bd48e3824927ba049424382c28c8b364466280392c3a351a145c413009d0156131800b80aa002c01c8d8f026f05ccabc8d6e80ab002c02a8039051604dc60783cb183a1914ae28bf08c8b0f2c60e83fd083a476ca74888b111a1b948a591550c0238343e785270a561c0c9708c150bf6141436893e9098e1d6470b8bfc8c8716fc60a41379c1204da2e3c32f0b8d18d644988890c6918e62e0896a826f00e4145800b00aa04dcae28d91228202c46904137801600e409b8d910a5e18e435c8937111251dc311463980160a2c8a08d20826f002c6a380550516185401c8601085618e420385fb0a7e04dc2958d89140e190c6b193e9125a452c3e7870305ce514a321c5fb0c861b94a3b896a8c8714fc282846d28ee252c67387030da24b8418485ad018504de310881711be238c3819155101e514c3e180f70dca546c09b4639ae0a3482317c391054d14b6090968a889f351c5308d908517002c02a828b181e2ec4227824317e1113e300839587fa5cdc8ed428b80160a2c704860129b2207c46f94770c3d0e3ea28881f11be18d21b7c6012e6d0a2e7048c7280170e3c14580550866354c0058c1b086600e463f81731ade539c0be881d22960dbc6cd93e50bfa474467e81a1011e4e0a1b7c039183631fc0b98d6f29ce2084437881b1046212c40e887502fa10243ea83b919fa360c047837904fe0d341ca82a90b620dbc3bf86bb2e290a2e145838f84860152145c05500720a2c5f8838f14c2))) (q (ReplayFast.packedGroup 6 0x8140e881c6833b14fc37e946d237a184407892030a1217949ac804d0b4a0bc48d887531be2570a096c1991fa24204036c52b051900060de8483228204b400085d114ba1844b8b806d0cea5a843a387032c6e132457c86450bca15a40dc9511033a12fa096c001037a120c2e881c3025906f686280010ba201b48a090970b7e047e59c96eb16f901b600085d100d902a6054811f0932388208fd07909663c4a054d06720da129c788406d8152431400086112282132408f97170b56169c3228569212e06e40ce8fd90f3201b20dcc0f100ae571a096c6110b4e15a4b8b84c9000208142f2864501e206e4ae394850379047e05484c9218a0004308914109061234158811f0ade1194a1f85710f1a191409684f9211614ac2978d6d2dd631f2096cf7f025a3e9c28896350a12422c9ac813305e20f8c791412d825a419479183e3068d11960ce84652b52082a2b7c001218a02a408f8483056212342648611038e2d5c2b8878d0b2a13fca3486450a36391c04c87a30f321a3c16f910921e615bc88b4595899212340e38b570f1a1914ade84830b2a142428894688b2b4d6453841c7834a119208fc4c901e2047c3c681c5212e015c7bf8fa720e604b479180491c7106e6ade81b923dd071632280f10a22146c28481bd9c8e11cc04c41b987aa0f848b5411f81e2184432985a90372159c23986450132142c2878e468153431400081c5037a02a40768465023e542a054c001218a16540e3853b08de02a427341c7a28200040e190c501e23dfc2ca907f212e071c0d086a101ee1a7c25281332e8e180448b8c2b220e330a350cfa7025a1a7e0fe8f228b2b070c0e281bd090616540768465023e1444845852b0a5e354466783c91b1916560788f7f03fa3c8c09681331f4e14448454571842a5a6a0dcc6530b5214342b3864480af013402b820a800300042e681b889e717045e441b98002120c308861722825c5c0cc87db212e3f642b8907308da1df4036c573215900068a081990c2e1a9c1e283892282066430b86110afe1a7c2d8879100021f6c7ec828d0a56422c31184f311ba400c0af859520fe01b435088a7102a12140dc46a79c0e1f6c7ec45959cca0ac42c9851109f23e9c7bf812d2bdd13ce73282b10b3a165483f84f320e6126caf7469fa282066430b87db212e3f642df828c8d270664349469da1fa521234ccb2f2dd62d1234bc2710d1d1a4e5aa8e071fa1119623280df005d1a469ac93dd05e91a2e15c82f28d0b1a141bd46758cea2d220c8c5fb03211a2694085ae8d0b17ec07984628d071084a68948911be19fe8aa86668cf710848ef46798b7e2d2a33bcb5523e519d65a38daf1689199e9f48b448cc7388c4a3465ba7d22dea32cd49b153e109c5c246538bca4c1a325c70319cd0d4e1a983ae8c8b1bfc37b809888cb1194017463f8842267a312cda30c45179ea278def15e2446a2cbc42b184115b60d28569259a596226dc6cb0d9e0262264c48b0f1e16aa243c5670b510ca60c0832888cb199406244558be25dcc158444f8ace5bdc2d4444d8ace1db2198d64f2cb103b60e2833081b7036c076405980b205321d1c27f07250dbe24685aa866306f40174247a8ce0f7ca3481c3023a091c23d942a8643151422642dd8c061fd44a84013803e004c0cd4031809200c20b3c5c118390096012816726bd03b6076802e82772054008413787ee1322097c673027500fe0dd8189007d01862eb8454806b01844fa803480c304bc21e8060825f00e4030813700c20ff409782f900720b743008421063a53a49ec84451116452c3398e1d0f9e1d8c34d86d70e22242c487866311aa093451984c30f150b76121812f825e018409b8038825f01841fe803500720e8c391833106424f64222888b229e04bc300836f089e3edc16e412f87fa0c84222888b229e18048f39705089e08dc2cb812f08c9113eb9b8c2c86631084268833087e31054b5343a38fb6542a1b7c95107e22a4c312433187fa4f64222830707821ddc630430787fa0dba09dc13b255d0b763bb8cb2856713048d2429f81b61794123824102dd01862278060819b196c33340619b1e018401a8039019a0acc14f82f92b8a33143018ae30e4634842ee871b0a56362429383c11ac6281c9f4892d229e05d451c80f703425a2c290889d090e00bc0c4816f07be0f9c1ac92bd2dad0ace2e3829f98e60f0415940cd9b1e2b8c03082f9006a00e46c8852f048633141078603004e188469088df11d2207c8a08c7308120cc491894d70dce032406683bb078235dc6b184251bee0d340bb95a7110e019414f42b3add6358a14fc65b056501862278060813720a49f440618072351c6c784db198a25448a788dd105e2184407882b22aa215440f80fd0852180c107803503c20b746908407055e5144183830110ca31cc34f85fb080e2b8c3e087c30c4219cc3b286e50dd2149c29586470a161ff406382cb026a0a7c01b806101350b7601c8d471b1e136c6628951229e23744159155103e180c16e9705074631ca26dc2dd006a00e426d8d2109a231cca28882712724fa41e08d6289a31854abf85fb05ce4c6c2688a4289b7351c6c7853f05821bf4b828c732dd6358c1da8d7719e657d413f903f208a412c82887530e8214ac824904d0c7e1a4216ec44f05b9136615e929d28a1113e1e1803485bb) (q (ReplayFast.packedGroup 6 0x5cf409180710f41048e12b834b00f2120c33180010faa1034b50853b09da1e6c365836f062d01e6000825729be184c331834b081a120c091971700f209acb2280ad05da013415c84db0a76139203cc43300f1075eb0496a080f3120c30897172d4214ecaed84ed08de1e6c36592690e32115432285e50ad201e40eb869c85c730f41718bd68997382c000434b8e8e095e00083c304ad0c262f9830884af000412b843106560efc15a87d5081a02d426583b90f3e1ecc12185170696011418d92bd2c510d2e15887950c020d2c8e145178a22184418985f30b490d2e8408e451e2a420c1f984bb069633a45e8825f1915132e8db8deb0d620ee43cf84cb2b95095e00083c304ad13e63008175095f1024415914f05e3207c8aa88dd2df1095e00087d504ae0bc428b8663016a0ee4ad2804509f1095e33180b500021f548a083b90f6650bc79395410a4a03c406f8257095d13e629280b52b863c5c84894cb19be024427c4525816a14bc29587951832023c2e08f1689f30a645e542f185e213d61e1800085e30ac400087d5081a02d4331951d0c2219a427a8525064e1aa436994a90d020bc417780f109f215c433246698002450405a86632a3a149c30887d507725974ad28f27095d198e22b800089eb491cbb344af89ea12bc16e82e318650c3e10a830e8b4310ac2d046598c221734368854509061d7c3b097170e2e06522d0ca4b102d165e9f48cda8b2b15cc2ca80930b2e58cc3f68bf68b2f1fb45f445958fda2fea2b9cbcd2b861fb22b7c5bf17dd1476a3c872089eb321414c8c9086df43f403c836e896717942418af924d24bdc3c8967e895f2f2c16e8bb6894f58d4b9e819a89330bcc34382ec888f01ccb1743178b321c84322868a86270c24308926902d60ac41f943098be21dac1f943079f2a0ac2152c5af0f3a169a137c329177505ae3b585a50b5212340b541078b9e2be2061c48909d902a625d84af1e8900061528499054a02a418380c3172a450459b80012c26041c5c785290b7e0b8c84b85d1164902a618382a50002030c8a08243061216c42e885cd0626188c84588dd11be207c05a84b30f6e1844b09826f03f2391caba809909ea122c0548485198509be208826f0dfe563427b94f48613000415283070186584c84b81070782520a083d6a1020e07e2152c0c322820a9459b8001094e10245b89613060e111c29f851d0d9a16c4300842b0612187a152c4a70002584c18380c3088e14fc0ce826f0d9a0c5c2e880b5211640f48508f230a560a946784317860e030c00083c1062d147618380c300020f04baa9096896731dca6c8c12894f0c1ca854317a906425a183c001078243140ce90c5060e0002189c52f0a563632083c2b508220b04334826f0dfe0bbc25382f501be041a132c75f0eba1b240ca4107a07a124c7338e6506c215fc18b831312c64144244907f2456228c8d688cf29c60994839810708d62652253c41122f1126600093692c26111a0d3c571034d030e06185b123e5111e3088251038f07c4245806c818700041e08001038e126425380c3088d129e0ce80b48933071c30b87db088f425c5aa8601084214ec331814c860f02d406141c7838e0fec1838284864314bc2d041c792b2071c8a08321210e149c297819d0e8e30c407b8603083e4eac0a64321838e450484385270a5e06743a3812718b21084300814d2286476a0e3c00122821804310852b12960f045d741bd995e5ae4614412d98e25ae46b0411f8caa19243c7877d0f7101b629f851c800304b4000914100da14fc0ce908b037a071408f85d10b7e425a0dec52b06421262036c12d000245040ce806d023e07140e38703096610842df8ce680db0004096819d0a7e450403685d1038e1c0c0de84990a5616fc89c41bda282180421088170f9e339c295893f229645540de85732be1071e29f86fd0c22148c723875902461b340c681c680db0664845806d1fb106762e6819c838b06647038fd8825b00043089141025a17440e2819d088e047c25384b396f65bac59b44a78d3210b42df86832bca339a223c5d1033a14fc22384990a5616fc840419d8a7e1844241819c888f4804295832187fa108430087e518be371c61541c5825a1744000914103860c84223848d038e1dfc3c881c5023e16fc32c41c5800204b42e881c3088e12340e387910efe0c848de91410c02071424c852b0c42165ca4841c78dfa070c2e8943f0ca6071c0789202893331c4232d6eb1ac10716000812d0c0217440e184470a7e0ff424685d1038613243cf962724ce50fc3818567113a07140e344478a7e1bf4308851f25c25964091811d0e8215a4227802e825b0004308812d0b62111c300861f11ba453c8a5827123e632bc1948bc0888f04b43ce91410332000430886fd0a7e111c28f92e1024604743a0844f01ea591c017444f81e239ea223c79d0c221674245848d23a208fc1ef811d089e50ac0e2802e825b0004308812d090615140cec6d12e2e139422396a0825b450400086110d26067429f812d290616fc14681b9037a0f8e8a7914b04e32c4c0ba41bd903a24b489f93e918bd06e62e08bc2833b0664308819d040e1e343c782510a7e06e48e8823f07be048ca1581c701e25c020dcc53f0f1a1e3c1288611039607442d181c70a3a09c42398796833b2d5c29f812d033a) (ReplayFast.packedGroup 6 0xd3467646e18232184437046e384763b32370c8430bea159c0fc4313822e18542a085230626147a369c25b191d1b3e927940b0a191b16b09826688c703dc735423b81d2150411d846284471b1405382228d9715347fc46c784b633b2016c32d056a00b2198c113005d010695e964f0ba2184402083308d8b528458783e1037606fc12080c127c117ce210957c84472c3c08b81bb037e05460608150817f02fc2f9411587f6088a016c02d02291b0e050802e879b151c1e642b7856e4f82127c24d049e21f235ed18d27c91aee2048407174d1ade201840917551ad63818afc8d67213c008443f8fa610fa358c7d5129904260e581088d5f1b3437d876084031ddc100426583e209922b0c5c90ac10d8e1a683628d57449489b84b11ead1aa615a96f280d3100c03446a78b76109c344469d885a1a72352c601103a207c413914b11be24e4a0e96bf0c41163e9c781ad0b1d1a862158159110e1e043c2865e87470d341d1469f835a1e248bd469d8f122a6234cc7772e251a4e0ec8ffa851f0ce414743a388460e8a08ac4390229197e427865e8d1f0fdc12d955f0d170f441b5458f8f12163a1ccc27f07311a263c4949a822b04549508ad08147028c0aa4687822a0ee4568940307b24a82263c4c70a411a0e2148cee85d71084b9083fd2b7e130c17594b28d0314a431145198ec6146448e467f883e54ca332c3fb0c06107c33291ec8ceb0fe4a9946718a5e5182334c603004d168e1dc84988617096c185459d8b4616743dc4075866601d2333c3c7192d17ce8a5914f14722a240d095ca89331c6c19a81190be5039e19a84350422105415a80e7230a126426f819502525702028c00900a119961fd8e6d2901198e39d8c408cb30fe461145f38a9a50822f7c1a9084a11c22d4c42328450dfe2b8802e80d716fc035428f86fe0f841df840f01ce0a3c42f976a8a2b14bc28a86b88b4b132c40e45a1865232da2ccc4830a89165e37d95348adf17042b745958c2e1704a9c45458c2212121b7c54506dd0b863ea82e088f7063c23d43138b320c4a146c28d285d01be352806e80bb17dc02e45738b6e2a02292c00100691476263931e84d701c41354281849a0a0228cc6730ce1145e20f959889eb1024b9b41fb83c207ea0e9c21103a513ae1fd84dc89b71c5c24596288997452c0a644b387ee47b218fc93f1056507418f8174871710b41c5447182fa4fda22ac6110d110e2e2418611229e452c11b823501ee0684ae692810e0658442d7436f8c2636821adc1f1218d0d2e048862482470fe4497410981823812070c54702461e3c53940d58c26134c1a580e101aa042407a823e8697184c269834b071603d4084831a8697104c0c982248637456c1f080c4862f584c3bd80988627491c13341b78f3e1ed42d540798f3e1ed42d44051856a0142000c4f500020efc00081b708620cac15a80790c020c4c18b861f0c4216c45aa973b0a4e120cadb8a2b06363e5218bc8dd11be5bcc33f4313848606de27a8001077e000418b81b72eba10cc0008317036e0ce41dc80790c020c4c215834b0c3e339c46f870322aa199ca4480f722121edc00081b706721d7c29395a50b410d2e18b8001036e0ce403c865916a90c5e00087d5036d0c4e58f832916d906de00083c3036d07161dd9618836f00040db8079077e45040e2428d811a0ea41d385aa836f198c0008079036e0c4c1dc95a50f3e1ecc0228719051a4812189cb5f16a61464171c70b1d6506de03c80010cc602d40db83b92b4a01120dbcb5916be2d4c29482988247120c0db812285472d14b5c8b2e8247120c30895cd02464a0428e41d7856a0a4c0eb8908820f03b4083428d80e65912028c2910bde0d6c149805084af0a446f541cd8bc61412093d4db1775047e2b3811e8247120c97b408b839a022a08fc793107d01e60008079272e047c3db81230a7e0004091833900f21bf43b04123824e047c2e885cd000202d41df83b90b6201e48a095a50b2a048c31188df22aa57fc17182990b2d049e08f85d10b9a000405a83bf077201e48a095a50332278c8508f231fb20a8c0fd8572823f049c03c811f0cb200040938079081a047c12b86cd0d921e8c3d68251089a0f7c22c425780020f0c05a811f077250bc82c8f272b85049e12b800107860efc03c91410a76049a12bc00107860efc03c840d023e0ee4308825709065a843a39717248e5b7422c973d2cfe0f8413c84c90c8a0bba12bc0790002047c1dc942f078602d409190fe83af1eec3228da8824714bc295879518323544afc8d80823f075c091811e82d70a240a641238c2200041dc83bf08960f0c3d687a302d6113400080792282103473295ab09b6049a08fc61100020ee4a17812309065c5c1e183bf03ae01e408f96a10a761d1c32284b309da01c434e412380020f0c03c812283af00041dc82570c2610cc8e881cb1c160efc109840d051a466c02684832e2e0d7cad584db03ad0a3600083bf0772095c309843323a2072c7058079081a184c1098483034a5c5c1af95ab09b6047c27584710131095e000914100f2537c1df8127816a066484b8f231fb2570c049828c824702d44f190a1212e3c8c15195c280f31ed403c403dae3a00f203cc00104ae01e40918431077e0ad420683b90f3e0f0c93485f30625048e03c8127099501e6000834b00f2)))) (q (q (ReplayFast.packedGroup 6 0x1c0c1a782e72cad1d5e1df86250bf60d3c30b87db0eae002c00084d3068a3a942e091090856084c6738703034a5a623abc7570d4e29843d0c3b518dd1d5e5ca8a4f127e45548a086b916c918962158b3714c231dc3ce819d18e2520c048852b19ce189438187568f3b31cc35383b518cd0fa6b0984d304cf184c13343218dda0c8200cc5fb2642006411540e187d218d421580e1077e156430b809f0e06339c014879b833a520a070c42b293a185c2a0809f0e06339c2d8802901c2520a3cbc42b19ce0564386870f0f0204be30094630c02187c46f915519ce0834204896b0f82369409743e987d205ac2158601006a16cc67381590c3e1c2c3c488df2caa16961da8c0a82d70004300816b0512293c3148be682d710ac300816b0c3e518c67388df0e16207c4b38b2c82d710ac30085a516aa14ec0b545a58c025184293842b0c022984a2885a50b290fa63cb86a108561c8c1068035081216cca678ce702b225ac46f870d0e1e1e041f446a1806a16cc21582af080a0834a678ce702b225ac46e88df11d21c343c486ef10fa207c6d286a102c245c23cbc6350c0200041da819d0f361e5c3148bdc8f2f102421586010e4608343cb8ce702b2187c4b5870d0e1e1e0c46f83e9a2aa36943e0867307d11e6e0ce83b50c021e6c3cb94630c522c8a3cdc6150c0206741578405085608343cb8ce702b2187c38188dd28a6217443e80f72d111e5e1df94828f2b14aca3047938e060e0a04fc117013d1e36b768d70862b03ac37e831509011df630086288d034e3c5f546358c6a06fc3be86350d021e2c08b86150a82148c381842119cd1e2e2e085b317e11a063be86350c26045c2a085230e8e1c0c210856f19cd0f362e2868085730fe4b35427b81d60fec300841106764ecc2cb83e7057209ec381962684f703ac2ac86fd067639547c486c90f361e9c13d8098837f045c30a9399161e06ec0df85410a3e098429183cd26191df631a83fd0c2a045c20e85410a461c0c40284448ef7180427a47718f124e3c46694168ed74e3c6214635879618d43b583c10ee2340c71285248ee31dac31a83c116da10843f984d118991db6144938e8ed71db43b585248edb18d43b8876d23b6180426884f516651de60ce80348ee318d43b687711a2a20942688c648ee31dc426886348ee310f40ee892f11262224446881f1116452c20e843d03ba1dc49ec819f8c02067a3b8c43d29d2480430087cf0dca149c295870318be1b44a0a476d878218d23b5c3fd0ed624ba31ac3cb0c691d5e07b96568ea31c0cb5042678a7e069426294530a3e1be413346358c6a1d443ab83b518011dae44987699112562a3abc757076a2fa23abc757076a2c823abc3fd0c2e476c4498889076a38342958bfb033a562c00547518c6a1d443ab83b516d91d5e3a88635076a1d54210860107fa185c00585251a060b1c22285270a56222c2658d348eab16ec21085ff12491d4631a861723b6224c4448b1528da002a31ac7510c6a302c5fa842323b6222c8a58b2d07fa185c300938f0f9e383400587030a565a8460c46358ea218d45c68c6f1a86476c41288931a3a222458a85248ea31d441fe86171c122c8c70691f30a5630140ce85b300150916300841b07fa53a41558db92c4e19cc44586d7229638743b1878704891d4e3c494368ea3106c1fe843d29d20aac372888b1126452c44486010f9e4e3c31087030a4a149ca0a833f0f661d7231ac635227513162fd8613034a480c262851e8e9b06745fd47498ab203ac37e8e7709011cfe60487891835157eb9084e32db22f3a23cc55f08f11cde1a684232da11a1e21987d50d0d1cd620796c08e5b1564b584497814e080c24b4721a1864de48658f990d9f443c7968f40859f4974367412382460cf422b880282471cb40918d6522824d5a091c72102321cb40918d931aca348c67a82cf0a821cda167c6ed018e03a439a82ce8e6f1cb46b28d2319ea096c09187db02a6432c81e473598ea216449a918e8e5b048cabc872d0e6a1f6c1968d391ae61c2c20e80eb07fa1374a7490a90bfa1b949238541022e16b628f92f50b5a054a39ac72d0486048cabc8d131a7210748fe8d728e63107c8ed888b111a453c11b845b04691cb6abc8cb5024635cc20f83fd0882222c8a5872d1a260cb4a0f8d388e5b55e465a841f07fa048c8f28d728e4b15049f0833102a51c8609183408dc717ec9bf42cd8bf61b8a091c12315aa0b346b28421067607746898cb50e421b94a744721884215640b48c632cde5c84142d231229e452c06395b504e1048e19d82cd1a260cd469c82af03ba35946ae8123050a17cc07b888b1ade39acad642f7886e0bda166d57919ea0cec691825b0ab204ac57583351a920b340b49356859b0abc1ff87230dca1cdc3a6940b059a436442c870d0e1e24d4372940b0f7e40bc3b987750a6a22f43354123855e359420e8ce51aba048c13f94308e2b02a438a471f87ae05ba054c71f01521aaa38fc4a9096a12dc7a4471d9fa23f0c0f38ef889473d5cb9a84a31e991c56ad18f548da732743698cb482cb0594914471190724962191c609071507e608c81f906451c1e2e680e1822e03822d7c61101da16ba382c0ab2929001e00391fe8d3f181434f4503866a1c6c2814141acea0502380c57104c11bde8a7914b0deb184413846f199ca) (q (ReplayFast.packedGroup 6 0x2d2464b852f0a2a1bb420385bf22b21d4466143e98c062e5426c8c76850f120c055874709ce044c086828687571804275423b8c221504a1441278a8217ec11d81692dc60c1a04ec12706860eac04e43dd81d61c121d5c34307ba002c1a18ca107562db42ea8c4d07d25c1469d43e98686002c6508e7516d90f761ee8c4d0016328430184f50686002cba48ca087bb1b8c1d5c343024e027400583431942340c20f83dd189a180c1d543dd8686002c65083dd06be34da1eec3430016328420f91fd1a7617ec1f48b6d2d9e3b141ee823a87d3002c1a18ca107d23b92228cdf10f662652217c5bf0a5618721c7ce712a0d0d7e1fe973886870f0409341efab16107c30188dd11be453c40f81ee850f11bc01741efa27a07bc11b42338ba208ca097c603229e44f411b8bcf15d206bc1a14127824e2fa40058ca1071e049c1438be900163284301835f280a04ba1afc12706be34ec0058ca10c062a1c0008b6d1a0617741f4c52b033a34d21afc12717d2002c650835f071f36d469b435f824e2fa40058ca1085a0d7c2e0814686bf049c0058ca10c0600045b680271a050a1e0938d3317d21704093800b21ba3282093c3bf024d09ee301861f02d71bdc46e4127801605ac5f6828717520e3c1af8bbb0baa2c7c20f827b17b25c848a7914b227a05d4093941d01ee161438195af17e10e3e0b58bf507962fb21a1c03b00650a1e005816b050e2fb41a1835f87fa496c5dd428782d6002c5dd8bf50c062fb420f83fd063a020458f416b801605ac14383438f1606742b74287850e43741a1434b8dd214621a1c42d1b6a17046a3832199ce5a0ca444287994610842e08601124a328a0b5c00b050e17041da816a85cb14bc16342c38dca05a2143cca3079632aa0b5c6030c3e23a444a94c7078e34f20a3ca1708c6522201bc0f71085007e1fc925a8017002c0df801f0c6a002c01b809d878634ca01bc3bd1f6e2dc46288601006e341c1da85250eda34f201bc02728c2518c6a5852b1a8a16cc0ce8d46801718d400f800b006e52746994037a93a051a005c01f00162db401b8d3b0a5e2fa4300974f1a06450429296ed1899002e04e8037003e002c58f8bf50c0214bc04b8ba92a0218845ec88dd0a4a452c1da86808017185c0b58b77050e2d84000800b0d4e0ed45b742878d7224b48a582870efa2cc2143c40b00320ec401a938f16dd05ae04b816b0a4a17fc31486a7076a313a0b5c5c102d509a662c80b1187d05ae3be8c590a2a30fa04ec037003e18d46998bed02d6027401a416b9a9618045b8852f00025d3c6834037806e527401b801f0c6a34cc0a3cbed01021df46284037803e00dc1df8be90c02025c097c629189900de00f86351a662fb430b80370016027635383b51a7900de3008b710002341c9fc853f033a520ca31896b18a21b941a784d30989007e00f81bf006d007e01b949d006e007c31a860117f2020c3148c5c806f007c01b809d02d5027e1438304813b04bc000801f013e00d404e8a610b66051a04ec037025e18d400f809f013a29846b3409f825e000401b801f0c6a0f0c6b187232282027c62e412f825e00dc00f816b8c6a0f0c5bd412f806e0f0c01b801f0c6a34340b5812f1acd05ae300852f28c2134462e412f803e18d46868601006e134462e945128c2207c29588df1ac20674ac58d6280ff31040138c64806f007c03f8037228204bc5908a61180104be29280010b7604bc1718b82825f16ec0a3852f025d051e3cb8c64825f0a643c68c64806f007c31a803700fe0c8404b81470c2a10cc30b965d23a203dc08e82c304d214ec097816b05ca16ec0058483085d0b9684690810e523aca0b5cc651a2a05ac35042c38b8a0b0c31188dd22960d2c172412f828e185c2d885cd00162c5446e914b05ca10ac7598159149e1c343c0870f025e3192190c7b300fe0d0c83242e5949e2e0a161c5290a562e0a134cb7d14c235b20a3cb2118022f6ca808baa80ff18d400f80370d6218d400f803707721f54219821300fe0b9419082c304d2051a190c4330c2a456c8e8840f003220e417342e58faa1b449bc82b1016a0b944ca82c3979a1df461a426984b209cc13a8721002a005c326845106be09a203dc07b28c909a6004936104e900de5bd8bf9006e14942dd82691ace293c2978f3a84d316ec39187972e0a317201bcb7b1a1a00dc1908d66806f2dec6868bf9006e0e3c62e403797f2343429f8615055e10ac55282130bf607741618d630b762c54673949b12d6237446f88e30e061c3438787810dca1bbc42e8855101e595c32e850b01ee20d40638301059604d401b8268858714fc5fc8601033a3584a4182b1012214ac67385f51b621c0c07b889c84c35c7c69041f78cc2252a070c14d0069007e1e0801e813f16cc3cb401f8c6a038400f949d013e02045d6409f8102180404f8c77149e24fc4a2915511121ae462280eb03ee31cc2dd861b0a4e14a463881170c2a0c4cabb85ac83ef020430081f70b82186a0fbcc770a521c1c638409f813e02043ce409f8c2615640fb8117013e147c3a0848d161e055c0e5826083ef584c3098559022e027c28f82c303e22c3c366859c803f038431a83bf07d22eb459281f7003e304a0fbc32122822f7a00fc34f03ee007c30a853f040a0b9cb4943e9877e18941a7875707d200d42dd842b19ce) (ReplayFast.packedGroup 6 0x19e41da80c501b20c82062d1f31781028e0628fb501d2092408880a281871704061820f0c06068c20f83fd0c3e531c67788df22aa3694b8d95f10ce62a7c673869b0ec61b5c1cd41a38186180c30f88df22aa23748a794c7041e0efc1b08631085a36d4673949b147205d43bf869b0342068c07b83531f6a5a2c12482911a2e2b1c2039595069625aa1a9c361076a455440f8d1718ce0d3c91882c529650a4621a829106a5030e1df805907d247cc33c80c302170ed465c40c38cf23ed40b886010c3e238440d83610c620e2408581f5010e030c06280e9066a15641bf81548187021c5a486c90122330c36885510b9a030a1f4c3bf0c02187c46f881f0cf247cc30d437f822209221a7c69b22aa4c243b18261a2aa1024a5993091b4a21f433986d70cbd07be38d96a080b3098430183bf06fe016431181ef06be30720f7c2610c060dfc1df80590c46107c8fe8be3076a173a02cc37f077e09841da80d900b2304c5f383e90e7501661b0863104c207bc1bf834f010201621bfc1ef077e3ed40b88261043212141bf87a104c20efc0f78fb502e212141bf83b50c06252c46e88df229e455435c8d1907ea345a1bfc6170cea00a4a634059885a180c1bf80590c42237446f914b22aa507435c87032d4216fc5f0437f8c0617ec1bf861e890b07bc130834f06c218c430185fb085a17044a5837f8c22522446e848501ee120c246837e80b314bc02c437fad160ac41bf42618cf20efc1308cc909e60ff433c83b52ebe3302130c679077e09841e58bc084c319e41df86011296237c4749155112a1ae433341ef8cf20efc0f7826117922f9c5da8c1305d6169215dc41f19dd09860f783bf04c21d0463b83b50575098633c876c83df0efc33c82610b8a1d5c35d877b06c218c417c875117c62f7c4d085d503dd1d463768df5211e25aa2e2c261077e19e41b086310b8a1d423bdcbad1bea2e9a2e2c5c507962f7a130c3bf0efa09843bd44d9883e39c41fa4261885a36d413084d918e509866da866504c11df63bd83bf0e8217141e58c448ef719e41df877d18520eb4611476d8efa30c23abcbb9178a1aec37685b312d51d465d18bb92a02180458c802b0e0e2f0a2d4c4090b511d0630186288b8b180c35c85c52e9d18d631a8c0e8e431c1c5d746758c0606a42e08aaa8577180c332841f18de19d4625410b8c3a331206cc41f084a300a051c5530145031615d810b01b20312383c1190e8d1b262fd8c8904a50c663a383192d41069e30881a68d87568446f46a1894244ca340d38f17b919e61b082430c61198612482248cb3453c326c8dd2b1518c61df86311c4a049a318c09d0c62002c5e081270afe185c014842905a606d41da8c028c6b587c6014631824e02740058b1511d222548ed8683076a1872312cbc12a0e300a311c61718262f7c35c8937111200a430f45cf8b66173a30ec6a71971186e64b89671851173e2ff861f05a623a40da889518061cec5ee45c58a4e455418f45ad83e213122d4c6a522e115de29f861100da2444245851981c6480a02cc60316aa1d1c29d80588a17029c3614127877e049a262c75d0ebe09ee36480e2833f06740dc4127824e02740cf827b098a00d4214818b21ba0f041fe94dd2cde57c453284eb8b822ec2262c4c518e6180c31483c1181d131601a86171f6e00a4b8281691a421b944bd42f18bf605a407493de859b218c2d4427b824e02740cf827b07fa184421483e326d909ee093809d033e0b34308853f033a142c262827b0776180c2df8c711a3e35d4204831f055e130c17844c58c06520c30f83e311b90b3604e84290a7e06741e086110bf6520ca448c8904a603dca1442338a7e08ca0cfc09d00160b3401a8cc507fa10748ed94e927b2223444986e5103e22240b4819f18590c562ac80eb06761c1418a42cd824e002c04e84c5033a0b3427591db0b7e1dec61541b98b7e06e228ac5bf193113ae27591da8a170c5429244eb91262224a6842cd833a0ac4b8282cd23b6224c44494d10cf20f040dc84eb0a560b1a275c5c117711316b098611033a18041588cc3085616fc673870300da122c07184c5185218a41e08bc0898b14fc30885fb059a5bc2143c5cf050d08ce16681690f760c1c37c81f082cf47b47398658824f0274005812704663644669860302ce0e54640416787fa3edc0b3925a8467049c04e800b04660f2c26244d9a3fa311a262c4c518e6180c2bb44c58c2e3edc150c02905c508ce1e58cc483170b0ca7441278016027411982a10316049a1f4c6031116224c8a78889046e187c07b87470b29062e1fe8603083a476cba8888b0a4e453c8a5823701ee50048634127854210740938c3107d2118c5e4818b0ba20a1c66785bf0c022492231c41d155d0fa60008b51104a327a093c12700020d1471a8462854333242148603054231dc1f484af046e03dc3a388431b1a1c0c2df8eb287d300041f48d24854333240938b950b7217041e08c1284670274150823288c7185c16687db00025482119c00b013a118c26284eb031608cc2e8828705c6180c2df84d918e10a1e2a0828689d710a430182e329061d1c07b8237106225145274127ac26104c7668169059a049c32285f105621e3c6ce42cd88260b3226cc289283d1316005809d08c6000431884d716c9118e2318c290c0215da231c0810002))) (q (ReplayFast.packedGroup 6 0x68a097c2912dd62dea070c00501a20d2c00f8cc92a022d22002c34b01a230a4148801f166e03840028c51067e4582002c53f188a317459b871b0c825bec61b82cf0276096c7c9800502623c2a070c34b01a230a43018c45003e2cdc0138c7681a30384068834b0dbe10842ea8291022a324a068c2bb01c2007c06883fb025b107c92d84451116453c8a583e3227a387430885850071034600f80e105760a440688b6316d6180c1fd84dd083e5af4222818302ee222c446847921c5034614880d1083e180c1fd820d24b65af4222812f0259034630183fb1706137406885b30b7e199a15dc0e1003e0d2c2448b4081c30aec30184d50522038462089e107ee35ec22f40e18576007c070860307f2107c8f6873b1116453c89e914b1c3a0d4c27240e18576135414880e1189631044f0961d08bd038600f84d505761cec445914f227a452c1fc841f0c065d448f6831d0a4e14ac63e80e11c3913962c2803485770d2c611801f0c021084a69888b1126452c44487cf0e061394ad782ba89cb0d2c3008c23003e139226ac34b003e2cbc1488b3322a6255c22f40e18b0a0382244c42105222d141fd820d2d7a40c41b3855e800f03fc00340d18c06187c17188dd229e28e446f881f080a44149e080d102be11e68a7820f01b310b412780d886c70b8c651412d911622340c18177229e207c89e8237210a3694019401f86c6007c2df85b308f204b2242cd610716358a23cc2912dd612146b0412d86c616cc2df801f08f204b21b1c01f06c6180c30f88df103e1354b5c801f06c6180c30f88df103e23741a5848889ab0a443f68c5c86c70d2c1488622825b007c1a583630b7e16cc1cd812d1b221d1c6c6412d852204b4413893909aa1d1c8c78d1e89ab1694690412d825a5ae4242c7471ac50e6e638874718e50d8e14886230c06187c46f9155103e0a4427996b91ace463c686421fa29e452c0b3c4fb147104ee622863518b9007e0b384d5003e0e6c33583fb0522496c2df85b30a9a343c2428d10825f04bc1fd841f0c06083c8ed966f11165af410f914f2296093c0c18177019644f411b87cd0b0a040409d92ce825f083c1b183fb1e3a04bc445439b8736007e148801f188238fc1488c41229e452c29685b304e21844623401f8cbe107c1489721229e452c00f85b304e2184463044d582ce1354321866b883e0452321c643052219ac2d985bf1a221d1c687466b8c06190c1fd812b052216cc2df866b09ba199a335c5bf0b660a446b687471ae1199e1fd841f0c061cec445888d2d7a453c40f8179030a44f411b821f00662ab43a38ab48c87107c3018e7289ab059c26a8dc70c85197ea8f873a8c870a442d985bf18c21d1c62f44d5869614b426a416782ce0d2c32f83650b6616fc321465f852216cc2df8cb30e8e32c2321cc2b0e8e30b2279c6030c3e237c8aa84f28c6b3e8461b46239852162eb758cae8913452c8a7812b052232bc62e8d0d154a50740ba8a39220a4f04202870302be06140198843055e358c261848882cf0d2c0b3401f8522007c620452d883e180c25944d58522310400f8c248873571400542418a5e162a0ddcb7b07962e0a044c017031e12fc044403faafe00fc0dd852d048100fe21c84d523a2062401f85eb0e3d0d2e268834b04865bac005434b8c46090c00581bf0c6a537c6288b3714c231dc1a587ec8c6b090c00581bf0c4f068c3f646259576562a311c2432af2002a30ed38f18b5186e9c791431e3913ce2798c448b9f16cc31345c58bc2588a2d2c6b91b21145e121800a89eb06d43b844f38d7231da278c96b0dde0442244c42905a606c4a4480ff0912056215cd1db29560ae2244c781091113966188027165d09365b28ea91a4904be2ea841f025e09342614485815612120b3c6010842059a244c6030c3e237c46e820f05a652246d2887d00ca1aca242c48329ed11e66398c7108db1b44055848308f10fa644694d28737180c27a873a86ff2e6c29d842d02990d4e39d86f711150d2e2df819d18e10aeeac58034853733240ce8cc285230f0402c40d9947200cc0ba40c3836a145a02cc0c500b210441b08631056a4ecc02c83610c62030c062c3b50cf201641df8525014616ccac588dd229e189486e829b177d028e02c841106c218c415a83bf018a0cbc9d985c72b6614942dd80d90576028a06cc05906c218c415a8411018a4ecc29285bb065e56cc1df867923e61872062c05906c218c41df86170fb656ec30b83bf0fb619e406c80c50afe06ac0cfc1d9200503661df8679018a17fc2dd8f770c39031602c852506c218c402c80c3865a185c1df95ce8147180ca63861f07b6319a02cc0c500b20d8431880c301b2067c14880a30b66190a148c0c501b2068e2d98034833f0efc062861701b200a433c80c3076a067c2d98bb117c60bac603419f8b662f1206cc05906c218c41df80c50b6203640cf9483076a030c2df872305f226f41228c04833f17ec20996130da2154411586c909121394276846d0a0201cc094959b0b55028e19a80a281b3036402c80c5076a030c1df879b033e16fc5f08c0505d62eba0cfc19d00b1036606280590cf2067a062c679077e036430080c3018a187c1da89590c690446107861f11ba453c46f842d19ce526c0ba8a391b4a1b5c34d87810b0e19ac7b180bd09e103660618059077e) (q (ReplayFast.packedGroup 6 0x1adc00382e105e22f6c5de85b302c5001e001800f00b21894003961f07722fda007c00300b218945fc8107000601643128bf908422eac1fd800f03162ef41a180332e422f6a0c5c0030c4a01645fc84211756003c19a83fb041a17fc1a18bdb2e42452c9f987cf271e1c0c3a582ad10fa0f1cb5e8161069e2232007c00300b218945fc80070e92003a0b1c5ff09e1041e210818a81ff3a145d44033843e5bba007c059013a003c5ed402d8d9a1d82003c29b00162ef2001c3c3000a0c04001802d063a001418a80070c06102407f861f006620740b14007800a0c54001802d0c060c74151812b000e188430f85b3020e049c2948464800f1024301820d11ba237c8a7881f01a2535c91884290076093c11a8007046d041e2df8d8c81ff1024216820d11ba237c8a7914b049e207c8aa81751472536ca0e80d129ae48c498494b301fe04040af87630d361c3401d8673019900ce8a58599043e50746c8870b1a8d000e016841f063a0fec301820d054604ac738913d046e0194b5e844502be222c446824f103e1cc40cb9085000600ca00bc017050d00b60df8005020e0cec0168cc9065a328c30093e5127e45549f48caf024e16cc1a9402d863a0fec0028107065a0cec2108445112622241b2802d2b16049a083c00506020014111831d020e0f042c541078c020c741ca96eb013900b6016809c802f005c083402d805a32dc1d58cae86a70d8c664431d800a0c5418e43438dfa120415d80eb0a710cc606b8330863b0f0c18e41078ad2041a18ec00522820c740df8c2918ee001430b87db0a8203ac1a18c51149e0b8c14c89450b6614a44188dd707350d0e002832d023205540558c710a5243fa18ec3cb06a630c41a1831d22a6316218ec60307ee19ec3108527063a00121a9c3cb06862b549cc8c6f0c3632021a1c3cb07823192180c0eb0a820c0218ec0eb06030cb497c42f186661a1a172c6050b1d02a62d880a883e700240f942bb8e921cb2147c7d5051d006620780188477044c11d42b7813a34e2151c2c10009028e0f080a285370d84318412786c2049a126c3610685035e06b82b6848b18242ee41bb842615b2012c215004900862ab8020805b00b40054185a65614820bcc603051212bc20485a927ca1a940ba8a3902f2061401992308263100409841678b3224b2098c187026101fe03f8b32827716cc61641318c061b0c30f400587860012096c1870b9d03ee1ff825b06d9038634582ca810b12340db402b8c4a32da007c3f923b6496c10f888a800b003c148802b1a1a38fc042800f069600ac64b842d000a2d94300914f057a08dc68380f70c820eec5cb4085801e00ac0028601049a00ac007829115763432015c12d05220d2c002800f0c0200ac07d80e1010a1884293852b033a02c46b0412d800a00d4007802b05220d2c00280e12b1502163918caf0c4214ac312808481c303ec391860111ba237c8a7914b025a083c15e81751472536ca0e80f701f21c0c34d83ef1102161c070412d91be45549f48cae81f718045a4865b125a24dc8aa914f22962224310861f0a4e059a070d5af006900ae070800f0c02001414880fb0056359c31085272b1600d4058d3a9063d00ae058802a81f700ac00786010522237c8aa802727d2359a070c02b0696003c0588cc880570d2c0078601000a2d241488b7b07fe2e54ba7802b0d721bb42938b8f125a25ac1c5914f229604ea007c34b000a003c07080fb025a107c1fe94b10261068e36893008263180c1fe8d7b083e083c11b80f7088a222c098824f08be0274ac58641006904c620f860307fa0c746bd81311506117a098c41f0c060a4418e8d14825b0a4464983f72b16180421094d1063a00d428a819d193d03ee007834b11d22254ba488df22aa0a449f48c9281c3003c00282912af22d8a007c0e1025a0784098841f29d21bbc10783f90e76222c12793d90c06009c8a7823701f644f48a58d7b1c3a26fc1228763001d04c6070873b1116453c89e83eb21b904b607083f9000a04c4096841f23fa00d43018291037643749f485bf125a452c1bf4131800a03841fc812d052218940dd412fab7e4fa2070d579025e00141a5829101c248048f9852b0b661de4658412f800a0d2c14895791689038665b82e51689021614d8034800b001400fd6cf07b23b140c4957f01d215049f08725014a0bc2002c34b000a007c04282910b1603dc27c40d1ad720272042c34b003e30a41488c5d000a03dc04d8174803f007c042860301a20012042c01f06960a44042836519250216042801f06960a441e3888d103e51441514085803e0014042860301a303dc20f823707f63bc2042c01f010a0d2c14896eb1925021600280f7003e0344b75842107f6083404e8601055e476cb5e808511162234387914b10ba21f470e8301071a1d9c0b0826081a30464002401f800a03dc14880d10c06107c11b914f1116007a068c34b18460a4421094d3111a45541bb401f933e198a002c00501a2007c14896eb1a19007e1a580d101c2180429f8005003e04c4097945128c6207440f914f2296059e18f813b82ce00d2097c01f01a204bc00241318c022d24a3194610a5604c466140e1800a03441a5801f0522038464b8b651a1a3494301852f0c423a0446f40e1800a034400f80e10c0604bca31867128c214ac6c681318e8e) (ReplayFast.packedGroup 6 0x207c0688601049905ae0358001001604b462c40ff827601ac00080ff16ee0f2c5b840ff80060e0c5f6870301fd05360358189163d04ee0358001003a2fd404b806b000200740418b1f0a5e48045f641318a7e185410992e1091a01b6036853f0bf60c1c2b8848b0bea13042b385188217042c000406b800201ac085c329001502c6a73881f0bd901ae000800b2dd604ec0858131000202c4300800b0c4a2ec40ce8baf0a5601aa09dc10b026202c4000800b2dd629845da410b826204ac085413188560004005813107061c0cb7a89be8263000400580b102625bac58b41318006042e002809d0a4900ae001802a8163000404b80b1025610ac000800b003a298404e80352af2041e3008c1327d21fb429f892d0996520a058c0b1012e0002058c0010016100c3008083003a2c9426e8b2d013a00d40ce8676813b0004312800a80030004001809d06c602c4300809d0002000c14d81070652062a083d405065232bc2e083fd01b70b0c4b540b1813a0004001829b00062ef4215860102b24fa43f68bc5125a06e48a585530299027600080db06ca000c04e810717510276001940517da0f2c5fa8003000e2fc42ac80b10139041e04e8003025a04c4b5c8bf10ade20742a9832281b7000406d87410c06000c14d8107000e5bac5fe8289095e1bd2083c003053604acb758c01135a05e206dc00100060a6c08380db1b6a180c085832902d63182085d40502d25c14372832903ba18e206dc001020e000c14d832901b6042c63240db9b6a501406d83fd0216359a083c003053606c4003813b00060a6c5d59405020e2fe209dc5410006100c09d8541000650140b486e50f864554a6e831f181d06c60d8800317560a7ca028bf88363150400184030c4a036c09dc0b11761036e2a08003280a05a437287c322aa537418f80da8217170417140db8c2e0a846c8400181b6000404e826f00020274015c0050c4a1492000c0db0362000414d802b0c0218a4b758bbc80572e8c1948c24800306c406d802b0856001429280010dfa042c206833907721f5422c83e105e6031c09d96e5246104ee09d8689184d042e21585ff043e3894144938f0215087e09d89251851042e085821e8363084421581db0bf608dc01a80db005606740d881b90c9509865de819d03721fb211bc0db03b60a6c0ac86a7162a23a444a91db043e18941dc8cac843f189465741b18a7e0b720acc6251779036e10f80db013a0a6429280050652049eb758ba881b7036c10f89510b7220ac8aa85b30b82049c292800519c64fa45d540db843e036c04e96eb1661036e10f802b02b2001406d4159885a083c292958b09ea16cc46e88df11d25224169815919ce22540d887850f020bf431291db04c22cd41dc8b36843f00ac10f8237013a1c8c115803527d21bdc496416b82d6252a11bc02b043e076c14d823685bb184418397190aed08de0ed8951229e237441591550c06562c4a5842f006a4fa43a6421f8056076c1b6970501b7036c01c842d064206745aa40db800a0a4431280da8057087c11b860105ba00140ed8525186200ac14483b5271e330216ec29b0b422f2211bc237043e0b74292800514c20d8e137809c85bb08dc5308298849b108470d42378c02087c5a88b4327ca251444482370a4a00144a58b18846f180410f8b51046e2d0a10fc21f049a049c16e865912a10b7616e821f024e587c5c683b300b10b7610f8127049a180c11bc36327c9087e16e821f046e08ac292800506ca2fd2115c42d0c06083c2d98565293652246738f630f0a03e41f7421f85ba08dc10f8525006a001429786030c42237c40f837104d2180c04e842d1c360ddc20785fb0a5e188446e88170e06569c07b86110b320c9c158857104550dde04e832917d90dc6002809d29ce19c45ec421f846e14bc16e809d0c06100cba086210dd6237410f811085bb08dc16e85270b72254441889452c3a453c46e84290c060dc42ca958b1296053460e4371800a562c2924237846e0a64292800506db2c7c1b2c32901390a66312809c846f180c214829917064f944a28831111208dc07b8363007214943a3800516fa0f3459043638ed2251214cc6250a4a001414c832916590a66301842927ca2514418823705320b8c29385b101ee14940028039073e2d521a9c4032e710d3e6778b2081b7036c590431bae9e2d8a14fc603000604ac20e89ad180247f4a7487310dca05a45d5401d803a00120edd1410009063e002829117b62c84600866917790626292800481b71a0c5a240c5818a2c82037c1a900dd00760ed818908f6063c00e80da83b70fc40ed83df082a089414f8228831f18540c7818908f6069418d422b898208aa12ac71b0a7e09542b384c484ab190438d96250a7e1d7c37c96291c66095496642478da21c6ca764089a8d2091c0e18088845b49749bd822c8687208440d8378863b0cbc8ca4301867e1d7a178d25d26f6089a170c3ff04b60dc216bc1190c810a8e17f839c850f09fc85842018e36140c08c82d6832f159410040d181a231420b1c0030c4a0a440b1949d17f1058e00186250522001c019c3cb1801001e003803302c6028c2dd85ff0c3e23748a78197280a1d545008cae832f001c01981630bfe028c6da818b8c5230920b1c439006715cc003400f8f26589a003c5590006003ca02862500b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c01580010e46009c00c82f913da31040178245003900be0138019005e3184599802b000214ac38d96a118bd00be0138019005600145d580011b6a0076ae28c248017002c292802f0b660072017c019004e002c01580010a4a00145d58db50d4e1bf46128c5b1e8e00ba005c0050056009c300800b0146016403f809d004e0004686946328a21e54ae2853f0b7620742428cae80b3002c00280588147002c0028525014602c4b7685d5004e03fc00040b18a4a002c00280272dda2fe2051c5250016001401380c516f616ec4e1409d8baa1b7c21c8c9280ff2fe436f8bda8017001401380191756382462e4005878600ac00080050e4601fc8de800b1c4a002c013800105f208ac657407f80161934013800b22964e3c1dd8b7880b3009c0628b7b0cca145c5a2402b8c02016405180590c02009c00c861f11be207ca6b802b003a001470394630c522f6a015c0590c02009c314802b006700cc5fc402b80b2180430f88df103e10244b591552612009c33988dd22960004005938f022200ac0e0809c80b31804013801900022ccc632807f0a5e149431085b311ba238c8a5880f0c3a47cc62e86d5184a084c1db8bab00b237ac07b8a591869028e01385c10b66002c2928c01018a19c45ed409d804e00645a28cb7048206f2015cd5916f209046af4027add61fb42e087ed004e000c00c8001013a028a013d6eb0c0200ac3f680b10b66149401a8027033a170400c85bf175d009e2e08019174e009c5da40b1805600641948b16814716cc275409d8b7e1c8203ad14f01b101b60758e10803b000400e852480b3103419581d6805f084c21a82b5081a38441f980f101be0d640908257005d0076195840d07b6533a00cc059280a007400c80a30b821b8c0ee80da80b303a4000801900b2171c00e80a300da01d46498601084217041fc91ec80db01b4000801900b2171c00e80a303c201d46578c9306661704203896b0dca1f548f48467190d01d6000801900b236d403a406d8032016400e80a303c22d14216834f00d9016600c8e09013a016400c80a3003a02743008cb7004e450464940598c02007400c80a31b6a149401a80b11296016446e40b19ace19a4686409d803a00640518601168a2e0c2168db50b82339c292803529121c0ca75831a80eb00d4035c2110e3601aa02cc6110bf616642a282b1091a15c4159401d86520066000809d0256076c02c8125003200745fc85c717b60b1c293852b17f6571438d8f95177a0d7c01a401d803204940ed8059013a04ac00083b917ee0074293852b17f6571438d8f95177a587c01a401d83b6006402c8001024a171c5ed89ad0e460be412280751779006609281db013a04ac1088001016200642e381070a4e189401a871b218e184400e41078c02188416388e9026e2f7200cc0b1024a1c8c0ed809d02560004093852b0c4a00d40858107003207bc5e141079806109c083410b813a04ac3128035000204942fd872303b610b408383330faa0952058c12503b6027409580010162042c01a8dc72b8a0164130410b824a000409495c503b6042a094c35301630ee40ed809d025602c401a81250002049c29581ef181902c61dc81db016100ce02c8032824b027409580012282049404e81db228217ec0958001024e149c297852b17ce30645038bd704b6189401a83190e8e37a40d341278c023942092c243031d042e02c815881ff090c5de40e984860002068c41504220342028c2b5086a137c094805081a32bd438d8051865e0ad421a84df063a0a4c028819505dd0276000809d0006034407f85fb01d20844121854102324cb45e288430ca21b8207fc0ff01a20274001805900020f2c2fd80e902d2150408c94450dca042c16b83350e36080426381548217300460e83f70d6a210a07fc0d1013a50140018c0f000601645fc80010fda1c1ca4140d1813a000c02c816302b20274001940506be02c602c862517f102760ed809d016200e400c8b19018a1fb49f4816716a902c60ed8625018902760ed8b25084202742928b1d23fa01b4596409d83b62c9406283f70b665bba036c0010e36084401c806b8c2256bc00ec12500d9002e00280030a490006085801d00d60004005834b024d007600080b1012e027400e808300d6002c1bb83f72dde16ec3bc856e81630004041800b0162006431340b180d6000400e800b2af22fb204ec0010c0203fc09d80d1293a02c4035800100160274292894b11be207ca73826881630004068949d027603fc300806b001602c459840d1827603fc300806b0002002c0a680d1025a352a0a6c13b00d603fc0f086010002002c0a683830e06100cb138376829b2dc4b838b30827704ec00080ff012e020c30b814d006a14941a2816b03221f6c752416b8c02252c035800100162384474881b112a18fc6a281810c65053600080ff012e0784300806b001616ec1bb8421096504ee00080ff012e020c300806b00162dc4096c63f064a224a07fc601000201ac09d80ff293a05340b5812d0a4905ae1a58bd917ea19c45d4412d827601ac07f814d0c020004005816b0a5e188446e914b271e04b4b2996eb189d04b60358001001604b45d4414d80025274219861500d6002c58f814d2ca647440ef8b6e81ff04ec07f812b00d603445fa816b0311034603586010002002c297862111be) (q (ReplayFast.packedGroup 6 0xf9c1e9c1fd092d0f3606b854101a6029c2f2829b0bc602ac00f851f02320f0c013429b891616bc356962881a707b4069412d8a821914075812d0a1104de0f683dc815707b4075854102b6035c07581ed0a8202ac053850b026e4f7428385e525ce5cba0f6c3c1024504de2a080eb0a121c14096d35908a504a6094829b026e098c65b4129825230040968d710b6e0a6c09b8cb70c1e31940cc817f079a2e0ca6c8fd1103a20842e988c9103635b434f80911abe07b421b95f6879b04dc65b83cd15aa357a1e6c12d1ae215940948c010b6e0b92094c29b0bae04a21e5c607035614c209bc061026d0006000873e876f0004ac043b380021bc2091c00102450afe00082be87570004315439f800255ca1cec0012ad90976000825c87370004af94397800255421cac0012a850e3e0008d82871b00045e3438b800229ea1bfc00117c90de6000898486ef00045c5437180022dd21b6c0011a150d9e0008ca886cb00045f9436380022e821afc00117250d66000853686af00046a04353800231b21a7c0011ab90d2e0008d7e868b00046bc4329800234b2192c0011b290c8e0008cd08643000463f431f8002363a18ec0011b350c6e0008ccc863300046174315800232fa186c00119690c1e0008cc685fb000466a42ef80022d3a171c00118210b760008d8a85a700046c942c78002344a161c00117010a8e0008bfe854300046b7429f8002359214dc0011ae50a6600089cc8527000460d429180023022144c001183d09be0008bb284d3000460b426180022da212bc0011a3509560008c9c849b00046914245800234c2120c00117a908e60008cfc846f0004672422b80023382111c00119b1087e0008c8e83ef000467641ef800233d20efc001189107760008c7483b7000463d41d78002318a0dec001167906e60008c3a8363000468041a780022d720c8c00119f1063e00085348317000459541898002315a0bcc0011aa505ce0008d5682d700046a441678002320a0b1c0011b0d05660008d98829b00045cc4147800235aa09dc0011a9d049e0008d2880c300040938d730bf24e6c6b8961f1abe01841dc8d6680c3018426c8c00824f00042168061180235cc0968d7129921f5c0938d66825b000423f8d72824f453c1104061800235cc2fc80611ae2001c096926280c300046b9860b00c2049a09bcc65000212f46b9412d800235cc3eb8126825300046f38d72824f049c0198b82824f0004a1e8d7280a31bec7198050824b15e424d81ec82431eec3de809882230f54944410b8002315cb7582b6820317e4a7740d381d63b22013c00101d202ec6638d491b1e181c6b296fd000203a46c98315000203a405d8cc71a9210a46b28c75080208346c78d23055e0eec6bc834d036a1e242f0802706ae21dc15140bb800203a46c782430002048c6a4822300022b546bc8d6518ea08342e28d22813f0ff41ba8bcf27b2138c445888d0ee61dd4373885d049e207ca6b817703060d9c43e80bb01a61ffc33787df0cba0404384809e820f000468d87891a5903fe0008cd12bfa32a2074c9f5037e55e41dd802a81bf0004b758c7a805700046b7802b196902f63028421041a5c848a7914b147205d4a6d941d0f0a161c44280bd07dd036e303873081b317dc24840c5800e00d42e88de7018700040198007006a17445c080891b8e2d3a019c033000e00d42e88de68067001c01a85d1011200042fd84e10a7e001c01a819d0c221744108806b05ba0ac401990fb0ae2159c0f886cd265a1304246858281531c5405480c30d5612b489440c389720c32058c0011a4658146b240a380021b4a04ec60b00c100fe0008b8116ea454c5c940338002362c6a783c91999001e7db89f5000d00aeb0f8d5c800f0004015800704860eec6ae803307863592019c00108360e3c65a402b878600041dd802b0806001c01f80330be632fa019c001000e00ac1dd80330016171c20186070186197c68d4033877600ac003803f006500ae3bb80010776001c8a0803f198e00046bc8425036a0d346918789005633d203fc00109c22e4a019c001169e3c645c5400793ea00040038033056e2dd402cc00102e500ce1e184d1000e3edc0008b81196a35947779512805f0004b55400789a255e40034027841e100c1a683d31749001e01393ff000d009e1e18026804703f4011402b81f650cc1cb400580020012013c001198e2e4c6a480fd00460eec6bc40238852083c20181b5069a1e245d28239105620bc416886510c221e417d8a94800f27d4003401da7d2181435e4007800e00661e1800b80021382003c00108062dd45a78ba10c0e1ddc9cf93e4800b1b1c68d40039006000614880050032000c2d180008007002c3008629000a000400e8019000e000c0138022803b000400c8005004e000c005800705ae32cc5fe86651ac50066002801d293a002c300840903ee0062011c65717f9007600e86010c52002a00ec00b000a000c0958027180226b40bc8bbc8033009c00280030065002e01380190002002c00e800480170064013800518ca0f2c62e800b293a3092005c019004e00140018bab1b6a31842e0800a803b001c16b8c60801710b40a38005803a1804314801d005e180400580050056009c000861717b651443ca881f17f6237c38d96a1004500be00e8601000a009c31480c4803b) (ReplayFast.packedGroup 6 0x4bd40ff9359020a1142004cde7001106b620f96bc820b0234495863c801307540048171035a0cec196833706fa0e043ed81d303d204141d487b883d307bc57481b883a71f6c1da938503a507960f781b9076e5af20eac081035900260f181ad08220cb419b81d500120b7c16a826d06e615040a98117066208541f983a5087507562a0815f065a075431d83b52bea0caa0eac41102be0ed43d5838707be0d54a50966d0cfa075424692ee835b01540af833702464f1c2a5926b0c7617a40cc81e3078a1ecc3d583a1074a0e9c0f9845103f63f547e98fcf1df212e423e405580aa379c09140559bce104406b815f06760cb419b80eb0a8e054c08b81130cc20ed40f28171035a03dc066837d03d211440f781f700aa087a0f4c26f2d7a0b8a0f2c1ad076a1f6c19541e38e3a07940f181e91ff5079678b81e51e090cae7ec8f23212e41440f483650517090413f829083a705c41be899503de06e466e96bc835b023459384ec82bf009c6f385d7004d052e2f3814b095a12547a8414b9e92128488f40cd872e05ac2148306818b1084ab54065818a22341b1806513f62cfa032c36300ca098c5a840c5818a0f1c5ca40c58b3e0d8a032c3630bee0d8c0a58b2d2772031459f8065172903165ca814b165a03341b080c4829703341b1814b172a057c5c681ad167e4e4c0b893fc835b057c5c681a9084a03340be860927ed066e2b4819a82bf052c1dc8b94829755e4066c12906c60efc5ca80cd2876019459f40cd876a2cb45c683bf00862e52032c4091316107c22293d929d2222c4468673229e452c40f923129ae00ec30487cd283a28e40ba869b0ec61b5c032815f01720332092c7d71825041e163824d2e0e0dfa080c9fd0202090c09d410195aa0d2c211810103b6025c16e8107020245040ed4101a93a2b541a5842305ba0404083d1fd024d040656a834b05ba108c0138aaf04d101862b282e4809f018408081df020e020420983fd087a00d430284dd0296183c02781d30249052e0058260820f041c64d94370f120ed464a41078202077c040810103be00d400383c71116453c8a58a01076a1a02080c101076a041c19484bd1935040603083b5020200d4083c3c7286e22344fd8106824b1d4c68241018202049419485811a1104961fe860509ba34141b6938f127e207c8aa92312966031c3728a3482034e2c1948107286d01861228de71a5e09142d885d70ba62f9c695814b193e06b40ef8245024a05c40c0810100c1049630381ab0aca0a2c69283f5105a1fbc2c6881b1056230c092428b87721a7468e41ad885a0f2a0a5c2450bae2f9c2d88d2f035a077c04b8d250aca55e417281290516052a0d6c2450bae2f9c2d88409048a183cb4a81a1035a29a468e40d983be0cac06c835d193e0dac0be836103c206647e896b90b6e170c40e88211a5e34ac8a7886f079a0d5c68e43cd8f2228e40d092b30e3a194c266944886d716c42e481971a5d0d760ef835d27da16c42e4819719350d760ef836103c206640be855b2d722074410914f1192206c462835d1fa217241b58aa319ae181c0d58565024a16321b5ca011a4d0d763e985b127d50d5e1a68a54865703640ef825502fa535c40e914f2e0e575c12683b904ad036619580d9048a16dc2e18329033a049a06cc32b0b620364307832b03be16dc01a946d06ba156c1ab435d86ba170c695435d8b6237fa1abcd1d06871ddc1a696ae8657077c19583430b925c1c1ab949d032e00d21abc05d1a490d0e0ef835704460d0ca4e8260868705f41a194d686af0934b8381de8657077c0be836103c206647e841df879a077c19581df0b9207e42b98c468657175c5d341f986ba31140ef832b1846183c1ab87d306d624fc4a091550fde0f342eb85c9174e311c34f8c432e3610dc372915b15aa07e21e6cde703bd0dae625832b1846077c1218c3f2bfa11fc623435d877e3102195c32b174e27d40ef43578aba077a195c1df06ae0cac31b8c44846b1824216954904690d5e62381ab0c1210b41958c45046a20c44a283b90ed50cae195957918810cae30483fd0cfe0ed462142ed8512540413742d1880e1f0a103c6b9025101be103806e8457101442d82d0840f0ccc22b8003877e000a070c8231042216443780e080df01bc1df812282170204091406f8786081c04b836706e2042c12e833906da59dc207822b06ca023c02c82b72d82096c7b58f0b2a8a02d4024919b217601dc2498ff3204e01bc816420786e2042c12e833900b20db411582b704b60dc40c480cf080a0ee41ab820702fa467c09b420787860d92085c37100b2081c085429bad5a5ada103c20722820db2103c2c12c990276003809d006907e629e85f72cd24bb20cac3ff055e096c42b82ca81f70ddc161914104c21ddc9f4893310de03ec0d340498092011cbb54137869a05f41b540f3865610c4079940500da0c6437294b3125a452c1dc82b5062a4e3c191823b02323dea079c2ef00b20c34079812dadd60c62079c2ef00b20ad4195840d01e621ec1bd40df85de0164b75830c81a705ac13f83448157081c24381948143037c0a3402781ae034c28580270ad602841ae83d2804f04dc0f6812d01a6029c09b80eb0c92009c23a9444804f034c05380ab0c9209e4050813703da03ac00f854101ae179414d83cd124207e4013840d05da))) (q (ReplayFast.packedGroup 6 0xfc0c5800f058651b4b96837681af21f420683392b2d02261218370801f022406b8089009e00fc007810506ca0b5c1444105801e0224a4e812b002a108406a804f020a57145578188820b2abc0b3400f81120354a4e812b002a0ff408b935108420d8401f800f020a041c084837f05220e0cb9087030a6504261fe804f23b6222c446914b10fa207c8aa86a302120d4c3c985328213092ca6b923129664c240b0817b0ce61d94084825710a21ba43234109849614cc386865d0506240c06592ae820b022408b9351055e095c0828222820f0224a4e812b002a1084a4e812b002a476c445885d2a0a0e0a007c3fd0bbe003a082c089293a04ac00a83fd022e4d44210892f111621d442e82f92b4a09fc3098b0f034240fc1a0854d07260f44ad8830281130efc04440ab8dda0562044c24300b202ac04481bc81573ed41af8371011206f42698193034a104c0b883b506ee00fc89d83fd111622348aa87c30dca02ac032870b134e17ec3a395ad04c20ab496186910a1902ae01f818b076a0ddc89d888f103606740a68b07034d022601f807f831659c41af407988e6401a02bc29f2dd6077201fc1c30ba24e64ade94df078201e432985cb007e537cade939907760f040e180790ba2194c2e58089020e50fc102805728ce106438c85ab28d21444146811d015605ac14f834500fe0d340c382d3020a093406781948157045405280ab021209fc15b411d877606241a981db04fe0426823904509524102083c1ef03ee06e411b96b923063c72055c2bf022a076a052c353022a0d3a03cc79f0ba2070ca348079277e18ec2f285112cb101e6a34879f273256f4a6f80a50a22146c03c825d068e0194b6d837080f3174404487a30f3e0f049cc95bd29be01e418040a5ab7a0f049cc94df007e0974083967280f3184c2e881c3099202ac013946928ce04741ef83d507c20294013819d24a651a4a3383df0c2617440e184c90156041c288851b00f21b343d187ad089a094203cd469033a519c1f285d10386184c3ac80790142179405480570375041ea3383e528d2184c2e881c3099202acb0596592e2e1e8c3cc85e504a206ec02b8696820b184c2e881c3099202ac00a8059237a05ac095946d28d2519c0f781c5068a04741ef83d507c209fc052819d03de51a42e8829f038604ac16e925301261ddc79887990f5a458c2d5851101510296105942b014a43ac25f82f481eb1abc132401586be045c9a8834527320b8c00a80d5020d00561af811726a20d1402782d30a9a4e64171861303ba10241b7824305ba05ac1c187030e261c5c084824d055e08ec14e823f22b6005409188db0e7a56b418b81ef1092167413f80950552439c7dd83ab21d1005608b804f05a603d400a823b06de4e6405986ca81eb184c08b823f020a039407a4109809e0b4c1c187130a9a045c3098009021212340e8845525020a94357818c8213013c16981170a9a184c084823e820f5cb414f407f8e4601fc027d49d009e041c0a5808103b9052e027949d02960934203824302d6463c4968ad5134e0d12027c151083a47f40a7810702961c8c0274159934e24b41684153810206220a8c24302960eb41b6414f820e090c0a791fd076a0e520a7c1bf02960dfc0838361029603540fc824308c60db2083c123293a090c0a587230fb606fc041831322261bb408381de81af035c08b800929422c3c1f081cb03a203d491081508297527439187db00124192082c1172811040e385941f2b92574c22d893e81b72074b0a40cd8182127c7ad40c180ee02e425a849d1ea102e625c84b70d4101de25197350976129489740678202056202ac14b0bce37bc6ea400980ee00241da8122801301dc02a832d0a8257d4004815f06ca0904033829080ab450402a80b9030a01de03b80088173002403b80b9065a1504afa914100aa00242d883370182019c0c440c1819a2abc183840914d502e6196914100aa002419b8077019a0d14557835280ef1ed42ae406784fe1ed482840558012015403385c90011019ea5083e107aa0cb458780d70676048c03381d1039603d4060826d06260bd2033c00900ab045c30a854101d6147c291815300ee133c98640099bce00240a18149010e0cec1968337058204ac02a80db045e2b5458795270fb606840828f7f20a23e9c1e380670172223c081881b100e07ac400859a820b549c0b581ef29160d1206dc3370012053c0a481430246041402a832d01b605ac0c483b7155d061619b832d037205fc0f240db866e002406d830708520cdc0a781490286048c08281dd00aa06141e5831e830b0cdc0a781490286048c08281dd081201540438747082e0b7206dc15f0012053c0a481430246041402a832d076e0f1c445914b01b6044c03b81850906431c059804d0a121bfc3624185955e0c82089c51f0a421844381941d0645041620880d726fe0894124807725ed036e19683b722820f1c445914f14fe2abc18c40558286053c0af833b065a0cdc160812b05320b8c1b2914104de041491180550e8e0a4c08980db0719044e1fe8ad50be60a4202ac2410512048c0a18149029e09a435f8055209209fc1da8290820b0a6409583830a460e342fe873080ab0154863818480ab11ac39985088013057c196833700aa00246f3854101d60b8c1b2824102a6107408994e90dca) (q (ReplayFast.packedGroup 6 0xd20b6c3fd1e1a00d40408d6881e336340808b8e81b7036c13781870545036e0c0817f03ad0346078816d00b20ff4b52834f083e04ac06882c7078e1fcc44581d7229e01aca64803481a310d419782b501a25bcc06d81d681e303c40b6c3f70256107c4cf8f0d11161bdc01a40f180b20f2415b4099a3fa3262031c06318e203c40ed816d1856026463c818b175e4ebc09696f5271d062e04c857318f105b604c8c7902da587c096416d80c60ee463840f1877e317a031c063013311fc0ed406381322ce41fe8c7908421814031818b18fa03c46158d7b2c3e314c0968435056a0cbcb79936c81e3076c0c58c7d0aaa018c37e85f718f21814210854f0a0a4bb462980f123b6222c8a587cf0fa61c0c0b68758831731e430283fd03b613747008c530a9e30aa031cc790c0a0ff40ed94370f1204b40c58c7d09ba018c2a78c528317076c3e9818b1afa2eba0c5c1db18f2077c21094d31116453c500805d185502660c5812d087a02641da8c5e8317076c0c58c7d07fa0aac445914b271e158463c418b87fa076c0808c2b2c3e5a9463c8baf0c16175c9f1406393ea380466583c7111a45540c580631931062e5e183c7111a223c40d881f1116452c0c581b12bfa32920d8cb4b17860ac464580b5011e36b48ba8cb129ce30ac1bd81712cce0fac0fa418babda062c615881f29ce069e1da8cb083174f1c64c86ed2e7e223442a886d1d8a02040b88cb10d1e322a0c2cc79278e349a0b3c88b111a453c42a886d07ea31e49e38ec51a4e02040b886ed1ad21a3c67b412d825a35d42cf834a825b0d2c1e3888b111a286c4fd8cbb04c631a207dc0fb00710226b6181d680ff04b4186406580b200e601c83c3037a0194044803906ee0d7c20d83fb036100fe8a5803e807301940de803900fe0d7c1fd835f017e06140da407f837e0194044837703164f540b3403980720194358807f03790226032965307720d7c0de818b2e0e06ea01cc1a7017e098403281bd00720dc40c2918127c900e601c808903770ed41614089807201941dc81bd06be5c1c0e0818a8073069c0de826100ca08340dd82c306ee02fc00a8039151602220ddc377034e098403281bb03160ef41af973f111600548a5938f007106ee0d380bf04c25c7c0de41b589ba02220d3c1bd036a062c0d3835f03765c1c0ce82c283770ed40da81a706be062c0de97070585069e1dc83bf04c206d41bb8427037a062c202820d058605f41a681a704b604dc435887110de21f4224893304360b143e141b5836a571403241b5837a0984202806507860dc4215835f2ca60ddc0d8d145007f4e3c01f4075ad72464c2a1402d805a14fc2d64065836206f4177806507860f041af8409041a0b0c58d837515d2222c01d817700e901961e1837905de06ec032840906be5374b3787c324621b94063853f2b6a0f8c11041b185de06f40c581b1081206d41af97072d4a0b0c1da8376836b06d40dfc3bf058506ee26b8102836b182423881a907720dda0d8c42d05dd06961fe84070499067602c835f06ee062c1fe819d2d4a0bba0cec05906ee0d7c1fe85f302f5064e0c9829f07f6075a0c9c3f70802077201fc03f00690016002834e831b0c1c14f93c503b90616302816682f7003c01a417388663aea0b3c00f0071058e12a809703bd057e186809703ad056600782a081b3036416340bf82ce0614122815902c602fc144817b05fa1094107834d02be5c4441595d682bf059c0c2824507fe05640b180bf051205ec17e81a9084a083c0af834d02e601bc21895c914721c0c415882d10f20e4c9c38864830b02fc0ac8163051205ec17e81a9084a083c0af8167069a572451c8703105620b443c84030726219413e82fb147a05ca0bdc0bf0512059c0ac816327aa005418e416782520efc0afc2d307fa05640b180bf0512057c18e96a5002a0bf20afc2d307fa05640b185f305a502fe1e1815f02b2058c1e08129069a059c0ac8163017e0c740bd923a82cf059c0ac816302e60f0409183c30fb654b40d8417b82b2058c0d081b515a20bf20b3c167063a05640b183c30ea60b4a0b3c1c5017f0f0c2e882d307fa56f417e815902c6109c221888b0782048c05f409b813659920afc00b00c905661dc82d3076a55e409440cd9e1e0a6c7e540c182fa033c7e592fb1edd02e6007831e80af0d7c2fd805900ad01de03b80c1017203347a741158562045208cc1191cfd0546137837f0a26463a0a7d10b0e4e44320a5c6cf26f23caa098c27324ba012c0ad411d85465c9c1bf41158bee18b2070c3ff01c2086a04cd57918e101e6210842b02d5003e00a853f001e17ec0ce861304260ac409885710bea1c4c38b856701c6026403c8266802b003c04b800b0029041e0a3957905b9003ea36800e81af049c21380d6801f003c01f8105add60454137403d8df2071c071400f801e041c15b800f03ae041400a95c5007a04a4084d501058d041e0078105069e108c0eb8015007e0a8c2048433025605fca6c881d1042209c8a5881b1272041c1038129058e1c2c20695ad0f960ab43bf83090c66367415f4107801e00fc15180150256067415f8b07046d041601f946d001e0f1200ac10501060424082949d002a045c9a8800f007e041c08e826f06860a4208ecae1022b5cb41a94109820a52742108014820f075cb3882a2820b) (ReplayFast.packedGroup 6 0x48c8658243010e0c54051830d200a3c7486188910f3e212c31790c0814b010401c813b03fa080c1e09527010e432c09180a50842030ca9d834e81870ff406182c706da09fc7f090b106d243843d590e481871084061825b056e09fc157900f1cf21104b00888b0f3e3a52061d00521620e4486640a5868a05ac0588286808301641e1812b008202941268033053e02c40ee80cf030e0382052c3c1025601041e1914103ba02941a1829e814b01041e18344808300e4061804100b2108405240c3807201640614041808200e421e80590326049c10680c90be60562093c03900b2075c07cc61b02f5010601c813b087a021c1cd8059078e064c4458891229e452c425812703ae0c6430d84c314721824a6d8dcd283a00d41c881af03661e0c3c380f701f21c0c36e82a7042e0c9c863804124fe4102093c13b00720f1c448884b1116453c02c81fd010e03241868141005628e43bf83910e3218441f182a9024e04a2064c13b0072021c1a683c71122212c4469155103e222c20d84e3138e535c9188a7510fa1b640c1817701920a04153413b878607bc1e0813b018606e41d993fb046d04ee1e083b3046e04ec9fd81b88277080c762413789261b02096c49306b100862588020824f1afc010409381260082092c4ad004104862558020823712dc01041198b7a008208ac5b5004104262528020820f12840104101893e008207dc49d004103c625d802081d312e401040e3896a008205ecdf50179037e09280be80a30cbc028403d8c2200f2061c43d0185035e2a68200806704ac01940d5828a4962062c4a9004102de06f83188153170c01040a184ba00e204cc059007102460488020811343e40a790f90e521cac888405580aa146c3af4077815213bc010402f83b20e7480c401580b2005403b842707720d3a00ac07700b2005415b802f061a078400782a10112207443a83b9046e0e641a7408980b2086404a401580b200bc186807705f201bc044840d013224ec49f80150b120a8438194588133022402c802f237a0c32044c059058e540405f802f2b8a0c32017c07700b208640f0802f01320adc04482c728a220748a794c902ea1cbc15040998c12016410c82bd1056207c04ac0db29ad00be02c80bf0212016403b8219005e022415b402f80b200ba03bc0592ce20a7a035c6f901c60484b8c4067812a0082032c2e3163609ba02ec4ed00b9018eb1381dc80bb01dc010405589d20154010403980ba0ed402e83bf007201747db819d00bb01741af957905850186499818110de0b8202ec3b901f500de12a8407055e103c1b083b9062a028cb6096772cd6214c713938c804300dc01082dd1bce008401b82dd0bae16c4010803700ba3624606806300c204b2031c03700423034010803700ba36242b983b51ac1017601b802105ba172401080371bce0b72010c0210fae1574010c06700ba0f0c134802100d620ac031840b00ca0ec40b9812d2bae0c6a031c063077204b2031c05d028e0f0c134802100c6539c40e817d0c321b94410886f013215ec0c840998042018c20083c304d208341dc812d069a04dc12c80d680d70f0c134802100c6207c1df94e7028d019e3ea805d80ba0534033831b077204b41e182690042018c304864e80bb0284010c05d0042025ca02814d00b20afc18d840f2282049c03580bf2c3a01bc22e825b032101ae01085fb264205c48d180c700ba45040939405057e1f543a183b902760644096834d032901762cf8021806e017466182dd00d6155c2fd9449085a36247628171010235843bb8a910042303202ec03700d60b74095805d01e101ae01b82dd0422045401b82dd00d653941318cc3171e00cc60680990e0602dc2e48d88816f06acae440998be2158c30485b10a7a18342fd8211052e148c23b859301ee00d40ba81ab043901ae01b82dd04c6330c29e86851a3e1f4c6c68a1b080e578201bc11901d20404031803700d6041c64c406b806e0314080806301d2026421094d301aa222c4468ccf229645540358035271e4fa40d3812c806f10f401b80c501d2046404c84210236534c445914b01aa333c2a487d3016e00d430287cf29d21c0cace411b806e040403180e9023202646958c990a9210fa083c119006e17e444b8acd0236094cabc8d0e807f00fc445409981320356210803701aa041a04cc421006e040403180e90a7a0262080c42107f61114080888c823300dc2109141020f27ac031410193f600da074ce01006d0266342809881ab098c01b40c581d203540628101006e041c64c800901d627ec44691db02323292083c037097a0352074c3ad0189035606a803700c617e43da926a81ab00dca078062818b00dc06287d30aba00da062c0370a9603144fa8036818b30640628ccf01aa059c67d40d5884200dc30585c907da03a2062c4212af204a40628d9701aa03a65578062818b15942db82e5030900de01b843d029a016408340a180b2028201bc037078200dc062939901d103160a38dc7063500de01b800f006e0ff41928605018a1e240c2cad5025900de134831b006e059c0c840378636182421083fd0886589c4458703229e00dc0ba416d958a43920b3c60907fa19fc786812d064a059c0319707076a35a20b3c18b0bf2086421693c702da0d841788e69133e061412d903d0fa6059c6cb418b89b2)))) (q (q (ReplayFast.packedGroup 6 0xe409a818904860c641dc83530186075c1de826f0352587cae483cf0641030e07e8039026a062412183190862041406181df00120ee41a985a3027d04eea4e8038826b03f401c800920ca0efc0eb810503be03f401c83b906a61f5405f804f0fa20c62016c03d005904161df83b9078609bc07e80390276075c09a8189020a06e209dc04f0d6202fa082c35306320414aeb93d3074504d61dc835301fa00e41218319084a0f0c13781050862075c1a680092bae20b443c839304fa56da07ec3b906a601640eb834d01fa0be4218806f026a0c6409d83c3056a09bc12f8e3e8277077c07e82f900de01640a087d5078604ec137414180b2075c1ff8135063203f417c806f08620ee41a9813f817e1bb40e7892d0a8504ee0ef81d70372023c1854139801e0c8207ec0fd063204d61dc835300b2075c0958129078609ba094d3d502f503f61dc8129017e00341e1818901fa08bc095826f020a3fd4b3f8f96825358740c441278762075cb29826f001e15cc190410586a606a418c4037802a075a011c02304de5bac1514023817e04141a781d7002a536401c881d009e453c00ed5d7061900062cf829307720a44000961f0719000600084330c2a1ac400e91d080030ee42cf8023293a0e34a028037073a07640008151017e1f5481040df85da00e2067c3b9073a1182011c59f00720dfc14980cf0bf6025c1c680df000a1f541dc8291073a00041df842d00720a8c093802306c9049e2b28247022a467206fc59f06fe037c20386ed0f86135c496806f2296536c00083b50245033e2cf8039019e1f5417640cf8b3e09bc01c80cf04ba0014093824723d20d9437282af04560efc06d41278b3e0a4c2ed8115077e066406d8fd0803b04a42cf82930866090c30a836522b603dc00e80df2bfa1c2c4a18861024e0c1200ec3650546007406f4133ad860d92094c3b903b1049e1da828a81bf02fc06f8c13024e38045e4412781be304c05f82630b222ed206fc127087a037a093c55d017d048e12082a306fe0b3cb9341138e364e52085c1ef01a2087a064c0070069024e0c6834480bf5bac1a740218192024c08580210f66143c28894d521e613dc7c5805e8213042408d80c51e69042679b802121dd024e3d9809281930324084810b8f663d02064c7b321e9024e7a0811b21fd017e2a08038806f167c004402584fe019c7834013a01e406c17f8f90801b0cf4006874f007100363a780058786024c2fd93210672024c0648171000a09041bf8097071a083c12d806f055e100c39b83b90521001619c809301920d8419e8031001a02440b8840f06c217ec1168004801b0cf4049809701920d8419984a7002600c419c840f0bf601bc22b844b234a235c159923f006e154407e8ef71bc23e34012830f03ce1bcc0068f9f00be1412002c09706c201bc1dc8037085203f411881a9000a3c2a049c7d50192100c0378339012606e4111820d055e514440e938d02070ee40fb4093812603241b0825b06720dfc39180d881270324201836100de0ce419e80932d6240bc0818f0b2d5a5adc06d8fc6820704cc08581b90206088a085c08f06fe09bc081d66b2b225142049c0c906c20ce419e8551016a0244785937b01b63c0a048c09301220902064c33d01320f0c0378333067a08dc151808f002a03940eb80fd2cca20bc40780c881cb00540af40c9812e04d409c80c70a4e5dac01884a71ec10296054806713a1002605280bf067a07b408182e30012209c08594d903b9002609180810012029405f833d034a24e43e186e50206231c4a381ed05c609342ac81dd02fe032428495b508d2039400780292da60c7a072c2e303ba05fc1839105103a453c13840c9814a02fc19e81ed02060b8c0ee817f0012069449c87c10ede251c09183350ab2032412682af03de031c09f814901ca086c40e8823229e21641658259024e0c1c2288a7f011a044a093c12329422c3c8f896a88207042c0048123014a02fc19e83350ab207b4064841d034a53a422293d90dca22343b7881f024e04a428495b50276590c0818240827702fc20e94e90dca4f643b781b90207002491283350246040c0a1915b047e0594b5441298012031c91881df03720ae412c8128824f002405280bf067a069409183350ab207b4064841d088a223440f888b29d21b940858127027656d40e69225025104ee09d964307c60e3209dc3e3063104a619a81230292040e228808d076a4e149e8805d0f6a1d62064c16b06ca59c40a940a582460d84085800902061bb40fc80c9009e04ac37680a482070324004810b0186013c3e1892d2296040ca0f8254820703242158102824f06e4b0a824082070324085800901861f0c496914b009e040c38594068207507c10f40c98012042c03780c9009e0c1c18c8255231e24dc224964303da0e32070c421060d0326004810b0186048c1b080c9083e52048fe888d03f2207cb2183c106fd032603780090216030c091824d03ba463c49b844907820774b0a82e28187102420381de813f07bc04f8240814b0e2c0818254813f08e4786821e80830eec1e180410072009c02080390782432c091809f016240a204fc3c1014a010401c813b03fa080c061809f069e0b1c76282eb03ad027e10181fd0276010401c80a50782030c10784210246432cb938499017e027c76281de8187) (q (ReplayFast.packedGroup 6 0x1e4204801b0056013c05f854d006a045c30a800f071e56c40574035808e018c9c7800f155e0a4a015c029068a4e3c05c401b808e018c204824300f224fc4a3881f112a535c221817f05c5006600280390012419200ac047000a00e400a8019001e02ea00cc01500520f1200ac0050275003606c837e801702345938520800f5ac48144005800e0f0c0058007001a001402c87d50a7e1abc00c400d8036003400a8059006e018c0058007000a04ac06080cd011e088a00dc0070786001c095802b006a006c024806e8037002c003800500363c3a037c0b5015a01c403985cd2d0900d600580070faa020a015c00b000e001404b80ce801b00341c6802b001a0e34014829102560b8c0ce80f90545006600580050dfa5d74227827901290036003805905460ee41488e3f00b20a8c201800b000a453c26181752cca0ab407b811306c9001e005812b000d002e005806f06c200d405f80190002003c1c6860900fa018c00685fb27d224b48a593e506ca10c4354812280fb00d41c6800b017e04ac10c80df2c3a04cc1bf406f80b201bc14f803507860a8a037c25d087a1f6a01ac00b00fa01640458091006a00dc03180bf29ce540440e914b00de03fc079825480df01640f080151f9600a421987111fb500d60378059011600dc031812b00fa00d405f94e72ca22072048c059011600dc00a8063025601f401a81e1045e06ac048898900dd02467fa80d51f95022e03e81e1012e0034067407d801e01f409580a10fb60efc072972d010b0ee418a407d80fa0ee4005407d801601640f080230256028405f961d00de0784207801b1e1e58bc2238084801b0244006808b0256006c03e4091801a174c36d800c81170034095809c801b4504006401b8b3e04ac00d80c90002023c01a80990ae608da00dc01b0b9a167c00d85d10121006e2cf83c300361d1c048401b8116469406e815d081e235c00d83c30b3e2be4048408b8786103c46b815d0b3e04ac04c819a810704ac29f80a080eb43fc06290f2801b0024037800d1081017e02f80751d9e03c46dd40758236038c6e1405f811636fa02bc6090bdd014e029815a80a31c8c0b18219077e036201fc21f062a54ac1b34033885a0382018c39d033d00ae0078000805300ac01480bf009e1f6c050402baca6003c0148001012e02fc0278127045e026401c96eb01c900a6061812b0772001e0038039013200a401582a3008e00da014d579005600c4003804700c651b401a8029032d00c6abc802b000e0d1409482e2805700ac04c800700620a7c1a7803f078d00ae0158099007200cc0318031053e0adc4128082806300e4019805e80570704003c0990072001c01a802b016e018c02f829f006e0f2421082a3056e1fcc2e882c7206206b41978f08805700ac14f803900660b8c0c080570eee00c41148fd5044e105417480b11f8d00c6015829f0eee100c01c803305c606041838031068a575c1a6970c806300ac03a816b007200ccb85829f0eee0b8c0858031011e3c7c1c28f0b0162105419782b500a24c3a03ac03900560a7c04d8306805700e40198092800f00ac00380750072024eabc830d01a20a8a03ac29f060e0b8c500882b11861a62015c06300560a7c2b281872d72208402b88c5032e1ddc03a857d022a1b9423496b4805700ac031803900be0c341e480bd010701fc163405fadd6018a015c0630afe020c015861b00bd020e04c809281030e74349407b814a07da023c263008e020404c40478106011a02ac2410546096c1bf40219e4a1edc0108f38808f011c29d80472282025c1318039021e02d40488f0f0a7e0d22023c0fd2282098c0878097008e02d401c80910211011e131810f012e0f1421b80470bf6322402a9343045203bc1eb81c905ee078c2f587a502de0ebc03d84c080ab098c0878097078a10dc023803900aa08f47b080ef247d015602a846f05cd0156131810f012e0f1421b8047023e17ec8a082f100ee1ed40508055067e0c446f8812503dd011e1318039008e4d0c082807125710496abc823681fb450413180fc821f025c08780330071047e3d986d10141011e1358047233608f2084d1031e1d04168ad823d0bc6089c2478f6081fb025c01c80330bf60dfc12082f10546096c8819028802b005403140cb89fe1c02044c75b011202fa04ac3d52745022e76580e91da90026004855d0f6a379c004405ba032405407190168077042487890f7024a3ce2008c3fb001247f4b9080bf07d21534106824f0712207c8aa94d724624c243e181710076032c16482c50ede022c814887d023e05843b28351109e22e40088575031e016c87791cf0d1a04341ad407f80fe025456a809881872b5401c40958776025203fc3b500fe00e4013809580c60fecb37809480ff0ed403f842100161bf429f806307f61114445888d103e0a1200ac17d0029018e06181dd07fa018c1a982ab01fa222c007914b271e0c8207ec0fd03be0414013826f00c60c6406181dd00860d4a031c0fd03be041401380c3025e0c6413781dd07fa002430497491e1a018c44583210e06453c8e2854502ea0624046895c825f2b54082c0c3007201640c981d7025e077207ec10503ae03f41da8352820b030cabc81dc81fb03f418c80c303ba0fe4b52826f0782075c0618daf03b903f606181dd07f217cc09c40c381fa) (ReplayFast.packedGroup 5 0x940138029801e0212013c7d5000a00e400480110e8a0f0c00080670026046411a40258faa001401c800900221d141e18001002604642a6875f001e0e241cf81d90f121e8c3db90248027001401c83c3000215343ea80090ebe1d1400b800f047205e41dc839d03b24e141c78025002609fc99580712026404495a9381077e1eb43db80fb12f20a8200ec3292e4e0a82008c70307720efc0028039280a0f0c00482bb0e92004408e82408023018c00b801b0022014412b9679058d004600e82b7069e0b34008401d800a00e40049726802f005c00282d70071006e007821f03ee015c11b4017800a00e400b854d0012068c06b4017800a00e424c83b50776001401c83b90dca005c073806301b6186200bc1a51d0e07bc171824d053e150c3bb80608023003c00e834e801b1c8c2108015000a00e400b806300fe5c1c008800c802f001401c821102d217ec014803c802b006c0078005007200240158017034a00642a684992bea0054031903f01a62c6c22080c7008a222c0ab8087229e03dc0ba803e802b005400c8723000a00e42a68027005a003c002803900120e740ec90150f661ed43d5879f005e016c80e901f0cda1a540969311026d00a632a8028804f001401c8019002a009c016c2330789005e015801700331f6c00c402b802a00ac1204017801e0054b8280050072153424c95f5087600241e2802d018e019401886d10f661edc00b961301520202018d2051c660b62016c3c5000a00e42a684992bea0024719815702b6165c01687b30f561e7c902804b05b60cc43ad88bf03e100b60028039001e0f1400b9613006100ae007821f03ee010c0f740298c2201aa013c00f0061005e004854d01e900560208005002e1f6c05f80150072009c0048029257a15047a090ff21ea57d40158107293e1bb42ec84e70a02444a015c00f04aa095cb0f83288053001400b87db002a00e4013800900520f040a540178082001401c854d002a002424c95f5002e00a44938f250da2008408d87b7217900a6007821f03ee587c11c4017800a00e42a6802700120f040984015802e00a40208005007215342e884db08da1844004803b002a001401c854d0012017c04484fd00d500a600b8005007215342e8823b08da184400480290a36010401d81550562032a014c54d0ba2184400496912e2e0434016803d0e720174053813d01da09dc2d340178ba21f6c00280390012150488490ff002e00a407d90f4802f1d1c08680168053002488490ff01c6549403a401b801e00ca00ac01b264d003e0028039002a5274007401b80120134029401587820052007c005007200a402380630486))) (q (ReplayFast.packedGroup 4 0x14204800f071a001c00a80bf007200643728afd0e061c2c9d883648033001401c80eb002a1034004806d022246c422c8295036d004600280390772001c008401787860052009c3bf0015004600495ce8007000c005400d800a501401c400b800e0062001c0070f66000a003c00b000a00e43a480070019002e003800b001b0ed400a400b800e00541dd8007034a002c007800500720024008800d002640a405180551e1a0072009c005057600e2008c00b000e001401c854d0012093414f9727249e502c86593792f0601da006c007000a002c01c854d00120034b58811c8017001c0f781a500220904006800a8023001c1dd80148017001c007809e800f0efc00280390e92001401c854d0faa0024008875f0d9a09d41e1875d0026006c003874500ce009400b800f0016513401080b3077249d47fa4007800a00e42a680090dfa09ecb098055000d00960098005007215343ea800900221d7c3ae83c3002e06841dc9385004a0a44104816c804b001401c8025077e1d24007830d0036001401c854d0faa0024008875f0d9a09d4b938050804b06a41df8005007200241dc801b0faa00443a2834f004a018c14787352e4e095a012c40300f5006e1df83b9000a00e41e18241003650140314013804a040c012801100260f0c00080290356) (q (ReplayFast.packedGroup 3 0x2600387b50f6e000c84590a1020241fa000c5c90001001e29e8000800b379c00040038ba600060058013000207840038005007250141dc80228003000c00380bf000a00e4004800d00021f6c88a910f0e52150487f40018002003c00286e30071003e3818011001a0b8c1fe800f071a001c05f837f0dda2bf2008c001000a007c01c400d801a00060088019002e000400a4019802a0f0c00a8005001e0e6c031803900120e341488409085a006c1bf840d01d6006400e8afd283a1b9449f82f3055a01a41df82a2803b001c05f87030e1628f41b2401b800a1024007838d000e02fc01c86ed01562bf41e783648033) (ReplayFast.packedGroup 0 0x5000e1ed43db80030002002484590a1024203a4839851d1e45)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40444 : (runProg 6 (evenMask 217) (s40444,get4 s40444 0) p40444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  intro h16 h24 h42 h62 h63 h64 h80 h84 h92 h102 h103 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u127 := (R u63 Z3211 63)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s40444 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,(R (R Z7305 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u92 Z601 92),Z4152,(R u92 Z601 92),(R u92 Z601 92)⟩,⟨(R u29 Z1506 29),Z4987,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6196,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨(R u65 Z129 65),Z3593,(R (R Z7461 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z944,Z4352,Z944,Z944⟩,⟨(R Z1791 u39 39),Z5179,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2552 113),Z6416,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z317,Z3800,(R Z7667 u24 24),Z317⟩,⟨(R Z1169 u24 24),Z4575,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u102 Z1969 102),(R Z5408 u84 84),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2782 u126 126),Z6758,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u42 Z475 42),Z4027,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u92 Z1349 92),Z4833,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2197,Z5668,Z2197,Z2197⟩,⟨(R u63 Z3011 63),Z6949,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3454,(R (R Z7342 u24 24) u64 64),(R u65 Z26 65)⟩,⟨Z714,Z4202,Z714,Z714⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5057 u84 84),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6280,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z172,Z3642,(R (R (R Z7478 u16 16) u64 64) u80 80),Z172⟩,⟨Z993,Z4422,Z993,Z993⟩,⟨Z1825,Z5222,Z1825,Z1825⟩,⟨(R u49 Z2589 49),(R Z6484 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z343,Z3854,(R Z7740 u64 64),Z343⟩,⟨Z1196,Z4738,Z1196,Z1196⟩,⟨(R u103 (R Z2026 u101 101) 103),Z5458,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R Z2835 u127 127),(R (R Z6791 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z512,Z4061,Z512,Z512⟩,⟨(R u92 Z1389 92),Z4894,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2234,Z5946,Z2234,Z2234⟩,⟨(R u124 Z3086 124),(R (R Z7076 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3501,(R (R Z7413 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z773 u80 80),Z4239,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5089,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2492 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3707,(R Z7510 u24 24),(R u65 Z226 65)⟩,⟨Z1095,Z4451,Z1095,Z1095⟩,⟨Z1845,Z5254,Z1845,Z1845⟩,⟨(R Z2649 u60 60),Z6576,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z383,Z3883,Z383,Z383⟩,⟨(R Z1249 u84 84),Z4769,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u103 (R u102 Z2060 102) 103),Z5527,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨Z2875,(R (R Z6828 u24 24) u64 64),Z2875,Z2875⟩⟩,⟨⟨Z544,Z4083,Z544,Z544⟩,⟨(R u124 (R u92 Z1455 92) 124),Z4926,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u42 Z2255 42),Z6004,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z7151 u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3540,(R (R (R Z7431 u16 16) u24 24) u80 80),(R u1 Z91 1)⟩,⟨Z900,(R Z4296 u84 84),Z900,Z900⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5121,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z284,Z3760,(R Z7575 u24 24),Z284⟩,⟨Z1134,Z4516,Z1134,Z1134⟩,⟨Z1863,(R Z5335 u84 84),Z1863,Z1863⟩,⟨(R u113 Z2720 113),(R Z6652 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3983,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1307,Z4799,Z1307,Z1307⟩,⟨Z2076,Z5598,Z2076,Z2076⟩,⟨Z2892,(R (R Z6886 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨Z565,Z4129,Z565,Z565⟩,⟨(R u93 Z1490 93),Z4956,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z6112 u16 16) u80 80),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3319,(R Z7215 u24 24),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3385,Z7313,(R u1 Z10 1)⟩,⟨(R u92 Z611 92),Z4170,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z4997,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6212,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z146,Z3613,(R (R Z7466 u16 16) u80 80),Z146⟩,⟨Z958,Z4370,Z958,Z958⟩,⟨Z1800,(R Z5197 u84 84),Z1800,Z1800⟩,⟨(R u113 Z2556 113),Z6440,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z328,Z3818,(R (R Z7672 u24 24) u64 64),Z328⟩,⟨(R Z1173 u24 24),Z4677,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u102 (R Z1973 u101 101) 102),Z5425,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨Z2794,(R Z6767 u24 24),Z2794,Z2794⟩⟩,⟨⟨Z486,Z4032,Z486,Z486⟩,⟨Z1360,Z4843,Z1360,Z1360⟩,⟨Z2209,Z5711,Z2209,Z2209⟩,⟨(R u63 Z3018 63),(R Z6958 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3460,(R (R (R Z7399 u16 16) u24 24) u80 80),(R u65 Z30 65)⟩,⟨(R Z720 u80 80),Z4211,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1567 29),Z5062,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2469,(R (R Z6294 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z182,Z3649,(R (R (R Z7485 u16 16) u64 64) u80 80),Z182⟩,⟨(R (R Z1014 u24 24) u28 28),Z4427,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1829,Z5230,Z1829,Z1829⟩,⟨(R u113 Z2604 113),Z6536,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z347,Z3866,Z7748,Z347⟩,⟨Z1200,Z4745,Z1200,Z1200⟩,⟨Z2047,Z5468,Z2047,Z2047⟩,⟨Z2846,(R Z6805 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z518,Z4067,Z518,Z518⟩,⟨(R u92 Z1395 92),Z4907,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2238,Z5968,Z2238,Z2238⟩,⟨(R u124 Z3090 124),Z7082,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3508,(R (R Z7417 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4262 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5097,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z6321 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z249,Z3716,Z7526,Z249⟩,⟨Z1114,Z4470,Z1114,Z1114⟩,⟨Z1849,Z5264,Z1849,Z1849⟩,⟨(R u124 Z2659 124),(R Z6600 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z391,(R Z3911 u84 84),Z391,Z391⟩,⟨(R Z1253 u84 84),Z4773,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u103 Z2064 103),Z5537,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2879,Z6842,Z2879,Z2879⟩⟩,⟨⟨Z550,Z4099,Z550,Z550⟩,⟨(R u29 Z1470 29),Z4933,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 Z2274 124),Z6016,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7189 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3561,(R (R Z7445 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z907,Z4316,Z907,Z907⟩,⟨Z1712,Z5128,Z1712,Z1712⟩,⟨Z2522,Z6352,Z2522,Z2522⟩⟩,⟨⟨(R u102 Z288 102),Z3764,(R Z7611 u64 64),(R u102 Z288 102)⟩,⟨Z1138,Z4532,Z1138,Z1138⟩,⟨Z1867,(R Z5353 u84 84),Z1867,Z1867⟩,⟨(R u62 Z2743 62),Z6680,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u65 Z441 65),Z3990,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1327,Z4808,Z1327,Z1327⟩,⟨(R u109 Z2122 109),Z5611,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),Z6918,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z580,Z4135,Z580,Z580⟩,⟨(R u93 Z1494 93),Z4966,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),Z6144,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3325,Z7249,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3399,Z7323,(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4175,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),Z5007,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6232 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z159,Z3617,(R (R Z7470 u16 16) u80 80),Z159⟩,⟨Z979,Z4384,Z979,Z979⟩,⟨Z1815,(R Z5204 u84 84),Z1815,Z1815⟩,⟨Z2575,(R Z6460 u24 24),Z2575,Z2575⟩⟩,⟨⟨Z332,Z3823,(R Z7678 u24 24),Z332⟩,⟨Z1180,Z4694,Z1180,Z1180⟩,⟨(R u103 Z2010 103),Z5437,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2810 u39 39),(R (R Z6783 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z497,Z4050,Z497,Z497⟩,⟨Z1380,Z4853,Z1380,Z1380⟩,⟨Z2215,Z5739,Z2215,Z2215⟩,⟨(R u124 Z3035 124),(R Z7056 u24 24),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨Z35,Z3465,(R (R Z7404 u16 16) u80 80),Z35⟩,⟨(R Z745 u16 16),Z4216,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1581 93),Z5069,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2478,(R (R (R Z6301 u16 16) u24 24) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R Z190 u84 84),Z3656,(R Z7489 u24 24),(R Z190 u84 84)⟩,⟨(R u29 Z1057 29),Z4431,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1833,Z5237,Z1833,Z1833⟩,⟨(R u113 Z2614 113),Z6548,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z360,Z3875,(R Z7775 u64 64),Z360⟩,⟨Z1235,Z4754,Z1235,Z1235⟩,⟨(R (R Z2051 u38 38) u39 39),Z5499,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6815,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z525,Z4071,Z525,Z525⟩,⟨(R u92 Z1440 92),Z4915,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2242,Z5980,Z2242,Z2242⟩,⟨(R u124 Z3095 124),Z7088,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3524,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4270 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u92 Z1643 92),Z5104,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u113 Z2510 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z264,Z3733,Z7546,Z264⟩,⟨(R Z1119 u24 24),Z4476,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1854,Z5298,Z1854,Z1854⟩,⟨(R u124 Z2671 124),Z6608,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z400 u80 80),Z3974,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1278,Z4780,Z1278,Z1278⟩,⟨(R u102 Z2068 102),Z5547,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2883,Z6850,Z2883,Z2883⟩⟩,⟨⟨Z556,Z4104,Z556,Z556⟩,⟨(R u29 Z1477 29),(R Z4942 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2278 124),(R (R Z6042 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7195 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3569,(R (R Z7451 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z928,Z4326,Z928,Z928⟩,⟨Z1754,Z5138,Z1754,Z1754⟩,⟨(R u49 Z2526 49),Z6388,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3771,(R Z7645 u24 24),(R u102 Z292 102)⟩,⟨Z1144,Z4536,Z1144,Z1144⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z5363 u84 84),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R Z2757 u38 38),(R Z6708 u64 64),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z459,Z4002,Z459,Z459⟩,⟨(R Z1333 u28 28),Z4815,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u42 Z2151 42),Z5639,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u62 (R u42 Z2952 42) 62),(R (R Z6936 u16 16) u80 80),(R u62 (R u42 Z2952 42) 62),(R u62 (R u42 Z2952 42) 62)⟩⟩,⟨⟨(R Z589 u28 28),Z4142,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u93 Z1498 93),Z4973,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2323 109),Z6172,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3335,(R Z7291 u64 64),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,(R Z7337 u24 24),(R u65 Z22 65)⟩,⟨Z671,Z4194,Z671,Z671⟩,⟨Z1553,Z5017,Z1553,Z1553⟩,⟨Z2440,Z6256,Z2440,Z2440⟩⟩,⟨⟨Z164,Z3632,(R (R Z7474 u16 16) u80 80),Z164⟩,⟨(R Z985 u84 84),Z4400,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1821,Z5212,Z1821,Z1821⟩,⟨(R u49 Z2579 49),(R Z6468 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3830,(R (R Z7687 u24 24) u64 64),(R u103 Z336 103)⟩,⟨Z1184,Z4734,Z1184,Z1184⟩,⟨(R u103 Z2021 103),Z5448,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2820,(R (R Z6787 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨(R Z508 u106 106),Z4055,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R Z1384 u28 28),Z4863,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2222,Z5779,Z2222,Z2222⟩,⟨(R u124 (R u92 Z3082 92) 124),(R (R Z7072 u16 16) u80 80),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,(R (R Z7408 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z750,Z4234,Z750,Z750⟩,⟨(R u93 Z1593 93),(R Z5082 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2485 u80 80),(R (R Z6310 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u1 Z195 1),Z3689,(R Z7500 u64 64),(R u1 Z195 1)⟩,⟨(R u93 Z1077 93),Z4447,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,Z5247,Z1837,Z1837⟩,⟨Z2626,Z6564,Z2626,Z2626⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3879,(R Z7802 u64 64),(R (R Z378 u16 16) u24 24)⟩,⟨Z1242,Z4758,Z1242,Z1242⟩,⟨(R Z2056 u38 38),Z5516,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2871,(R Z6822 u24 24),Z2871,Z2871⟩⟩,⟨⟨Z538,Z4079,Z538,Z538⟩,⟨(R u124 (R u92 Z1446 92) 124),Z4922,(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨Z2247,Z5996,Z2247,Z2247⟩,⟨(R u124 Z3099 124),(R Z7094 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3531,(R (R (R Z7427 u16 16) u24 24) u80 80),(R u65 Z71 65)⟩,⟨Z883,(R Z4276 u84 84),Z883,Z883⟩,⟨(R Z1656 u80 80),Z5111,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2514 113),(R (R Z6337 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3741,(R Z7563 u64 64),(R u102 Z277 102)⟩,⟨Z1127,Z4495,Z1127,Z1127⟩,⟨Z1858,(R Z5322 u84 84),Z1858,Z1858⟩,⟨(R u49 Z2688 49),Z6636,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3978,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1292 93),(R Z4789 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u102 Z2072 102),Z5587,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2887,(R Z6862 u64 64),Z2887,Z2887⟩⟩,⟨⟨Z561,Z4122,Z561,Z561⟩,⟨(R u93 Z1486 93),Z4952,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2288 124),(R Z6100 u64 64),(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3310,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,(R (R Z7455 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R Z933 u84 84),Z4347,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1786 u39 39),Z5151,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2531 49),(R Z6401 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z302,Z3794,(R Z7661 u24 24),Z302⟩,⟨Z1148,Z4568,Z1148,Z1148⟩,⟨(R u102 Z1965 102),(R Z5377 u84 84),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u102 Z2772 102),(R (R Z6749 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u42 Z466 42),Z4010,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u92 Z1345 92),Z4826,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R (R u42 Z2158 42) u46 46),Z5658,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R u124 Z2976 124),(R (R Z6940 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u92 Z594 92),Z4147,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u29 Z1502 29),Z4980,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),Z6182,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3352,(R (R Z7299 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z4 1)⟩,⟨(R u92 Z605 92),Z4165,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z4991,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2386 45),Z6200,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3594,(R (R Z7462 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z953,Z4353,Z953,Z953⟩,⟨(R u103 Z1796 103),Z5183,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2553 113),Z6422,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3810,(R Z7668 u24 24),(R Z322 u39 39)⟩,⟨(R Z1170 u24 24),Z4576,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u102 Z1970 102),Z5418,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2787,(R Z6763 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z476,Z4028,Z476,Z476⟩,⟨Z1351,Z4834,Z1351,Z1351⟩,⟨Z2198,Z5693,Z2198,Z2198⟩,⟨(R u63 Z3012 63),Z6952,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3455,Z7380,(R u65 Z27 65)⟩,⟨Z715,Z4203,Z715,Z715⟩,⟨(R u29 Z1564 29),Z5058,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6284,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z174,Z3644,(R (R Z7481 u16 16) u80 80),Z174⟩,⟨Z999,Z4424,Z999,Z999⟩,⟨Z1826,Z5224,Z1826,Z1826⟩,⟨(R u49 Z2590 49),(R Z6488 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3855,Z7741,(R u103 Z344 103)⟩,⟨Z1197,Z4739,Z1197,Z1197⟩,⟨(R u103 (R Z2027 u101 101) 103),Z5459,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨Z2840,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z513,Z4062,Z513,Z513⟩,⟨(R u92 Z1391 92),Z4904,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2235,Z5956,Z2235,Z2235⟩,⟨(R u124 (R u92 Z3087 92) 124),(R (R Z7078 u16 16) u80 80),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3503,(R (R Z7414 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z774 u80 80),Z4240,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5090,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2493 49),(R (R Z6317 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3708,(R (R Z7511 u24 24) u64 64),(R u65 Z232 65)⟩,⟨Z1102,Z4452,Z1102,Z1102⟩,⟨Z1846,Z5258,Z1846,Z1846⟩,⟨(R Z2650 u60 60),Z6580,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z385,Z3884,Z385,Z385⟩,⟨(R Z1250 u84 84),Z4770,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u103 Z2061 103),Z5528,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2876,Z6839,Z2876,Z2876⟩⟩,⟨⟨Z545,Z4084,Z545,Z545⟩,⟨(R u124 (R u92 Z1458 92) 124),Z4927,(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u42 Z2257 42),Z6006,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7173 u16 16) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3542,(R (R (R Z7432 u16 16) u24 24) u80 80),(R u1 Z92 1)⟩,⟨Z901,(R Z4298 u84 84),Z901,Z901⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5122,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z285,Z3761,(R Z7576 u24 24),Z285⟩,⟨Z1135,Z4529,Z1135,Z1135⟩,⟨Z1864,(R Z5342 u84 84),Z1864,Z1864⟩,⟨(R Z2731 u101 101),Z6656,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R u1 Z420 1),Z3984,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1315,Z4800,Z1315,Z1315⟩,⟨Z2083,Z5602,Z2083,Z2083⟩,⟨(R u49 Z2895 49),Z6887,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z567,Z4130,Z567,Z567⟩,⟨(R u93 Z1491 93),Z4960,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2313 109),Z6120,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3320,Z7224,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3393,Z7314,(R u1 Z11 1)⟩,⟨(R Z613 u80 80),Z4171,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1527 93),Z4998,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),Z6216,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z147,Z3614,(R (R (R Z7467 u16 16) u64 64) u80 80),Z147⟩,⟨Z959,Z4374,Z959,Z959⟩,⟨(R u103 Z1808 103),(R Z5198 u84 84),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2557 113),(R Z6448 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z329,Z3820,(R Z7673 u24 24),Z329⟩,⟨Z1175,Z4678,Z1175,Z1175⟩,⟨(R u102 (R Z1974 u101 101) 102),Z5426,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u63 Z2796 63),(R (R Z6779 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z488,Z4033,Z488,Z488⟩,⟨Z1374,Z4844,Z1374,Z1374⟩,⟨Z2210,Z5712,Z2210,Z2210⟩,⟨(R Z3023 u60 60),(R (R Z6981 u24 24) u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3462,(R (R Z7401 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z721 u80 80),Z4212,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5063,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2472,(R (R Z6296 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z185,Z3651,(R (R Z7486 u16 16) u80 80),Z185⟩,⟨(R (R Z1015 u24 24) u28 28),Z4428,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1830,Z5231,Z1830,Z1830⟩,⟨(R u113 Z2605 113),Z6540,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z353,Z3868,(R Z7753 u64 64),Z353⟩,⟨Z1229,Z4746,Z1229,Z1229⟩,⟨Z2048,Z5469,Z2048,Z2048⟩,⟨Z2852,(R Z6806 u24 24),Z2852,Z2852⟩⟩,⟨⟨Z519,Z4068,Z519,Z519⟩,⟨(R u92 Z1396 92),Z4908,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨Z2239,(R (R Z5969 u16 16) u80 80),Z2239,Z2239⟩,⟨(R u124 (R u92 Z3091 92) 124),(R Z7083 u24 24),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3512,(R (R Z7418 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4264 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u92 Z1637 92),Z5098,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u113 Z2507 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z255,Z3718,Z7527,Z255⟩,⟨(R Z1116 u24 24),Z4471,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1850,Z5271,Z1850,Z1850⟩,⟨(R u124 Z2662 124),Z6602,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z392,Z3927,Z392,Z392⟩,⟨Z1254,Z4774,Z1254,Z1254⟩,⟨(R u103 Z2065 103),Z5538,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2880,(R Z6847 u64 64),Z2880,Z2880⟩⟩,⟨⟨Z551,Z4100,Z551,Z551⟩,⟨(R u29 Z1473 29),(R Z4938 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2275,Z6020,Z2275,Z2275⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z7190 u16 16) u24 24) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3563,(R (R Z7446 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z908,Z4318,Z908,Z908⟩,⟨(R Z1735 u38 38),Z5132,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2523 49),(R Z6356 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3765,Z7612,(R u102 Z289 102)⟩,⟨Z1140,Z4533,Z1140,Z1140⟩,⟨Z1868,(R Z5357 u84 84),Z1868,Z1868⟩,⟨(R u62 Z2745 62),(R Z6688 u64 64),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u65 Z446 65),Z3992,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1328 u28 28),Z4809,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2128 109),Z5612,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2939 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4136,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u93 Z1495 93),Z4967,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),Z6152,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3327,Z7257,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3422,Z7324,(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4176,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),Z5008,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z160,Z3618,(R (R Z7471 u16 16) u80 80),Z160⟩,⟨Z980,Z4397,Z980,Z980⟩,⟨Z1818,Z5209,Z1818,Z1818⟩,⟨(R u49 Z2576 49),(R Z6464 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3826,(R (R Z7681 u24 24) u64 64),(R u103 Z333 103)⟩,⟨Z1181,Z4695,Z1181,Z1181⟩,⟨(R u103 Z2011 103),Z5438,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u103 Z2816 103),(R (R Z6784 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z502,Z4051,Z502,Z502⟩,⟨(R Z1381 u28 28),Z4854,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2217,Z5743,Z2217,Z2217⟩,⟨Z3041,(R (R Z7068 u16 16) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3467,(R (R Z7405 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z746 u16 16),Z4229,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1582 93),(R Z5074 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2482,(R (R (R Z6302 u16 16) u24 24) u80 80),Z2482,Z2482⟩⟩,⟨⟨(R Z191 u84 84),Z3660,Z7491,(R Z191 u84 84)⟩,⟨Z1065,Z4432,Z1065,Z1065⟩,⟨Z1834,Z5241,Z1834,Z1834⟩,⟨(R u113 Z2615 113),Z6552,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z366,Z3876,Z7776,Z366⟩,⟨Z1236,Z4755,Z1236,Z1236⟩,⟨(R (R Z2053 u38 38) u39 39),Z5510,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2867,(R Z6817 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z529,Z4074,Z529,Z529⟩,⟨(R u92 Z1442 92),Z4916,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u42 Z2243 42),(R Z5981 u24 24),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7089,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3527,(R (R (R Z7424 u16 16) u24 24) u80 80),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4272 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u92 Z1645 92),Z5105,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2511 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3735,Z7553,(R Z270 u38 38)⟩,⟨(R Z1121 u24 24),Z4490,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1855,Z5299,Z1855,Z1855⟩,⟨(R Z2677 u84 84),Z6616,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z401 u80 80),Z3975,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1281 93),(R Z4785 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u102 Z2069 102),Z5572,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z2884,(R Z6855 u64 64),Z2884,Z2884⟩⟩,⟨⟨Z557,Z4106,Z557,Z557⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z4946 u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u124 Z2285 124),(R (R Z6044 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3307 124),(R (R Z7196 u16 16) u80 80),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3570,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z116 65)⟩,⟨(R Z930 u84 84),Z4328,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u102 Z1757 102),Z5142,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2527 49),Z6392,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3773,(R (R Z7651 u24 24) u64 64),(R u102 Z293 102)⟩,⟨Z1145,Z4538,Z1145,Z1145⟩,⟨(R u102 Z1961 102),(R Z5367 u84 84),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u102 Z2763 102),(R (R Z6716 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z460,Z4006,Z460,Z460⟩,⟨(R u92 Z1335 92),Z4820,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u42 Z2152 42),Z5643,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u62 Z2953 62),(R (R Z6937 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4143,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u93 Z1499 93),Z4974,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3337,(R (R Z7293 u16 16) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,(R Z7339 u24 24),(R u65 Z23 65)⟩,⟨(R Z692 u16 16),Z4196,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1554 29),Z5042,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6260,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨Z165,Z3633,(R (R Z7475 u16 16) u80 80),Z165⟩,⟨(R Z986 u84 84),Z4402,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1822,Z5216,Z1822,Z1822⟩,⟨(R u49 Z2586 49),(R Z6472 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z340,Z3832,Z7733,Z340⟩,⟨Z1193,(R Z4735 u84 84),Z1193,Z1193⟩,⟨(R u103 Z2022 103),Z5449,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2823 103),(R (R Z6788 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4058 u84 84),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R Z1385 u28 28),Z4864,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2223,Z5853,Z2223,Z2223⟩,⟨(R u124 Z3083 124),(R (R Z7073 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,(R (R Z7409 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z767,Z4235,Z767,Z767⟩,⟨(R Z1604 u127 127),(R Z5083 u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2486 u80 80),(R (R Z6312 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u1 Z200 1),Z3690,(R Z7503 u24 24),(R u1 Z200 1)⟩,⟨(R u93 Z1082 93),Z4448,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,Z5248,Z1838,Z1838⟩,⟨Z2628,(R Z6568 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3880,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1243,Z4762,Z1243,Z1243⟩,⟨(R u103 (R u102 Z2057 102) 103),Z5517,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨Z2872,(R Z6823 u24 24),Z2872,Z2872⟩⟩,⟨⟨Z539,Z4080,Z539,Z539⟩,⟨(R u124 (R u92 Z1449 92) 124),Z4923,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨Z2249,Z5998,Z2249,Z2249⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7106 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3533,(R (R (R Z7428 u16 16) u24 24) u80 80),Z88⟩,⟨Z894,(R Z4290 u84 84),Z894,Z894⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5115,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z281,Z3756,(R Z7570 u24 24),Z281⟩,⟨Z1128,Z4498,Z1128,Z1128⟩,⟨Z1859,(R Z5327 u84 84),Z1859,Z1859⟩,⟨(R u49 Z2693 49),Z6640,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3979,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1293 93),(R Z4793 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2073,Z5592,Z2073,Z2073⟩,⟨Z2889,Z6863,Z2889,Z2889⟩⟩,⟨⟨Z562,Z4123,Z562,Z562⟩,⟨(R u93 Z1487 93),Z4953,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2290 u106 106),Z6108,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3314 u126 126) u127 127),Z7205,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3577,(R (R Z7458 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z934,Z4349,Z934,Z934⟩,⟨(R Z1787 u39 39),Z5152,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2532 49),(R Z6404 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z305,Z3795,(R Z7662 u24 24),Z305⟩,⟨Z1161,Z4571,Z1161,Z1161⟩,⟨(R u102 Z1966 102),(R Z5378 u84 84),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2773,Z6754,Z2773,Z2773⟩⟩,⟨⟨Z470,Z4012,Z470,Z470⟩,⟨(R u92 Z1346 92),Z4827,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R (R u42 Z2159 42) u46 46),Z5659,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u124 Z2987 124),(R (R Z6941 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z595,Z4148,Z595,Z595⟩,⟨(R u29 Z1503 29),Z4981,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6184,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3357,(R (R Z7300 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,(R Z7308 u24 24),(R u1 Z5 1)⟩,⟨Z606,Z4167,Z606,Z606⟩,⟨(R u29 Z1508 29),Z4992,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6208,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z139,Z3595,(R (R Z7463 u16 16) u80 80),Z139⟩,⟨Z954,Z4354,Z954,Z954⟩,⟨(R u103 Z1797 103),(R Z5194 u84 84),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2554 113),Z6424,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3811,(R Z7670 u24 24),(R Z323 u39 39)⟩,⟨(R Z1171 u24 24),Z4675,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u102 (R Z1971 u101 101) 102),Z5419,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R u63 Z2789 63),(R (R Z6764 u16 16) u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u42 Z477 42),Z4029,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨Z1353,Z4838,Z1353,Z1353⟩,⟨Z2199,Z5694,Z2199,Z2199⟩,⟨(R u63 Z3016 63),Z6953,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3456,Z7381,(R u65 Z28 65)⟩,⟨(R Z718 u80 80),Z4206,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1565 29),Z5060,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2466,(R Z6292 u64 64),Z2466,Z2466⟩⟩,⟨⟨Z176,Z3645,(R (R (R Z7482 u16 16) u64 64) u80 80),Z176⟩,⟨Z1005,Z4425,Z1005,Z1005⟩,⟨Z1827,Z5225,Z1827,Z1827⟩,⟨(R u49 Z2591 49),(R (R Z6492 u24 24) u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3857,Z7742,(R u103 Z345 103)⟩,⟨Z1198,Z4740,Z1198,Z1198⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5460,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z2841,(R Z6794 u24 24),Z2841,Z2841⟩⟩,⟨⟨Z515,Z4063,Z515,Z515⟩,⟨(R u92 Z1392 92),(R Z4905 u84 84),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2236,Z5960,Z2236,Z2236⟩,⟨(R u124 (R u92 Z3088 92) 124),(R (R Z7080 u16 16) u80 80),(R u124 (R u92 Z3088 92) 124),(R u124 (R u92 Z3088 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,(R (R Z7415 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z776,(R Z4254 u84 84),Z776,Z776⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5091,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2497 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z244 u101 101),Z3710,Z7522,(R Z244 u101 101)⟩,⟨Z1105,Z4454,Z1105,Z1105⟩,⟨Z1847,Z5262,Z1847,Z1847⟩,⟨Z2651,Z6592,Z2651,Z2651⟩⟩,⟨⟨Z386,Z3885,Z386,Z386⟩,⟨Z1251,Z4771,Z1251,Z1251⟩,⟨(R u103 Z2062 103),Z5532,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2877,Z6840,Z2877,Z2877⟩⟩,⟨⟨Z547,Z4097,Z547,Z547⟩,⟨(R u92 (R Z1460 u84 84) 92),Z4931,(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨Z2260,Z6008,Z2260,Z2260⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z7181,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3553,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u1 Z99 1)⟩,⟨Z905,(R Z4299 u84 84),Z905,Z905⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5123,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2520 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3762,(R (R Z7577 u24 24) u64 64),(R u102 Z286 102)⟩,⟨Z1136,Z4530,Z1136,Z1136⟩,⟨Z1865,(R Z5347 u84 84),Z1865,Z1865⟩,⟨Z2734,Z6664,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),(R Z3986 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1316,Z4802,Z1316,Z1316⟩,⟨(R u45 (R u42 Z2084 42) 45),Z5603,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u49 Z2902 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z569,Z4132,Z569,Z569⟩,⟨(R u93 Z1492 93),Z4961,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),(R Z6122 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3321,(R Z7232 u24 24),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3394,Z7316,(R u1 Z12 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4172,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),Z5002,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6224,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z148,Z3615,(R (R Z7468 u16 16) u80 80),Z148⟩,⟨Z960,Z4378,Z960,Z960⟩,⟨(R u103 Z1809 103),(R Z5202 u84 84),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2558 113),(R Z6456 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3821,(R Z7674 u24 24),(R u103 Z330 103)⟩,⟨Z1177,Z4679,Z1177,Z1177⟩,⟨(R u102 (R Z1975 u101 101) 102),Z5432,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u63 Z2802 63),(R (R Z6780 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z491,Z4034,Z491,Z491⟩,⟨Z1375,Z4845,Z1375,Z1375⟩,⟨Z2211,Z5713,Z2211,Z2211⟩,⟨(R u124 Z3028 124),(R (R Z7053 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3463,(R (R Z7402 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z722,Z4213,Z722,Z722⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5067,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2473,(R (R Z6298 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R Z188 u84 84),Z3652,(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z188 u84 84)⟩,⟨Z1042,Z4429,Z1042,Z1042⟩,⟨Z1831,Z5235,Z1831,Z1831⟩,⟨(R u113 Z2612 113),Z6544,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z354,Z3873,Z7769,Z354⟩,⟨Z1230,Z4747,Z1230,Z1230⟩,⟨Z2049,Z5494,Z2049,Z2049⟩,⟨(R (R Z2862 u24 24) u64 64),Z6810,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z522,Z4069,Z522,Z522⟩,⟨Z1406,Z4910,Z1406,Z1406⟩,⟨Z2240,(R (R Z5970 u16 16) u80 80),Z2240,Z2240⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7085,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3517,(R (R Z7419 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4266 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u92 Z1639 92),Z5102,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u113 Z2508 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z258,Z3719,Z7529,Z258⟩,⟨(R Z1117 u24 24),Z4472,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1851,Z5272,Z1851,Z1851⟩,⟨(R u124 Z2665 124),Z6604,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z395,Z3958,Z395,Z395⟩,⟨(R u29 Z1255 29),Z4778,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2066 103),Z5545,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2881,Z6848,Z2881,Z2881⟩⟩,⟨⟨Z554,Z4101,Z554,Z554⟩,⟨(R u29 Z1474 29),(R Z4939 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 Z2276 124),Z6024,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7192 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,(R (R Z7447 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z926,Z4319,Z926,Z926⟩,⟨(R u102 Z1750 102),Z5133,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2524 49),Z6362,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z290,Z3767,(R Z7622 u64 64),Z290⟩,⟨Z1142,Z4534,Z1142,Z1142⟩,⟨Z1869,(R Z5358 u84 84),Z1869,Z1869⟩,⟨(R u62 Z2749 62),Z6692,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u65 Z447 65),Z3994,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1329 u28 28),Z4813,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R Z2133 u106 106),Z5613,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2942,(R (R Z6933 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z587 u16 16),Z4137,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1496 93),Z4968,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2320 109),Z6160,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3331,Z7265,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3427,(R Z7335 u24 24),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4190 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),Z5015,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6236 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z161,Z3619,(R (R Z7472 u16 16) u80 80),Z161⟩,⟨(R Z983 u84 84),Z4398,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1819,Z5210,Z1819,Z1819⟩,⟨(R u49 Z2577 49),(R Z6465 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z334,Z3827,(R (R Z7684 u24 24) u64 64),Z334⟩,⟨Z1182,Z4696,Z1182,Z1182⟩,⟨(R u103 Z2012 103),Z5439,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2817,(R (R Z6785 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z506,Z4052,Z506,Z506⟩,⟨(R Z1382 u28 28),Z4855,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2219,Z5774,Z2219,Z2219⟩,⟨(R Z3051 u127 127),(R (R Z7069 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,(R (R Z7406 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z747 u16 16),Z4230,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),(R Z5075 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2483 u80 80),(R (R (R Z6304 u16 16) u24 24) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z192 u84 84),Z3663,Z7494,(R Z192 u84 84)⟩,⟨(R u93 Z1070 93),Z4445,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1835,Z5242,Z1835,Z1835⟩,⟨(R u113 Z2616 113),Z6556,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3877,(R Z7781 u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨Z1237,Z4756,Z1237,Z1237⟩,⟨(R (R Z2054 u38 38) u39 39),Z5511,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨Z2868,(R Z6819 u24 24),Z2868,Z2868⟩⟩,⟨⟨Z531,Z4075,Z531,Z531⟩,⟨(R u124 (R u92 Z1443 92) 124),Z4917,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u42 Z2244 42),(R Z5984 u24 24),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u124 (R u92 Z3097 92) 124),Z7090,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3528,(R (R (R Z7425 u16 16) u24 24) u80 80),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4274 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1647,Z5109,Z1647,Z1647⟩,⟨(R u113 Z2512 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z275,Z3737,Z7555,Z275⟩,⟨Z1122,Z4493,Z1122,Z1122⟩,⟨Z1856,Z5303,Z1856,Z1856⟩,⟨Z2681,Z6630,Z2681,Z2681⟩⟩,⟨⟨Z402,Z3976,Z402,Z402⟩,⟨(R u93 Z1286 93),(R Z4787 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u102 Z2070 102),Z5573,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2885,Z6856,Z2885,Z2885⟩⟩,⟨⟨Z559,Z4107,Z559,Z559⟩,⟨(R u93 Z1484 93),(R Z4947 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2286,Z6052,Z2286,Z2286⟩,⟨(R u124 Z3308 124),(R (R Z7199 u16 16) u80 80),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,(R (R Z7453 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R Z931 u84 84),Z4332,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1762 u106 106),Z5143,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2528 49),Z6396,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z294,Z3774,(R (R Z7659 u24 24) u64 64),Z294⟩,⟨Z1146,Z4540,Z1146,Z1146⟩,⟨(R u102 Z1962 102),(R Z5368 u84 84),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2764,Z6732,Z2764,Z2764⟩⟩,⟨⟨(R u42 Z463 42),Z4007,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R u92 Z1336 92),Z4821,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u42 Z2156 42),Z5653,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u62 Z2964 62),(R (R Z6938 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4144,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1500,Z4975,Z1500,Z1500⟩,⟨(R u109 (R Z2328 u101 101) 109),(R (R Z6176 u16 16) u80 80),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3339,(R (R (R Z7295 u16 16) u24 24) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,(R Z7340 u24 24),(R u65 Z24 65)⟩,⟨(R (R Z694 u16 16) u46 46),Z4198,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1555 29),Z5043,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6268,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨Z166,Z3635,(R (R Z7476 u16 16) u80 80),Z166⟩,⟨Z988,Z4406,Z988,Z988⟩,⟨Z1823,Z5217,Z1823,Z1823⟩,⟨(R u49 Z2587 49),(R Z6476 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3852,Z7734,(R u103 Z341 103)⟩,⟨Z1194,Z4736,Z1194,Z1194⟩,⟨(R u103 (R Z2024 u101 101) 103),Z5450,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R u103 Z2829 103),(R (R Z6789 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4059 u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1386,Z4889,Z1386,Z1386⟩,⟨Z2224,(R Z5906 u24 24),Z2224,Z2224⟩,⟨(R u124 Z3084 124),(R (R Z7074 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z41 1)⟩,⟨(R Z771 u80 80),Z4236,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1606,(R Z5084 u84 84),Z1606,Z1606⟩,⟨(R Z2487 u80 80),(R (R Z6313 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u1 Z207 1),Z3691,(R Z7505 u24 24),(R u1 Z207 1)⟩,⟨(R u93 Z1083 93),Z4449,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1840,Z5252,Z1840,Z1840⟩,⟨Z2638,Z6572,Z2638,Z2638⟩⟩,⟨⟨Z380,Z3881,Z380,Z380⟩,⟨Z1247,Z4763,Z1247,Z1247⟩,⟨(R u103 (R u102 Z2058 102) 103),Z5521,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨Z2873,(R Z6826 u24 24),Z2873,Z2873⟩⟩,⟨⟨Z542,Z4081,Z542,Z542⟩,⟨(R u92 Z1451 92),Z4924,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨Z2251,Z6000,Z2251,Z2251⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7111 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3536,(R (R (R Z7429 u16 16) u24 24) u80 80),(R u1 Z89 1)⟩,⟨Z895,(R Z4292 u84 84),Z895,Z895⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5116,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3758,(R Z7571 u24 24),(R u102 Z282 102)⟩,⟨Z1132,Z4514,Z1132,Z1132⟩,⟨Z1860,(R Z5329 u84 84),Z1860,Z1860⟩,⟨(R u49 Z2694 49),Z6644,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z406,Z3980,Z406,Z406⟩,⟨(R u93 Z1299 93),(R Z4794 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2074,Z5593,Z2074,Z2074⟩,⟨Z2890,(R Z6868 u64 64),Z2890,Z2890⟩⟩,⟨⟨Z563,Z4124,Z563,Z563⟩,⟨(R u93 Z1488 93),Z4954,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2302 45),(R (R Z6109 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3317,Z7209,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,(R (R Z7459 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z936,Z4350,Z936,Z936⟩,⟨(R Z1788 u39 39),Z5153,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2549 113),Z6410,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z308,Z3797,(R Z7663 u24 24),Z308⟩,⟨Z1164,Z4572,Z1164,Z1164⟩,⟨(R u102 Z1967 102),(R Z5403 u84 84),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2776 102),Z6755,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z471,Z4025,Z471,Z471⟩,⟨(R u92 Z1347 92),Z4828,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R (R u42 Z2161 42) u46 46),Z5666,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z6944 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R u92 Z599 92),Z4150,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z4985,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2382,(R Z6186 u24 24),Z2382,Z2382⟩,⟨Z3359,(R (R Z7303 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3384,Z7310,(R u1 Z7 1)⟩,⟨(R u92 Z607 92),Z4168,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z4996,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2395 45),Z6210,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z141,Z3596,(R (R Z7464 u16 16) u80 80),Z141⟩,⟨Z955,Z4369,Z955,Z955⟩,⟨(R u103 Z1798 103),(R Z5195 u84 84),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2555 113),Z6436,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3813,(R Z7671 u24 24),(R Z325 u39 39)⟩,⟨(R Z1172 u24 24),Z4676,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u102 (R Z1972 u101 101) 102),Z5420,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u63 Z2792 63),Z6766,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u42 Z478 42),Z4031,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1358,Z4839,Z1358,Z1358⟩,⟨Z2205,Z5698,Z2205,Z2205⟩,⟨(R u63 Z3017 63),Z6957,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3458,(R (R Z7398 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z719 u80 80),Z4210,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5061,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2467,(R (R Z6293 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z178,Z3647,(R (R Z7484 u16 16) u80 80),Z178⟩,⟨(R (R Z1010 u24 24) u28 28),Z4426,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1828,Z5229,Z1828,Z1828⟩,⟨(R u113 Z2602 113),Z6533,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3861,(R Z7747 u64 64),(R u103 Z346 103)⟩,⟨Z1199,Z4741,Z1199,Z1199⟩,⟨Z2030,Z5467,Z2030,Z2030⟩,⟨Z2843,Z6799,Z2843,Z2843⟩⟩,⟨⟨Z516,Z4066,Z516,Z516⟩,⟨(R u92 Z1394 92),Z4906,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2237,Z5964,Z2237,Z2237⟩,⟨(R u124 Z3089 124),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,(R (R Z7416 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z830,(R Z4258 u84 84),Z830,Z830⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5096,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z6320 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z247,Z3715,Z7525,Z247⟩,⟨Z1113,Z4469,Z1113,Z1113⟩,⟨Z1848,Z5263,Z1848,Z1848⟩,⟨(R Z2652 u60 60),(R Z6597 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z389,Z3886,Z389,Z389⟩,⟨(R Z1252 u84 84),Z4772,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u103 Z2063 103),Z5536,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2878,Z6841,Z2878,Z2878⟩⟩,⟨⟨Z548,Z4098,Z548,Z548⟩,⟨(R u29 Z1468 29),Z4932,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2273,Z6012,Z2273,Z2273⟩,⟨(R u63 Z3228 63),(R (R Z7188 u16 16) u80 80),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3559,(R (R Z7444 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z906,Z4314,Z906,Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5127,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z287,Z3763,(R Z7604 u64 64),Z287⟩,⟨Z1137,Z4531,Z1137,Z1137⟩,⟨Z1866,(R Z5352 u84 84),Z1866,Z1866⟩,⟨(R u62 Z2736 62),(R Z6672 u64 64),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3988 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1317,Z4807,Z1317,Z1317⟩,⟨(R u109 Z2121 109),Z5604,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2908 49),Z6903,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z574,Z4134,Z574,Z574⟩,⟨(R u93 Z1493 93),Z4962,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),Z6132,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3323,Z7248,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3395,(R Z7320 u24 24),(R u1 Z15 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4174,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1529 93),Z5006,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2412 109),Z6228,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z158,Z3616,(R (R Z7469 u16 16) u80 80),Z158⟩,⟨Z962,Z4380,Z962,Z962⟩,⟨(R u103 Z1810 103),(R Z5203 u84 84),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2574,(R Z6458 u24 24),Z2574,Z2574⟩⟩,⟨⟨Z331,Z3822,(R (R Z7677 u24 24) u64 64),Z331⟩,⟨Z1179,Z4680,Z1179,Z1179⟩,⟨(R u103 Z2009 103),Z5433,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u63 Z2805 63),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z496,Z4036,Z496,Z496⟩,⟨Z1376,Z4849,Z1376,Z1376⟩,⟨Z2212,Z5738,Z2212,Z2212⟩,⟨(R u124 Z3033 124),Z7054,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3464,(R (R Z7403 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z724,Z4215,Z724,Z724⟩,⟨(R u93 Z1580 93),Z5068,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2475,(R (R Z6300 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z189,Z3654,(R (R (R Z7488 u16 16) u64 64) u80 80),Z189⟩,⟨(R u29 Z1044 29),Z4430,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,Z5236,Z1832,Z1832⟩,⟨(R u113 Z2613 113),Z6546,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z357,Z3874,Z7770,Z357⟩,⟨Z1231,Z4751,Z1231,Z1231⟩,⟨Z2050,Z5495,Z2050,Z2050⟩,⟨(R (R Z2864 u24 24) u64 64),Z6811,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z524,Z4070,Z524,Z524⟩,⟨Z1412,Z4911,Z1412,Z1412⟩,⟨Z2241,(R (R Z5972 u16 16) u80 80),Z2241,Z2241⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7086,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3521,(R (R Z7421 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4268 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1641,Z5103,Z1641,Z1641⟩,⟨(R u113 Z2509 113),(R (R Z6325 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z261,Z3722,Z7533,Z261⟩,⟨(R Z1118 u24 24),Z4475,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1853,Z5273,Z1853,Z1853⟩,⟨(R u124 Z2668 124),Z6606,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z398,Z3959,Z398,Z398⟩,⟨(R u29 Z1267 29),Z4779,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u102 Z2067 102),Z5546,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2882,Z6849,Z2882,Z2882⟩⟩,⟨⟨Z555,Z4103,Z555,Z555⟩,⟨(R u29 Z1475 29),(R Z4941 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2277,(R Z6028 u64 64),Z2277,Z2277⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7194 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,(R (R Z7450 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z927,Z4322,Z927,Z927⟩,⟨(R u102 Z1751 102),Z5134,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2525 49),Z6374,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3769,(R Z7644 u24 24),(R u102 Z291 102)⟩,⟨Z1143,Z4535,Z1143,Z1143⟩,⟨Z1870,(R Z5359 u84 84),Z1870,Z1870⟩,⟨(R u62 Z2752 62),(R Z6700 u64 64),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z455,Z3998,Z455,Z455⟩,⟨(R Z1330 u28 28),Z4814,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u42 Z2150 42),Z5638,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z2946,(R (R (R Z6934 u16 16) u24 24) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4138,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u93 Z1497 93),Z4969,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),Z6164,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3333,Z7280,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3430,(R Z7336 u24 24),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4192 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1552 u126 126),Z5016,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2435,(R Z6248 u24 24),Z2435,Z2435⟩⟩,⟨⟨Z163,Z3620,(R (R (R Z7473 u16 16) u64 64) u80 80),Z163⟩,⟨(R Z984 u84 84),Z4399,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1820,Z5211,Z1820,Z1820⟩,⟨(R u49 Z2578 49),(R Z6466 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3829,(R (R Z7686 u24 24) u64 64),(R u103 Z335 103)⟩,⟨Z1183,Z4733,Z1183,Z1183⟩,⟨(R u103 Z2013 103),Z5443,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2819 103),(R (R Z6786 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z507 u106 106),Z4054,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1383 u28 28),Z4862,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2220,Z5775,Z2220,Z2220⟩,⟨(R u124 Z3079 124),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R (R Z7407 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z748 u16 16),Z4231,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),(R Z5077 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2484 u80 80),(R (R Z6309 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z193 u84 84),Z3665,Z7495,(R Z193 u84 84)⟩,⟨(R u93 Z1076 93),Z4446,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1836,Z5243,Z1836,Z1836⟩,⟨(R u113 Z2617 113),Z6560,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3878,Z7797,(R (R Z377 u16 16) u24 24)⟩,⟨Z1241,Z4757,Z1241,Z1241⟩,⟨(R Z2055 u39 39),Z5515,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2870,(R Z6821 u24 24),Z2870,Z2870⟩⟩,⟨⟨Z536,Z4078,Z536,Z536⟩,⟨(R u92 Z1445 92),(R Z4921 u84 84),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u42 Z2246 42),Z5992,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u124 (R u92 Z3098 92) 124),Z7093,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3530,(R (R (R Z7426 u16 16) u24 24) u80 80),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4275 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u92 Z1650 92),Z5110,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u113 Z2513 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z276,Z3739,(R Z7556 u64 64),Z276⟩,⟨Z1124,Z4494,Z1124,Z1124⟩,⟨Z1857,(R Z5321 u84 84),Z1857,Z1857⟩,⟨(R u49 Z2682 49),Z6632,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3977,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1287 93),(R Z4788 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u102 Z2071 102),Z5577,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2886,Z6857,Z2886,Z2886⟩⟩,⟨⟨Z560,Z4108,Z560,Z560⟩,⟨(R u93 Z1485 93),(R Z4948 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2287 124),(R Z6054 u24 24),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3309 124),(R (R Z7200 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3574,(R (R Z7454 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R Z932 u84 84),Z4346,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1765,Z5144,Z1765,Z1765⟩,⟨(R u49 Z2529 49),(R Z6400 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,Z3793,(R Z7660 u24 24),Z300⟩,⟨Z1147,Z4567,Z1147,Z1147⟩,⟨(R u102 Z1963 102),(R Z5376 u84 84),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u102 Z2770 102),(R (R Z6733 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z465,Z4008,Z465,Z465⟩,⟨(R u92 Z1344 92),Z4822,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R (R u42 Z2157 42) u46 46),Z5657,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u62 (R u42 Z2965 42) 62),(R (R Z6939 u16 16) u80 80),(R u62 (R u42 Z2965 42) 62),(R u62 (R u42 Z2965 42) 62)⟩⟩,⟨⟨Z593,Z4146,Z593,Z593⟩,⟨(R u29 Z1501 29),Z4979,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6178,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3351,(R (R Z7298 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,(R Z7341 u24 24),(R u65 Z25 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z4200,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1556 29),Z5047,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6276,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z167,Z3639,(R (R Z7477 u16 16) u80 80),Z167⟩,⟨Z992,Z4408,Z992,Z992⟩,⟨Z1824,Z5218,Z1824,Z1824⟩,⟨(R u49 Z2588 49),(R Z6480 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3853,Z7735,(R u103 Z342 103)⟩,⟨Z1195,Z4737,Z1195,Z1195⟩,⟨(R u103 (R Z2025 u101 101) 103),Z5454,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R u103 Z2832 103),(R (R Z6790 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4060 u84 84),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u92 Z1388 92),Z4890,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2230,Z5938,Z2230,Z2230⟩,⟨(R u124 (R u92 Z3085 92) 124),(R (R Z7075 u16 16) u80 80),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,(R (R (R Z7411 u16 16) u24 24) u80 80),(R u1 Z42 1)⟩,⟨(R Z772 u80 80),Z4238,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5088,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u49 Z2490 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3694,(R Z7506 u24 24),(R u65 Z221 65)⟩,⟨Z1091,Z4450,Z1091,Z1091⟩,⟨Z1844,Z5253,Z1844,Z1844⟩,⟨Z2647,Z6573,Z2647,Z2647⟩⟩,⟨⟨Z382,Z3882,Z382,Z382⟩,⟨(R Z1248 u84 84),Z4764,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u103 (R u102 Z2059 102) 103),Z5526,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2874,(R Z6827 u24 24),Z2874,Z2874⟩⟩,⟨⟨Z543,Z4082,Z543,Z543⟩,⟨(R u124 (R u92 Z1452 92) 124),Z4925,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u42 Z2253 42),Z6002,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7117 u24 24) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3538,(R (R (R Z7430 u16 16) u24 24) u80 80),(R u1 Z90 1)⟩,⟨Z896,(R Z4294 u84 84),Z896,Z896⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5117,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3759,(R Z7572 u24 24),(R u102 Z283 102)⟩,⟨Z1133,Z4515,Z1133,Z1133⟩,⟨Z1862,(R Z5330 u84 84),Z1862,Z1862⟩,⟨(R u113 Z2708 113),Z6648,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3982,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1304,(R Z4795 u84 84),Z1304,Z1304⟩,⟨Z2075,Z5594,Z2075,Z2075⟩,⟨Z2891,(R Z6873 u64 64),Z2891,Z2891⟩⟩,⟨⟨Z564,(R Z4126 u84 84),Z564,Z564⟩,⟨(R u93 Z1489 93),Z4955,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2305 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3318,Z7212,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3591,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z128 65)⟩,⟨Z941,Z4351,Z941,Z941⟩,⟨Z1789,Z5178,Z1789,Z1789⟩,⟨(R u113 Z2551 113),Z6412,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z314,Z3799,(R (R Z7666 u24 24) u64 64),Z314⟩,⟨Z1167,Z4574,Z1167,Z1167⟩,⟨(R u102 Z1968 102),(R Z5404 u84 84),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 Z2779 102),Z6756,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u42 Z472 42),Z4026,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u92 Z1348 92),Z4832,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2189,Z5667,Z2189,Z2189⟩,⟨Z2999,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z600,Z4151,Z600,Z600⟩,⟨(R u29 Z1505 29),Z4986,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),(R Z6188 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3372,(R (R Z7304 u16 16) u80 80),Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40444 ok40444)
