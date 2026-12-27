import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s40207 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 8707529812508821061644) (lf 57349)) (node (lf 97318121808009) (lf 12886237248) (lf 97318121808009) (lf 97318121808009)) (node (lf 14430052487) (lf 900814494748966956) (lf 14430052487) (lf 14430052487)) (node (lf 16040927463) (lf 139652204838996) (lf 16040927463) (lf 16040927463))) (node (node (lf 11342520453) (lf 3359063) (lf 107761669537848) (lf 11342520453)) (node (lf 131403519221927) (lf 94569274638352) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132620) (lf 98967589650476) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139654017663206) (lf 1098963530625744908) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10182981059645553156114) (lf 5235040272) (lf 792716001547780118) (lf 10182981059645553156114)) (node (lf 31339772796967) (lf 963862689703706652) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510272597) (lf 8265105211006091182126) (lf 6510272597) (lf 6510272597)) (node (lf 136905775440087) (lf 1130500274499485732) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10551960982613777399830) (lf 139649252352126) (lf 8560226090190170095654) (lf 10551960982613777399830)) (node (lf 8389107757) (lf 1144006674933071902) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 9371864829330008408128) (lf 8523604055) (lf 8523604055)) (node (lf 1148555360443678910) (lf 1130538759554515012) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1335435) (lf 3408175) (lf 8707655913298387664908) (lf 1335435)) (node (lf 15772000427) (lf 1008918477656555596) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 954863187835650102) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621361843598311496) (lf 1130480481410842632) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 42334217805837) (lf 3309923) (lf 1108015260235645036) (lf 42334217805837)) (node (lf 35737416622125) (lf 1144008871808172048) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412305) (lf 7822338316140471222316) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727329415221) (lf 107762542559300) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1237015) (lf 864780749122306076) (lf 8560226081394077073430) (lf 1237015)) (node (lf 135801968320663) (lf 8264925057125391384604) (lf 135801968320663) (lf 135801968320663)) (node (lf 1007709) (lf 8265006135112823734324) (lf 1007709) (lf 1007709)) (node (lf 2039929) (lf 936839992360697894) (lf 2039929) (lf 2039929))) (node (node (lf 303139) (lf 1135001672419401772) (lf 7674728336952530599984) (lf 303139)) (node (lf 4362592287) (lf 7822203200455068467230) (lf 4362592287) (lf 4362592287)) (node (lf 123709958095056) (lf 9371954901322555981888) (lf 123709958095056) (lf 123709958095056)) (node (lf 14167666970339759095872) (lf 1108015258960576620) (lf 14167666970339759095872) (lf 14167666970339759095872)))) (node (node (node (lf 11074084997) (lf 3211577) (lf 936830095883632660) (lf 11074084997)) (node (lf 90673421184014633310388236) (lf 1008922875703066708) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15772262603) (lf 13423149128) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 936833943771676680) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911371) (lf 3195253) (lf 7674638249566820237332) (lf 96217938911371)) (node (lf 3691421747) (lf 13422362640) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 9372080991117006307372) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028021) (lf 792714906532446228) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12282159239) (lf 783715955963707422) (lf 8781442902787499622436) (lf 12282159239)) (node (lf 499755) (lf 9150449837458353291292) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 139650057355316) (lf 1728667) (lf 1728667)) (node (lf 991289) (lf 1130511270421233712) (lf 991289) (lf 991289))) (node (node (lf 99517145063557) (lf 1144009971319988270) (lf 1071964470836232248) (lf 99517145063557)) (node (lf 17114325167) (lf 7896071241543333707806) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 139651399532616) (lf 1990891) (lf 1990891)) (node (lf 3383707) (lf 6493920521460625080328) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 1044925283033743396) (lf 10134610055)) (node (lf 8707709976289488486564) (lf 16912449603) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082885) (lf 16644374648) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590605) (lf 1130494775330652172) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10035389090457605734408) (lf 3359103) (lf 6493992586751244533782) (lf 10035389090457605734408)) (node (lf 93089501971846011145191444) (lf 6346391615862070296604) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269653364932) (lf 8265006131814288850990) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528440279095) (lf 738675561106538518) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 1269907) (lf 1144003926154002462) (lf 7674638259462424887334) (lf 1269907)) (node (lf 1466539) (lf 117658213859356) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 116560447045686) (lf 15101305037) (lf 15101305037)) (node (lf 8389566573) (lf 127553751547960) (lf 8389566573) (lf 8389566573))) (node (node (lf 10847144912192639614982) (lf 954863182198366262) (lf 9076861048134287851600) (lf 10847144912192639614982)) (node (lf 97926090784102505085681668) (lf 7896161313535881281566) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443580645) (lf 139651667968076) (lf 16443580645) (lf 16443580645)) (node (lf 3277079) (lf 1107960283043135496) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 155655) (lf 3326245) (lf 8707538819708075819020) (lf 155655)) (node (lf 792726454291169416) (lf 1135012667535679552) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15436677254) (lf 1116987276863143980) (lf 15436677254) (lf 15436677254)) (node (lf 16577847527) (lf 136353804124246) (lf 16577847527) (lf 16577847527))) (node (node (lf 900812293645844612) (lf 3211609) (lf 135249460641848) (lf 900812293645844612)) (node (lf 131403384971431) (lf 112161460944912) (lf 131403384971431) (lf 131403384971431)) (node (lf 12322920488879407095882) (lf 100067101294636) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 139654017630382) (lf 85222084427796) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 12147925139) (lf 548880) (lf 8707655918795945803798) (lf 12147925139)) (node (lf 65424767508503) (lf 1144006674798854172) (lf 65424767508503) (lf 65424767508503)) (node (lf 8120967255) (lf 123156980039726) (lf 8120967255) (lf 8120967255)) (node (lf 140204310421687) (lf 1130517866685792292) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14966579343) (lf 819749701120606252) (lf 9076734924254977064998) (lf 14966579343)) (node (lf 12953559197) (lf 7379472335485979164702) (lf 12953559197) (lf 12953559197)) (node (lf 8523603999) (lf 12885540928) (lf 8523603999) (lf 8523603999)) (node (lf 9408965512754617893054) (lf 1071971070926241872) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 872488965) (lf 3178801) (lf 1044912086343680012) (lf 872488965)) (node (lf 1417261) (lf 1135019264605519939) (lf 1417261) (lf 1417261)) (node (lf 13490495625) (lf 1144014372185554998) (lf 13490495625) (lf 13490495625)) (node (lf 136904835899593) (lf 1130484879457419272) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112710479093899) (lf 3228009) (lf 7231799298206673846292) (lf 112710479093899)) (node (lf 1369121227842879504) (lf 95662746484752) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123709085556937) (lf 9298077842039919706156) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329169461) (lf 138004279705704) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10256632915856606773254) (lf 89620667285532) (lf 6494001601647080685604) (lf 10256632915856606773254)) (node (lf 1107986125593821334) (lf 98966515908636) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 104576584825608356753915930) (lf 112162266251316) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 991351) (lf 1130533259983028262) (lf 991351) (lf 991351))) (node (node (lf 1351843) (lf 819750800632234030) (lf 9076680886557006659632) (lf 1351843)) (node (lf 8523341879) (lf 9150368773764572102686) (lf 8523341879) (lf 8523341879)) (node (lf 827427) (lf 9298276011418640646208) (lf 827427) (lf 827427)) (node (lf 3195139) (lf 1130538762775740532) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 792716007319142422) (lf 13221601413)) (node (lf 97318390292621) (lf 1135023662652096579) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 13691584588) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 1130533257969762312) (lf 15772246187) (lf 15772246187))) (node (node (lf 95667109314694) (lf 3228023) (lf 9002803822876323872788) (lf 95667109314694)) (node (lf 12282388627) (lf 638992) (lf 12282388627) (lf 12282388627)) (node (lf 5704933397) (lf 9297969756748374245422) (lf 5704933397) (lf 5704933397)) (node (lf 139104664461525) (lf 882790749048438804) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118209782145171) (lf 900809546275553310) (lf 1062939679261130788) (lf 118209782145171)) (node (lf 1007679) (lf 8265042150715703230492) (lf 1007679) (lf 1007679)) (node (lf 1810525) (lf 8265006136212335362102) (lf 1810525) (lf 1810525)) (node (lf 136905708437736) (lf 1130531061630828592) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 125906229502117) (lf 12080930868) (lf 1062963868517138488) (lf 125906229502117)) (node (lf 4362543153) (lf 9371810767442782191646) (lf 4362543153) (lf 4362543153)) (node (lf 1876069) (lf 1117004865827618892) (lf 1876069) (lf 1876069)) (node (lf 3260681) (lf 6493992579054663139336) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1237127) (lf 3342661) (lf 936839991488282662) (lf 1237127)) (node (lf 8707709976289488437388) (lf 1135043453861691459) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301381) (lf 1144050656069271672) (lf 121510062301381) (lf 121510062301381)) (node (lf 1135037413930598604) (lf 137998104985612) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12013707411) (lf 3211649) (lf 8560027923010472411158) (lf 12013707411)) (node (lf 99517816152213) (lf 7526983236581629083676) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 9371810776238875213870) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975031351) (lf 1130500273559961622) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10478164998020038606868) (lf 98967322124340) (lf 9002803832771928522790) (lf 10478164998020038606868)) (node (lf 2056363) (lf 136349911810076) (lf 2056363) (lf 2056363)) (node (lf 16980353237) (lf 9150593966940080570422) (lf 16980353237) (lf 16980353237)) (node (lf 139104127525053) (lf 138005084799032) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 100616656707719) (lf 12214362166) (lf 9076897092324469669996) (lf 100616656707719)) (node (lf 117111747322053) (lf 117658348077086) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 1008923970718318670) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 8560226073697495678984) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 8707601870102859120652) (lf 1106053)) (node (lf 1044931881915957384) (lf 1008916278633300040) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5436416069) (lf 11678318638) (lf 5436416069) (lf 5436416069)) (node (lf 16577781927) (lf 138553498501216) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 3359067) (lf 1071964472984059972) (lf 11476787339)) (node (lf 131404458745999) (lf 136350717116432) (lf 131404458745999) (lf 131404458745999)) (node (lf 1504262754990161999) (lf 7896071249239915102252) (lf 1504262754990161999) (lf 1504262754990161999)) (node (lf 16577896691) (lf 91269868142630) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312389) (lf 139648916504592) (lf 882787994900561942) (lf 10537312389)) (node (lf 93696104730989123407855638) (lf 774704903049543708) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120868937) (lf 136351119769646) (lf 8120868937) (lf 8120868937)) (node (lf 140204310192311) (lf 1098968479434702884) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15100797085) (lf 94563235029036) (lf 9076897053841562697766) (lf 15100797085)) (node (lf 16980091061) (lf 8264916051025648255006) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 116561118134336) (lf 17114587351) (lf 17114587351)) (node (lf 8523817057) (lf 1130533264412213352) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1409392645) (lf 3375413) (lf 8560172032700990390284) (lf 1409392645)) (node (lf 59926403964941) (lf 116553870327875) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035269) (lf 12886278208) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117020816129425608) (lf 1130494775062216712) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112711552835717) (lf 3195245) (lf 7674584206371291693076) (lf 112711552835717)) (node (lf 106114751783085) (lf 1144009971319816208) (lf 106114751783085) (lf 106114751783085)) (node (lf 15034097864) (lf 116559775957036) (lf 15034097864) (lf 15034097864)) (node (lf 112434676557187076642734132) (lf 138004682358894) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10256777044239291965446) (lf 10940022812) (lf 8560036937906308562980) (lf 10256777044239291965446)) (node (lf 66524279136309) (lf 8264961085922410414108) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056413) (lf 12080234548) (lf 2056413) (lf 2056413)) (node (lf 8121147449) (lf 1130537658029604902) (lf 8121147449) (lf 8121147449))) (node (node (lf 1351717) (lf 954858789453594670) (lf 9002947953457562779696) (lf 1351717)) (node (lf 12953575607) (lf 7896026205547059920926) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 1135017065582280776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 8559919828922833928200) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 1044917586452348950) (lf 7231862348606289805445)) (node (lf 97318390243469) (lf 14362001475) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 136350717116494) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478765) (lf 1130537656016338952) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 26939175837705) (lf 3449251) (lf 1044916484390191124) (lf 26939175837705)) (node (lf 31339638579237) (lf 14362001424) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 8264961095818015064110) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513076) (lf 1044920335634071572) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10134659209) (lf 963859941058854942) (lf 8707800041680603316260) (lf 10134659209)) (node (lf 1548467) (lf 918820091125661724) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 7896107283534492270646) (lf 6510321693) (lf 6510321693)) (node (lf 16712106216) (lf 1098975076504469552) (lf 16712106216) (lf 16712106216))) (node (node (lf 8412526037914533249156) (lf 1135006073083625524) (lf 1108015258624950328) (lf 8412526037914533249156)) (node (lf 106115624304816) (lf 918821190637289502) (lf 106115624304816) (lf 106115624304816)) (node (lf 7047258149) (lf 9298113888429124780108) (lf 7047258149) (lf 7047258149)) (node (lf 3244301) (lf 8707610875103090622472) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1188959098322862084) (lf 3539277) (lf 1107976777328672806) (lf 1188959098322862084)) (node (lf 11142112670088899674150) (lf 1144052852273938499) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 121510062301325) (lf 7379481350381815316524) (lf 121510062301325) (lf 121510062301325)) (node (lf 9298226494919463764140) (lf 936825696562053132) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161436819) (lf 11275624464) (lf 747680005273993238) (lf 14161436819)) (node (lf 134702322458773) (lf 86871887822876) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104422856248672278) (lf 9298059828740921819182) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 113038991888536552793096246) (lf 1130517865746268182) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14832345237) (lf 112161461657676) (lf 1044926379994841126) (lf 14832345237)) (node (lf 4362575925) (lf 9372080982320913285148) (lf 4362575925) (lf 4362575925)) (node (lf 16980353181) (lf 9298276005921082507318) (lf 16980353181) (lf 16980353181)) (node (lf 1139548160517701820) (lf 1044942876092203076) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 8486322021408760414342) (lf 1144014371850010678) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377247941) (lf 9371954882630858309662) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 16643981390) (lf 15369543845) (lf 15369543845)) (node (lf 3522845) (lf 9076861008551869251592) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3440941) (lf 7674593209172499939340) (lf 1138823)) (node (lf 3154468875) (lf 1144024264971190339) (lf 3154468875) (lf 3154468875)) (node (lf 4899512329) (lf 1116991674909655092) (lf 4899512329) (lf 4899512329)) (node (lf 13282196222757368004680) (lf 138555109113976) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 15944059559947) (lf 3318163) (lf 1071971070053826640) (lf 15944059559947)) (node (lf 8781505959783715651726) (lf 918828887084204048) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750412365) (lf 9371810775139363586092) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880243) (lf 138000521609264) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295408773) (lf 774708756574732316) (lf 8560172038198548529174) (lf 14295408773)) (node (lf 135801968418983) (lf 9371720694350722990108) (lf 135801968418983) (lf 135801968418983)) (node (lf 1549304248956272712) (lf 8264961099116549947444) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 9372063017957968232630) (lf 91269867438118) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1581213) (lf 11543273516) (lf 1062946276330897456) (lf 1581213)) (node (lf 9298023808193998979228) (lf 9371720695450234617886) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 794719) (lf 117660629778496) (lf 794719) (lf 794719)) (node (lf 8389599297) (lf 1130534364192292972) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 747678911533727764) (lf 4630683653)) (node (lf 33538124849165) (lf 136347495546947) (lf 33538124849165) (lf 33538124849165)) (node (lf 1044949476249731208) (lf 918844286421270600) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1117020816129196200) (lf 85221278416904) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 918828891447050372) (lf 3162479) (lf 7674593213570546450452) (lf 918828891447050372)) (node (lf 105564995961004) (lf 12214255632) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430150867) (lf 136350985551916) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576213) (lf 738675560972320788) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429642899) (lf 1144003926019784732) (lf 7231916400593078714404) (lf 14429642899)) (node (lf 1405189058732695606) (lf 7822284264148849655836) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 2056415) (lf 123157382692916) (lf 2056415) (lf 2056415)) (node (lf 66528306077753) (lf 96767425577008) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88255274414894044026257412) (lf 1116988376039227438) (lf 9076870037741356564528) (lf 88255274414894044026257412)) (node (lf 12819292335) (lf 7379562407478526738462) (lf 12819292335) (lf 12819292335)) (node (lf 1876131) (lf 123158724870216) (lf 1876131) (lf 1876131)) (node (lf 3449251) (lf 882783601417551880) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617434119) (lf 3473729) (lf 1107967981235650582) (lf 2617434119)) (node (lf 103915460010125) (lf 1144037461594194016) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 14362673238) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429720636300764741676) (lf 666609718919331852) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1225005488064790536) (lf 3391869) (lf 8707908119275567382548) (lf 1225005488064790536)) (node (lf 31339638464533) (lf 16643981328) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 7527136368864564609070) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040562678857908) (lf 1130534358286712852) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 237595) (lf 10603749406) (lf 8707908128071660404772) (lf 237595)) (node (lf 1564851) (lf 1144000075715428380) (lf 1564851) (lf 1564851)) (node (lf 8389369933) (lf 112162400469046) (lf 8389369933) (lf 8389369933)) (node (lf 2089211) (lf 107762541953080) (lf 2089211) (lf 2089211))) (node (node (lf 56628540203047) (lf 918834390481076278) (lf 8707908145663846449220) (lf 56628540203047)) (node (lf 1613893) (lf 10603839518) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 9150593979034708475980) (lf 7852564549) (lf 7852564549)) (node (lf 3522833) (lf 9002803816279254106120) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1188989885118226438) (lf 3457359) (lf 1044931880103510064) (lf 1188989885118226438)) (node (lf 97318524510351) (lf 918821190502694928) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886822541) (lf 95669054717996) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438094895) (lf 1062934733606715404) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 46731190509587) (lf 100066497314832) (lf 8707610882799672016918) (lf 46731190509587)) (node (lf 1098977826827436180) (lf 819747501627588636) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16577716439) (lf 11677581358) (lf 16577716439) (lf 16577716439)) (node (lf 136905775538359) (lf 1130537656955863062) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 8117414155484147122316) (lf 1376291) (lf 8560172046994641551398) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 864783498035593246) (lf 4094074925) (lf 4094074925)) (node (lf 6510338127) (lf 918839882334961728) (lf 6510338127) (lf 6510338127)) (node (lf 115457101795695841518534718) (lf 1130534361507938372) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 128104447402149) (lf 105558351306816) (lf 128104447402149) (lf 128104447402149)) (node (lf 1026932878649892996) (lf 9372062969021915398174) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047274535) (lf 117661971955796) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 6051198665889813790732) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 6493929530858903093260) (lf 155653)) (node (lf 128104984289445) (lf 12885450816) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503908999) (lf 918828893258481708) (lf 15503908999) (lf 15503908999)) (node (lf 16577798375) (lf 9372062998708729348180) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490004101) (lf 3424599) (lf 114358739402808) (lf 13490004101)) (node (lf 105015240155279) (lf 95668786282512) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854107422429315212) (lf 9150395803058917769260) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144045712696983726) (lf 1130537656284774412) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10182981059645083369476) (lf 123156241842192) (lf 7231916392896497319958) (lf 10182981059645083369476)) (node (lf 65425170178103) (lf 1008898685977493532) (lf 65425170178103) (lf 65425170178103)) (node (lf 5839167561) (lf 117659421818926) (lf 5839167561) (lf 5839167561)) (node (lf 136905775440055) (lf 90170355810340) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1288081174635470874) (lf 783720904101576748) (lf 8707800042780114944038) (lf 1288081174635470874)) (node (lf 8389107741) (lf 6420241643651337650206) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 954868679756595264) (lf 6376054815) (lf 6376054815)) (node (lf 1148555360443547838) (lf 1044949473161969744) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1335443) (lf 3457327) (lf 9002803818478277361676) (lf 1335443)) (node (lf 11745452171) (lf 13691543628) (lf 11745452171) (lf 11745452171)) (node (lf 7047028745) (lf 1008906383364194358) (lf 7047028745) (lf 7047028745)) (node (lf 1621361843598295112) (lf 85221681725448) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 81000834017446539126980612) (lf 3342691) (lf 1108016359747272814) (lf 81000834017446539126980612)) (node (lf 26941189365777) (lf 819750793317302288) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535388905489) (lf 8265060173910305767468) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727597867061) (lf 138001863786564) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 30238650327059) (lf 864776894858919964) (lf 8781587010278994346006) (lf 30238650327059)) (node (lf 855784546461073558) (lf 95667980976156) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778323) (lf 105565196386356) (lf 778323) (lf 778323)) (node (lf 66528440393833) (lf 1130517866820010022) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 319523) (lf 1144008874291871788) (lf 8560172052492199690288) (lf 319523)) (node (lf 8523358271) (lf 7895990176750040891422) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 136352327729216) (lf 843877) (lf 843877)) (node (lf 1729451534196670528) (lf 1130538762238869612) (lf 1729451534196670528) (lf 1729451534196670528)))) (node (node (node (lf 13221568645) (lf 3227961) (lf 1044916486940721172) (lf 13221568645)) (node (lf 90673421238059478307651596) (lf 14228414548) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 1117002670025932872) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 1130517864806744072) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938911367) (lf 3277173) (lf 8560081965106489327636) (lf 96217938911367)) (node (lf 12282405043) (lf 1117002666804314128) (lf 12282405043) (lf 12282405043)) (node (lf 1089988771796639890) (lf 7379508373079091216430) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 136905641205973) (lf 1130500273425743892) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429642887) (lf 810737553727979550) (lf 9002803831672416895012) (lf 14429642887)) (node (lf 516147) (lf 9371810766343270563868) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 9298276004821570879540) (lf 2056395) (lf 2056395)) (node (lf 8121032761) (lf 936845489918836784) (lf 8121032761) (lf 8121032761))) (node (node (lf 125906229469349) (lf 819754099167117364) (lf 1098986069003108408) (lf 125906229469349)) (node (lf 17114325151) (lf 8265006123018195828766) (lf 17114325151) (lf 17114325151)) (node (lf 1925283) (lf 9298276015816687157320) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 8707529810309797806088) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 792724803412164646) (lf 11208351879)) (node (lf 8707655931444491223180) (lf 17046986878) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323595) (lf 16912810108) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590573) (lf 792718755963994124) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1204243) (lf 3383707) (lf 738672806019235862) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 6420178592157042720796) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 990909030104334484) (lf 105564793733166) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528440148023) (lf 747682760361295894) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1269899) (lf 1144001175226966046) (lf 8560081975002093977638) (lf 1269899)) (node (lf 1466523) (lf 123155772080156) (lf 1466523) (lf 1466523)) (node (lf 16980386013) (lf 9150539923744552026166) (lf 16980386013) (lf 16980386013)) (node (lf 114852565098911132447113276) (lf 138004279394360) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88859811120685952352403462) (lf 963870381587324982) (lf 9003074085033454960744) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 116558836432926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 9298276018015710412876) (lf 15638241477) (lf 15638241477)) (node (lf 3293463) (lf 7674728314962298044424) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286727) (lf 3162407) (lf 6493992581253686394892) (lf 286727)) (node (lf 1044931881915957412) (lf 1144019869408149568) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 126458200129670) (lf 864786797241565230) (lf 126458200129670) (lf 126458200129670)) (node (lf 1958119) (lf 138552827412566) (lf 1958119) (lf 1958119))) (node (node (lf 9597722763) (lf 3277145) (lf 936856484162699332) (lf 9597722763)) (node (lf 131403384971407) (lf 11274928144) (lf 131403384971407) (lf 131403384971407)) (node (lf 1504253957957607498) (lf 9150404810258172526636) (lf 1504253957957607498) (lf 1504253957957607498)) (node (lf 1144045712696983726) (lf 85222218645526) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14295408787) (lf 136350381572112) (lf 8781442895090918227990) (lf 14295408787)) (node (lf 30239992635415) (lf 6715389547731715719196) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120885321) (lf 9150593962542034059310) (lf 8120885321) (lf 8120885321)) (node (lf 135805995245751) (lf 1044925283906158628) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8191210140077751713934) (lf 864785697394393132) (lf 8707908129171172032550) (lf 8191210140077751713934)) (node (lf 16980123837) (lf 7527046288075924013086) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 1144019866924728384) (lf 15101321431) (lf 15101321431)) (node (lf 8523849849) (lf 1130534362313244752) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1409359877) (lf 3211569) (lf 1062926485121597452) (lf 1409359877)) (node (lf 26941055131685) (lf 1144026466477916236) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638077641) (lf 918839888374759488) (lf 15638077641) (lf 15638077641)) (node (lf 136904835899561) (lf 1130485978969063432) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 112711552835723) (lf 3260777) (lf 8559964871516177481748) (lf 112711552835723)) (node (lf 1369129474381430800) (lf 954858784151683088) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 123159329734856) (lf 9371864818334892130348) (lf 123159329734856) (lf 123159329734856)) (node (lf 112434676557187077582389332) (lf 129752775114860) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10256777031044682629126) (lf 85767142006812) (lf 747687701855387684) (lf 10256777031044682629126)) (node (lf 1107989974220062870) (lf 9150395794262824747036) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827037) (lf 9150503893848021368884) (lf 1827037) (lf 1827037)) (node (lf 8121147449) (lf 1071947981182058534) (lf 8121147449) (lf 8121147449))) (node (node (lf 1368227) (lf 864786796906020910) (lf 8560226095687728234544) (lf 1368227)) (node (lf 4228243487) (lf 9297942726354516951070) (lf 4228243487) (lf 4228243487)) (node (lf 942183) (lf 9372081002112122585152) (lf 942183) (lf 942183)) (node (lf 3219847) (lf 639588122027458568) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 82472902000662) (lf 11074183301)) (node (lf 130304007577771) (lf 1144030864524427348) (lf 130304007577771) (lf 130304007577771)) (node (lf 42336231399437) (lf 1117004869049188428) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 1071941932593037320) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95668115988618) (lf 3252619) (lf 9076590799171296296980) (lf 95668115988618)) (node (lf 16308953267) (lf 139646433083408) (lf 16308953267) (lf 16308953267)) (node (lf 7852433477) (lf 7379517380278345973806) (lf 7852433477) (lf 7852433477)) (node (lf 139104664461493) (lf 1130511268542185492) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782210711) (lf 918823944785068062) (lf 7674728330355460833316) (lf 118209782210711)) (node (lf 417835) (lf 109961632350236) (lf 417835) (lf 417835)) (node (lf 6510321749) (lf 105565330604086) (lf 6510321749) (lf 6510321749)) (node (lf 16712122612) (lf 1062946279485440048) (lf 16712122612) (lf 16712122612))) (node (node (lf 6641602578041397330052) (lf 12080144436) (lf 1098992666072973368) (lf 6641602578041397330052)) (node (lf 11806208975238779568176) (lf 7822320294045380313118) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315726437) (lf 1144026463994495052) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 7674584199774221926408) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1368199) (lf 3375437) (lf 1044926382545371174) (lf 1368199)) (node (lf 1433647) (lf 1144050655733727352) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 1144052855092527228) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930598572) (lf 882790748511567884) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14161191059) (lf 3244417) (lf 8707601875600417259542) (lf 14161191059)) (node (lf 134702322573477) (lf 711654508266242076) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653250196) (lf 7822320302841473335342) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 65427854778423) (lf 137998776074262) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 10478164998020038606860) (lf 100066833752118) (lf 9076590809066900946982) (lf 10478164998020038606860)) (node (lf 2056347) (lf 138548935098396) (lf 2056347) (lf 2056347)) (node (lf 14832803997) (lf 136351656640566) (lf 14832803997) (lf 14832803997)) (node (lf 1139548161054703836) (lf 138005219033144) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 127005875314855) (lf 1116992774085738550) (lf 9076897093423981297774) (lf 127005875314855)) (node (lf 125907840344261) (lf 9150548917749667250206) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 14362001486) (lf 15906676901) (lf 15906676901)) (node (lf 3440925) (lf 8707800026287440527368) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 9002749775282748817420) (lf 1138821)) (node (lf 1044931881915941000) (lf 13422362659) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 57729796874309) (lf 1116988376374771758) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892519) (lf 139653010145376) (lf 1892519) (lf 1892519))) (node (node (lf 13624270987) (lf 3391835) (lf 1107993270003089476) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 139649252048912) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1504262754990153802) (lf 8265006130714777223212) (lf 1504262754990153802) (lf 1504262754990153802)) (node (lf 16443662547) (lf 137999850520614) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147990677) (lf 139646432993296) (lf 936831191234314262) (lf 12147990677)) (node (lf 93696104703966975552176150) (lf 8264916049926136627228) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8120967241) (lf 138550143057966) (lf 8120967241) (lf 8120967241)) (node (lf 135805189939383) (lf 792724804284579878) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1581215) (lf 954857689941966892) (lf 882802288551723056) (lf 1581215)) (node (lf 12684992669) (lf 94568603549726) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 9150539929242110165056) (lf 14967038111) (lf 14967038111)) (node (lf 8523817025) (lf 1130534363923857512) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 2483134469) (lf 3391797) (lf 8560226075896518934540) (lf 2483134469)) (node (lf 26941055082509) (lf 117653516173379) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455598217) (lf 1116998271979421760) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020816129425576) (lf 792718755695558664) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 112711552966797) (lf 3244397) (lf 8560027921910960783380) (lf 112711552966797)) (node (lf 106114751783081) (lf 12080021520) (lf 106114751783081) (lf 106114751783081)) (node (lf 123159329734856) (lf 117659287601196) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104933028083) (lf 138005085012084) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 84023517546408279781031942) (lf 10469531676) (lf 8707610890496253411364) (lf 84023517546408279781031942)) (node (lf 66524816023607) (lf 100066027552796) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810587) (lf 1116991671688085556) (lf 1810587) (lf 1810587)) (node (lf 991349) (lf 1107976778201088038) (lf 991349) (lf 991349))) (node (node (lf 10773132750418740527108) (lf 1008901984982138926) (lf 9076734929752535203888) (lf 10773132750418740527108)) (node (lf 12953575599) (lf 8264961087021922041886) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 1144024264971239496) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 747675612596191240) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3375425) (lf 1062931984961863702) (lf 1105927)) (node (lf 130304007577765) (lf 1117010363385823299) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162573) (lf 14228455508) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 1130538755527983112) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361882121) (lf 3187075) (lf 1062930883168108564) (lf 44531361882121)) (node (lf 31339638579221) (lf 1117010363385823248) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726246480931749908) (lf 100067235512366) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9298276040563618382004) (lf 1130531059751780372) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1237129) (lf 963857187447791646) (lf 8781587017975575740452) (lf 1237129)) (node (lf 1548459) (lf 112160655638556) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 109963377180726) (lf 6241820749) (lf 6241820749)) (node (lf 1024123) (lf 1130537658700693552) (lf 1024123) (lf 1024123))) (node (node (lf 8412526040113556504708) (lf 1144013272338382900) (lf 1108019656671526968) (lf 8412526040113556504708)) (node (lf 565315) (lf 112160789856286) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 9371900864724097204300) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 7231916385199915925512) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9740205138888510980100) (lf 3359055) (lf 96766553161776) (lf 9740205138888510980100)) (node (lf 11142328850567662002218) (lf 10469212176) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 130306155323533) (lf 7527055302971760164908) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413527748780) (lf 1130517865075179532) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 7748434236364146507923) (lf 94568939094032) (lf 7231871356900223533078) (lf 7748434236364146507923)) (node (lf 846776247694688404) (lf 9297870667660967264284) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16577650899) (lf 8265060175009817395246) (lf 16577650899) (lf 16577650899)) (node (lf 113039213253971785714155574) (lf 1130531059885998102) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 12684861581) (lf 11275624526) (lf 1071947978161717286) (lf 12684861581)) (node (lf 4362575917) (lf 774711505488019486) (lf 4362575917) (lf 4362575917)) (node (lf 9298167940976408625308) (lf 9372062982216054931510) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9335178535360133824700) (lf 1130531062973005892) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8486322024707295297670) (lf 918839888039215168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747289221) (lf 136350046027806) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 16912449614) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 792711609138413580) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 8707610877302113878028) (lf 1204359)) (node (lf 7181033515) (lf 112161125417036) (lf 7181033515) (lf 7181033515)) (node (lf 57729259970569) (lf 864791195288076342) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621361843598311524) (lf 139654620758136) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 24740957921293) (lf 3514795) (lf 1098992667818098768) (lf 24740957921293)) (node (lf 8781505959783715618958) (lf 11543085072) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523155985) (lf 7527172396562072010796) (lf 44535523155985) (lf 44535523155985)) (node (lf 16309182643) (lf 10403037240) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295670933) (lf 783715955829489692) (lf 8781532967083465801750) (lf 14295670933)) (node (lf 135801968418967) (lf 7084333436405832597532) (lf 135801968418967) (lf 135801968418967)) (node (lf 1549304248956256328) (lf 100067638165556) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 9150697582724241866934) (lf 137999849816102) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1843357) (lf 1116987276527599660) (lf 1071953475719856176) (lf 1843357)) (node (lf 1564735) (lf 7084333437505344225310) (lf 1564735) (lf 1564735)) (node (lf 794705) (lf 9150548936441364922432) (lf 794705) (lf 794705)) (node (lf 8389402689) (lf 1130537662727225452) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 792714907807514644) (lf 4630814725)) (node (lf 59926403915789) (lf 138546787237955) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 109962437705800) (lf 1663051) (lf 1663051)) (node (lf 1117020815994978472) (lf 137997836550152) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 918828892453707914) (lf 3244399) (lf 8560036929110215540756) (lf 918828892453707914)) (node (lf 105564995961000) (lf 12885426192) (lf 105564995961000) (lf 105564995961000)) (node (lf 16309199059) (lf 138550008840236) (lf 16309199059) (lf 16309199059)) (node (lf 139104664576181) (lf 747682760227078164) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671546503) (lf 1144000075715338268) (lf 7674638258362913259556) (lf 10671546503)) (node (lf 1405189058732695604) (lf 7896071240443822080028) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1826971) (lf 9150593965840568942644) (lf 1826971) (lf 1826971)) (node (lf 8121131065) (lf 96765278093360) (lf 8121131065) (lf 8121131065))) (node (node (lf 99517413531813) (lf 1135002774548742190) (lf 9076897059339120836656) (lf 99517413531813)) (node (lf 12819292319) (lf 7527136360068471586846) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 9150593976835685220424) (lf 1925351) (lf 1925351)) (node (lf 3482023) (lf 936826796946096136) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 792723703900536868) (lf 9597689991)) (node (lf 130304812884133) (lf 16644333688) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827885064449117683724) (lf 15033761888) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127639757) (lf 1130484879725854732) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1225023080250834952) (lf 3416479) (lf 9003056024455457079316) (lf 1225023080250834952)) (node (lf 64325255864357) (lf 16912449552) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 864786791201767470) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 1098963531162615828) (lf 2023543) (lf 2023543))) (node (node (lf 253979) (lf 1116982328389730334) (lf 9076861023945032040484) (lf 253979)) (node (lf 1564843) (lf 8265096193911231774748) (lf 1564843) (lf 1564843)) (node (lf 6241755165) (lf 954863182198456374) (lf 6241755165) (lf 6241755165)) (node (lf 2056435) (lf 138001863180344) (lf 2056435) (lf 2056435))) (node (node (lf 10846928735012479320070) (lf 100066497511478) (lf 9076861041537218084932) (lf 10846928735012479320070)) (node (lf 46734412161093) (lf 1116979577060179998) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 9371954907919625748556) (lf 7852564517) (lf 7852564517)) (node (lf 3195157) (lf 9076590792574226530312) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1188989885118226436) (lf 3539279) (lf 1071953477867782192) (lf 1188989885118226436)) (node (lf 131403519221931) (lf 10603446288) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707854109071898132676) (lf 9297942734051098345516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503584176538450182190) (lf 1130533258238197772) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 29139004465157) (lf 105564055535632) (lf 8781397859094644441110) (lf 29139004465157)) (node (lf 9002857884217955877012) (lf 864783497901375516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967038103) (lf 7896161322331974303790) (lf 14967038103) (lf 14967038103)) (node (lf 140204444672231) (lf 1130538756467507222) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1302559) (lf 1376419) (lf 8707745999584586399782) (lf 1302559)) (node (lf 4094074909) (lf 92369580572702) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 7822338327135587500096) (lf 8523620447) (lf 8523620447)) (node (lf 140204310388959) (lf 1098986071620747332) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 97318121824393) (lf 954868685058244672) (lf 97318121824393) (lf 97318121824393)) (node (lf 1026937276696404100) (lf 783720904437121068) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7986864231) (lf 123159530176596) (lf 7986864231) (lf 7986864231)) (node (lf 3490079) (lf 6493920523659648335884) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 286725) (lf 3260709) (lf 7231799293808627335180) (lf 286725)) (node (lf 128104447385737) (lf 1116998268757762112) (lf 128104447385737) (lf 128104447385737)) (node (lf 15436792008) (lf 954857690277511212) (lf 15436792008) (lf 15436792008)) (node (lf 1908967) (lf 123159664394326) (lf 1908967) (lf 1908967))) (node (node (lf 110512261111941) (lf 3490135) (lf 127552879132728) (lf 110512261111941)) (node (lf 131403519221903) (lf 105564391079952) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898083468) (lf 9371756731943835041836) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407344877742) (lf 1107970729880502284) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10182981059645553156100) (lf 123151745310736) (lf 7674638250666331865110) (lf 10182981059645553156100)) (node (lf 31339772698647) (lf 11275567132) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120885333) (lf 9150548926545760272430) (lf 8120885333) (lf 8120885333)) (node (lf 136905775308983) (lf 882795697320525860) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10671546511) (lf 810742501865848876) (lf 8781587019075087368230) (lf 10671546511)) (node (lf 12953559221) (lf 6641602572536254922782) (lf 12953559221) (lf 12953559221)) (node (lf 8523604047) (lf 963875879145553984) (lf 8523604047) (lf 8523604047)) (node (lf 1148555359906676926) (lf 1130531063778312272) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 729663413244969092) (lf 3506479) (lf 882782497342423052) (lf 729663413244969092)) (node (lf 15772016811) (lf 13690830915) (lf 15772016811) (lf 15772016811)) (node (lf 14027399365) (lf 12215189558) (lf 14027399365) (lf 14027399365)) (node (lf 136904835915977) (lf 137998239858696) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000834017453136196747268) (lf 3178857) (lf 6124994653782087483412) (lf 81000834017453136196747268)) (node (lf 35737416622097) (lf 900815587817930768) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750395921) (lf 112161729380396) (lf 53331750395921) (lf 53331750395921)) (node (lf 66528305913909) (lf 114359612325968) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 30238650327047) (lf 918823944650850332) (lf 8707908120375079010326) (lf 30238650327047)) (node (lf 1107989974220161190) (lf 9297942725255005323292) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778315) (lf 109963242962996) (lf 778315) (lf 778315)) (node (lf 8121147509) (lf 1044926383417786406) (lf 8121147509) (lf 8121147509))) (node (node (lf 352291) (lf 1144008871808360492) (lf 8707746005082144538672) (lf 352291)) (node (lf 4228309039) (lf 8264925058224903012382) (lf 4228309039) (lf 4228309039)) (node (lf 942181) (lf 138551351017536) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 1130537662861443182) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3277113) (lf 738672811790598166) (lf 10000375941)) (node (lf 90673421238059478307602444) (lf 14227767363) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15772246155) (lf 954875282463555660) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 1044920334828765192) (lf 16040943819) (lf 16040943819))) (node (node (lf 783713206178758790) (lf 3309941) (lf 8707655917696434176020) (lf 783713206178758790)) (node (lf 12148170899) (lf 13690830864) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 8264952088618760306734) (lf 1744981) (lf 1744981)) (node (lf 136905641205941) (lf 85222083723284) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14429905047) (lf 819744752982736926) (lf 9076590807967389319204) (lf 14429905047)) (node (lf 516139) (lf 900805692616146972) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 9372062981116543303732) (lf 1663131) (lf 1663131)) (node (lf 136905775554793) (lf 1130517867491098672) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 125905424130181) (lf 918833290969448500) (lf 1107993268392067128) (lf 125905424130181)) (node (lf 9371810785588483047582) (lf 105563719991326) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990819) (lf 9372062992111659581512) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 8707538817509052563464) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1171591) (lf 3260741) (lf 91268995022886) (lf 1171591)) (node (lf 8707709976289488486540) (lf 17046683715) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082829) (lf 17047027838) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307497500845) (lf 792710508485935116) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1543675923) (lf 3506559) (lf 7231862349700968775702) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 7084261378811794538524) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364884) (lf 9150449847353957941294) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826975260727) (lf 1130494776001740822) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1286173) (lf 94569275613228) (lf 8707655927592038826022) (lf 1286173)) (node (lf 2056371) (lf 9150593952646429409308) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 117659958689846) (lf 15101304989) (lf 15101304989)) (node (lf 139104664527069) (lf 138004547862584) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 100617059377319) (lf 1008906383028650038) (lf 9076861061328427384936) (lf 100617059377319)) (node (lf 97926681115941660810297348) (lf 9150539910550412492830) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 9372081008709192351820) (lf 15638241445) (lf 15638241445)) (node (lf 3326231) (lf 8560172030501967134728) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548871) (lf 3211559) (lf 738667308461096972) (lf 548871)) (node (lf 8560081976655523119240) (lf 1144019866924638272) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15436791942) (lf 900815594260594734) (lf 15436791942) (lf 15436791942)) (node (lf 16040911015) (lf 139652339056726) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476770955) (lf 3293529) (lf 1044942875219787844) (lf 11476770955)) (node (lf 105015105872015) (lf 116559507521552) (lf 105015105872015) (lf 105015105872015)) (node (lf 1504262754050629706) (lf 864785691690139692) (lf 1504262754050629706) (lf 1504262754050629706)) (node (lf 1990771) (lf 137998776778774) (lf 1990771) (lf 1990771))) (node (node (lf 99516339626131) (lf 138549404860432) (lf 9002803823975835500566) (lf 99516339626131)) (node (lf 65424633159703) (lf 7379472334386467536924) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510256201) (lf 9298167915131978907694) (lf 6510256201) (lf 6510256201)) (node (lf 140204310323415) (lf 1062939682415673380) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1302685) (lf 918828892922937388) (lf 9076843010646034153510) (lf 1302685)) (node (lf 12685058221) (lf 774706002561171486) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 7896161332227578953792) (lf 17114603743) (lf 17114603743)) (node (lf 8523849825) (lf 1130537660848177232) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 2483101701) (lf 3244337) (lf 1107962482066391052) (lf 2483101701)) (node (lf 26941055131661) (lf 1144026463994478659) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399305) (lf 105564391194688) (lf 14027399305) (lf 14027399305)) (node (lf 128108474212521) (lf 738675560167014408) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95118293049477) (lf 3309929) (lf 6125057704176870785044) (lf 95118293049477)) (node (lf 1369129474381414416) (lf 11677319184) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14027423944) (lf 11543363628) (lf 14027423944) (lf 14027423944)) (node (lf 112434676557187077582258228) (lf 138004548141164) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10256777044239291965458) (lf 954852741669879836) (lf 7231871364596804927524) (lf 10256777044239291965458)) (node (lf 9076653868811560468630) (lf 9371756723147742019612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 9371864822732938641460) (lf 1810643) (lf 1810643)) (node (lf 8121147497) (lf 1130534359494672422) (lf 8121147497) (lf 8121147497))) (node (node (lf 1400995) (lf 864786790463569966) (lf 8707800048277673082928) (lf 1400995)) (node (lf 8523341871) (lf 8264952079822667284510) (lf 8523341871) (lf 8523341871)) (node (lf 843843) (lf 112163608428616) (lf 843843) (lf 843843)) (node (lf 3252619) (lf 6493884492663606050824) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 3473723) (lf 882787999866716182) (lf 13221666949)) (node (lf 95119232770189) (lf 14362001443) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710733) (lf 1144026466813460556) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 1130534357481406472) (lf 1941613) (lf 1941613))) (node (node (lf 95668115988614) (lf 3277175) (lf 882786895388934164) (lf 95668115988614)) (node (lf 8929043885775664726162) (lf 14227767312) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5704818709) (lf 7822239238048180518958) (lf 5704818709) (lf 5704818709)) (node (lf 139104664330421) (lf 936833944576983060) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7896026205551422750854) (lf 954852741804097566) (lf 8781532974780047196196) (lf 7896026205551422750854)) (node (lf 94905178124558540946620442) (lf 9298059818845317169180) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321741) (lf 9150449851752004452406) (lf 6510321741) (lf 6510321741)) (node (lf 136905708437736) (lf 1130533260654116912) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 8412526040113757855906) (lf 1116991674574110772) (lf 1107999865461932088) (lf 8412526040113757855906)) (node (lf 12953575601) (lf 109961766567966) (lf 12953575601) (lf 12953575601)) (node (lf 7852597349) (lf 8265096220299510841420) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 8707601867903835865096) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3391821) (lf 1062940781054885926) (lf 1122313)) (node (lf 26941189349415) (lf 1144050653250650179) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724033677) (lf 6641611587432091074604) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 1130511268005314572) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12013723795) (lf 3277185) (lf 8781388851895389683734) (lf 12013723795)) (node (lf 134702322573461) (lf 7895918118056491204636) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 7896107279136445759534) (lf 1761367) (lf 1761367)) (node (lf 113039213253971786519593046) (lf 882790749182656534) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 85837127663780156267462668) (lf 105564391891008) (lf 882796790993584166) (lf 85837127663780156267462668)) (node (lf 9224227824150015983770) (lf 139648446742556) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353229) (lf 138550679928886) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054703804) (lf 936856485035114564) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 100617059360903) (lf 1116992771199623222) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713432342661) (lf 123155906297886) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 15033172046) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 8707908112678497615880) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 6494001588452941152268) (lf 1204357)) (node (lf 1400875) (lf 13422362691) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 954862088324022324) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 9372063005305799114848) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3473755) (lf 1044949472289554512) (lf 7453250302387237781643)) (node (lf 8781505959783715651750) (lf 810742494416699408) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 105564659515436) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 96767426281520) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295474325) (lf 734173611149213724) (lf 1044917583901818902) (lf 14295474325)) (node (lf 93696104730988573316399126) (lf 94568469331996) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549291054145634376) (lf 139649654702126) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 9372063017957968363734) (lf 792724802137096230) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1843359) (lf 1008900885470511148) (lf 936845484885475376) (lf 1843359)) (node (lf 16980091053) (lf 9150359766565317345310) (lf 16980091053) (lf 16980091053)) (node (lf 17114587295) (lf 9371900858127027437632) (lf 17114587295) (lf 17114587295)) (node (lf 8523620417) (lf 1130537662458789992) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 9002947933666353479692) (lf 4630618117)) (node (lf 59926672416805) (lf 1335374) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595131529) (lf 1135012670488936512) (lf 128106595131529) (lf 128106595131529)) (node (lf 1049465172316979368) (lf 792708309462679560) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 774704907278172292) (lf 3260781) (lf 6494001592850987663380) (lf 774704907278172292)) (node (lf 106114751766697) (lf 1116991671687872528) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728595) (lf 123156845821996) (lf 1728595) (lf 1728595)) (node (lf 136905641320661) (lf 138005219229814) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10671546515) (lf 1116982328255512604) (lf 8781397866791225835556) (lf 10671546515)) (node (lf 66524816023605) (lf 7379562406379015110684) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827027) (lf 116560312827956) (lf 1827027) (lf 1827027)) (node (lf 8121131065) (lf 1130538757541249062) (lf 8121131065) (lf 8121131065))) (node (node (lf 10773348923200854310916) (lf 11678277678) (lf 9076843016143592292400) (lf 10773348923200854310916)) (node (lf 12953575583) (lf 100066161770526) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 116561655005256) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 792711608869978120) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3408193) (lf 1071939184216621078) (lf 1543577607)) (node (lf 103915728511117) (lf 15033720928) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551661581) (lf 1117009267095699540) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788191944845590604) (lf 85221681758220) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 44533509398541) (lf 3219847) (lf 8560172037099036901396) (lf 44533509398541)) (node (lf 29140480991253) (lf 15033171984) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470319301) (lf 9297978763947629002798) (lf 134704470319301) (lf 134704470319301)) (node (lf 9150688575524852891828) (lf 1130533258775068692) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1220745) (lf 1008895937332641822) (lf 9002947946860493013028) (lf 1220745)) (node (lf 1548443) (lf 9150503880653881835548) (lf 1548443) (lf 1548443)) (node (lf 8389369941) (lf 9150485880549023481910) (lf 8389369941) (lf 8389369941)) (node (lf 1040507) (lf 1107982275759226928) (lf 1040507) (lf 1040507))) (node (node (lf 1368103) (lf 864791194952532022) (lf 8560226106682844512324) (lf 1368103)) (node (lf 614467) (lf 9150503881753393463326) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 117661435084876) (lf 7315693637) (lf 7315693637)) (node (lf 3408145) (lf 7674638242969750470664) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9740205138888510980100) (lf 3408207) (lf 882802293517877296) (lf 9740205138888510980100)) (node (lf 11142328850567662002214) (lf 1116978477548142608) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 130306960629957) (lf 7822203208151649861676) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 1044920335097200652) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 95668450738192) (lf 7674593214670058078230) (lf 1220629)) (node (lf 1098981675319574692) (lf 9371657643955939688476) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14430134423) (lf 112161863598126) (lf 14430134423) (lf 14430134423)) (node (lf 140204444672243) (lf 1130533258909286422) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14832345229) (lf 116559508168788) (lf 1107976775717552166) (lf 14832345229)) (node (lf 4362575901) (lf 783718704742776862) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 900825483825446976) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 1130533261996294212) (lf 2089087) (lf 2089087))) (node (node (lf 97318121824421) (lf 918839882200670272) (lf 97318121824421) (lf 97318121824421)) (node (lf 1026937276964864197) (lf 138549069316126) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7449944167) (lf 17046683726) (lf 7449944167) (lf 7449944167)) (node (lf 3408159) (lf 78074721271820) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335431) (lf 3506477) (lf 792710503989641228) (lf 1335431)) (node (lf 11745468587) (lf 112155421147203) (lf 11745468587) (lf 11745468587)) (node (lf 7047094345) (lf 900819992307105846) (lf 7047094345) (lf 7047094345)) (node (lf 1621353597059760200) (lf 139654889193596) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 42333143965709) (lf 3162467) (lf 1107999867072856144) (lf 42333143965709)) (node (lf 8781505959233624260750) (lf 1116987273641295888) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412361) (lf 109962706092076) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224480056519836713138) (lf 9530466360) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136348821) (lf 810737553593761820) (lf 9002893895968383074326) (lf 117110136348821)) (node (lf 105015642742935) (lf 7822203199355556839452) (lf 105015642742935) (lf 105015642742935)) (node (lf 778333) (lf 864790089736650804) (lf 778333) (lf 778333)) (node (lf 9372063017957162926262) (lf 882796796832153638) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1843393) (lf 1116987273641484332) (lf 1098975073886732336) (lf 1843393)) (node (lf 4362592311) (lf 7379481342685233922078) (lf 4362592311) (lf 4362592311)) (node (lf 15101321425) (lf 123158187999296) (lf 15101321425) (lf 15101321425)) (node (lf 8120967233) (lf 1108015258624950299) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 9463472261) (lf 3506487) (lf 81373390372884) (lf 9463472261)) (node (lf 90671650296583557193433100) (lf 139646433083459) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5302231115) (lf 954873083440300104) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 882790748243132424) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046286980775231620) (lf 3285391) (lf 8781397857995132813332) (lf 7527046286980775231620)) (node (lf 105564995944616) (lf 954873077803057168) (lf 105564995944616) (lf 105564995944616)) (node (lf 14295916691) (lf 139649520484396) (lf 14295916691) (lf 14295916691)) (node (lf 139104933028069) (lf 1130494775867523092) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282224791) (lf 92369916772382) (lf 8560081973902582349860) (lf 12282224791)) (node (lf 516157) (lf 8265006121918684200988) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 136351522422836) (lf 1728715) (lf 1728715)) (node (lf 991337) (lf 138000520904752) (lf 991337) (lf 991337))) (node (node (lf 95119098552453) (lf 1135002771931029550) (lf 936856480001851448) (lf 95119098552453)) (node (lf 17114325175) (lf 864777995108745246) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 136352864600136) (lf 1990887) (lf 1990887)) (node (lf 3514795) (lf 1044913188003184648) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 882795696448110628) (lf 11208302727)) (node (lf 130303739076749) (lf 16643981379) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 1117015864165466208) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 738675560435449868) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1225023082331250700) (lf 3506557) (lf 9076861015148939018260) (lf 1225023082331250700)) (node (lf 64325255864341) (lf 17046683664) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206549) (lf 7822284274044454305838) (lf 134705007206549) (lf 134705007206549)) (node (lf 69827109511255) (lf 1107970730417373204) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1286299) (lf 1134996726899245086) (lf 792724797640802342) (lf 1286299)) (node (lf 1564827) (lf 116558702215196) (lf 1564827) (lf 1564827)) (node (lf 8389369885) (lf 1008906378532208694) (lf 8389369885) (lf 8389369885)) (node (lf 2056427) (lf 114359611818040) (lf 2056427) (lf 2056427))) (node (node (lf 10847144912193109418018) (lf 100060793167926) (lf 8707908152260916215888) (lf 10847144912193109418018)) (node (lf 46734412128261) (lf 1134993975838097438) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778560549) (lf 136353133035596) (lf 6778560549) (lf 6778560549)) (node (lf 3277077) (lf 1062924286098341896) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11342520455) (lf 3424597) (lf 1098975075632054320) (lf 11342520455)) (node (lf 105015240155303) (lf 1134993975837704208) (lf 105015240155303) (lf 105015240155303)) (node (lf 8117504253868195217548) (lf 9371729710346070769708) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773485231) (lf 1071941932861472780) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801187861) (lf 105557613084688) (lf 9002758787979561713686) (lf 46732801187861)) (node (lf 1098981675319459988) (lf 92369446354972) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16577650839) (lf 8265096203806836424750) (lf 16577650839) (lf 16577650839)) (node (lf 140204444672215) (lf 747687708499165220) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1288063580369010710) (lf 136350717468792) (lf 8781532975879558823974) (lf 1288063580369010710)) (node (lf 8389107765) (lf 11275583518) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 7896125303430559924288) (lf 6510338079) (lf 6510338079)) (node (lf 140204310388927) (lf 1130537660042870852) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 128104984289447) (lf 954868679756505152) (lf 128104984289447) (lf 128104984289447)) (node (lf 1026937276964839556) (lf 810742502201393196) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7449927719) (lf 136353669906516) (lf 7449927719) (lf 7449927719)) (node (lf 3522847) (lf 7674512144379207122956) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 7674521151578461880332) (lf 90119)) (node (lf 128104984289417) (lf 1135012670153392192) (lf 128104984289417) (lf 128104984289417)) (node (lf 14362935430) (lf 11544100908) (lf 14362935430) (lf 14362935430)) (node (lf 15638257831) (lf 9371954913417183887446) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490266249) (lf 3178841) (lf 134149948997688) (lf 13490266249)) (node (lf 96218744414351) (lf 109962437656592) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806795) (lf 7527091331768779194412) (lf 61028331806795) (lf 61028331806795)) (node (lf 139654017663150) (lf 1130538755796418572) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10537312403) (lf 1335312) (lf 8560081966206000955414) (lf 10537312403)) (node (lf 65424767508519) (lf 1116985077034582044) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510272585) (lf 9298122879135705120814) (lf 6510272585) (lf 6510272585)) (node (lf 140204310421719) (lf 936838892849070116) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12819095695) (lf 810742495423397932) (lf 9002947947960004640806) (lf 12819095695)) (node (lf 12953559213) (lf 7084324430306089467934) (lf 12953559213) (lf 12953559213)) (node (lf 6375989279) (lf 1008911876090347584) (lf 6375989279) (lf 6375989279)) (node (lf 1148553160883421374) (lf 1130533262801600592) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1089541) (lf 3522863) (lf 936825693676175372) (lf 1089541)) (node (lf 8633859947400709554314) (lf 1117004865827602499) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638012101) (lf 1116992774421282870) (lf 15638012101) (lf 15638012101)) (node (lf 136904835915945) (lf 698139315229851656) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 95118293049483) (lf 3211625) (lf 6493929535256949604372) (lf 95118293049483)) (node (lf 35737416605713) (lf 918829986595848208) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750363153) (lf 9150503889449974857772) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727329300533) (lf 127553751859304) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 47832447049751) (lf 918820090991370268) (lf 9076861016248450646038) (lf 47832447049751)) (node (lf 1107989974220161174) (lf 8264952078723155656732) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 680011) (lf 8265060178308352278580) (lf 680011) (lf 680011)) (node (lf 66528440393785) (lf 1130531060959739942) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 417827) (lf 810743601377476654) (lf 8781532981377116962864) (lf 417827)) (node (lf 4228309023) (lf 95668115193886) (lf 4228309023) (lf 4228309023)) (node (lf 827459) (lf 139650862661696) (lf 827459) (lf 827459)) (node (lf 3187075) (lf 1130538762373087342) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3309881) (lf 747680011045355542) (lf 11074117765)) (node (lf 97318390292645) (lf 1117009263874179139) (lf 97318390292645) (lf 97318390292645)) (node (lf 128656552321162) (lf 1008918477992099916) (lf 128656552321162) (lf 128656552321162)) (node (lf 16040943787) (lf 1130531058946473992) (lf 16040943787) (lf 16040943787))) (node (node (lf 86871016292486) (lf 3162487) (lf 8781442893991406600212) (lf 86871016292486)) (node (lf 16308936883) (lf 1117004865827602448) (lf 16308936883) (lf 16308936883)) (node (lf 5704933445) (lf 98967723868206) (lf 5704933445) (lf 5704933445)) (node (lf 136905641074869) (lf 137998641856532) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118208171532435) (lf 864780749256523806) (lf 936838887815708708) (lf 118208171532435)) (node (lf 516123) (lf 7896107269240841109532) (lf 516123) (lf 516123)) (node (lf 9224371956932425629850) (lf 9372080995515052818484) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905708437736) (lf 1044931880975925296) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 99517413499013) (lf 1008905283517022260) (lf 1044949469739221048) (lf 99517413499013)) (node (lf 1581121) (lf 9298023791147809767454) (lf 1581121) (lf 1581121)) (node (lf 1089999768121016482) (lf 13690847308) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3227913) (lf 9002686722688942260232) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 882796795959738406) (lf 11208417415)) (node (lf 8707709974640019669132) (lf 1135043456478969976) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 1135043456814514296) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 85221546852364) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10134659219) (lf 3178881) (lf 7674584207470803320854) (lf 10134659219)) (node (lf 93091568025196665124454420) (lf 7379409283991684235292) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098995421161226388) (lf 9298023799943902789678) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 65428660084791) (lf 792718756635082774) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10478020865789331144716) (lf 95668787241006) (lf 8781442903887011250214) (lf 10478020865789331144716)) (node (lf 1400987) (lf 9371954881531346681884) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 123157516910646) (lf 14832804045) (lf 14832804045)) (node (lf 139104664527037) (lf 138004682096696) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 127005338443943) (lf 12215148598) (lf 9076870070726705397868) (lf 127005338443943)) (node (lf 97926681115943859833552900) (lf 9371900839435329765406) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 14227767374) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 8707745983091911983112) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 7674584201973245181964) (lf 77978150488493595035746308)) (node (lf 1044928033423917192) (lf 918844286085726280) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1646665) (lf 1008901985317683246) (lf 1646665) (lf 1646665)) (node (lf 2023655) (lf 136354475212896) (lf 2023655) (lf 2023655))) (node (node (lf 13624254603) (lf 3342681) (lf 1062957273729302596) (lf 13624254603)) (node (lf 131403384938639) (lf 1376272) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879407095882) (lf 7822284272944942678060) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 7986913395) (lf 90170356514852) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136283283) (lf 138546787147792) (lf 9076590800270807924758) (lf 117110136283283)) (node (lf 93694038668630720082395158) (lf 7527046286976412385308) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120967253) (lf 9371954891426951331886) (lf 8120967253) (lf 8120967253)) (node (lf 140204310323383) (lf 1071946881670430756) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12953313437) (lf 94568939372588) (lf 9076861025044543668262) (lf 12953313437)) (node (lf 12685058205) (lf 7822194193255813709854) (lf 12685058205) (lf 12685058205)) (node (lf 15101321375) (lf 8265096213702441074752) (lf 15101321375) (lf 15101321375)) (node (lf 8523849793) (lf 1130538760359821392) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 4630585349) (lf 3309873) (lf 7674728317161321299980) (lf 4630585349)) (node (lf 24741897609229) (lf 116559171977294) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012041) (lf 954868685393788992) (lf 15638012041) (lf 15638012041)) (node (lf 136904835670185) (lf 747682759421771784) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 112710479093893) (lf 3342697) (lf 6493992585651732906004) (lf 112710479093893)) (node (lf 97318524526761) (lf 1135002771930857488) (lf 97318524526761) (lf 97318524526761)) (node (lf 15034097868) (lf 8265096202707324796972) (lf 15034097868) (lf 15034097868)) (node (lf 112434528969722038816768052) (lf 130852286742638) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10256777044238822162438) (lf 1008895937198424092) (lf 7674593222366639472676) (lf 10256777044238822162438)) (node (lf 35737953558581) (lf 7527091322972686172188) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 1008905279020580916) (lf 1810635) (lf 1810635)) (node (lf 66528440295481) (lf 1098969578946330662) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1466531) (lf 918829992434565166) (lf 8781587024572645507120) (lf 1466531)) (node (lf 8523341855) (lf 98966650126366) (lf 8523341855) (lf 8523341855)) (node (lf 942147) (lf 13422411848) (lf 942147) (lf 942147)) (node (lf 3285391) (lf 7674476113383164837896) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 936831195395260438) (lf 13221798021)) (node (lf 103915728511141) (lf 14362632278) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928820162629) (lf 1376334) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478797) (lf 1098963530357309448) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 783713206178758790) (lf 3342711) (lf 936830091722686484) (lf 783713206178758790)) (node (lf 1482805) (lf 1117009263874179088) (lf 1482805) (lf 1482805)) (node (lf 7852433429) (lf 7896026214343152943150) (lf 7852433429) (lf 7852433429)) (node (lf 9298276040563618513108) (lf 1130517865612050452) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1237141) (lf 954849988058832926) (lf 8560226089090658467876) (lf 1237141)) (node (lf 1564861) (lf 9371846795140289593372) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 9371810780636921724982) (lf 8389402717) (lf 8389402717)) (node (lf 16712122600) (lf 1071953478740197424) (lf 16712122600) (lf 16712122600))) (node (node (lf 8412490009117514285188) (lf 1116991671687995444) (lf 1108013059601662008) (lf 8412490009117514285188)) (node (lf 12953559217) (lf 9371846796239801221150) (lf 12953559217) (lf 12953559217)) (node (lf 7047258181) (lf 116561923440716) (lf 7047258181) (lf 7047258181)) (node (lf 3195149) (lf 6494001586253917896712) (lf 3195149) (lf 3195149)))) (node (node (node (lf 40133315338247) (lf 3457357) (lf 1071947980309643302) (lf 40133315338247)) (node (lf 61026184060967) (lf 1144052854756982908) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960662733) (lf 7084333445201925619756) (lf 130306960662733) (lf 130306960662733)) (node (lf 1135037413930401964) (lf 936833944040112140) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14161207443) (lf 89620801110032) (lf 6494001593950499291158) (lf 14161207443)) (node (lf 134702859460757) (lf 8264852999531353325596) (lf 134702859460757) (lf 134702859460757)) (node (lf 7986667543) (lf 109962840309806) (lf 7986667543) (lf 7986667543)) (node (lf 113039213253971786519461942) (lf 1130511268676403222) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 10537312397) (lf 109962438402120) (lf 936839987327336486) (lf 10537312397)) (node (lf 1548349) (lf 9372062967922403770396) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 139650191573046) (lf 14832738461) (lf 14832738461)) (node (lf 1139548161054572732) (lf 1130517868833275972) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8486285992611741450374) (lf 1135007172595253302) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117111478853765) (lf 9298167906335885885470) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 1117015860944044110) (lf 16443547813) (lf 16443547813)) (node (lf 3490077) (lf 9003074032256896827400) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 7231871351402665394188) (lf 1335429)) (node (lf 3154485291) (lf 1135017065582231619) (lf 3154485291) (lf 3154485291)) (node (lf 7047028805) (lf 12080971828) (lf 7047028805) (lf 7047028805)) (node (lf 66527500738633) (lf 9372081019704308629600) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155085) (lf 3539291) (lf 1062963870799069264) (lf 1155085)) (node (lf 8781442908838841073806) (lf 900814488306286608) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523156041) (lf 9150449846254446313516) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880275) (lf 96766553710640) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147925125) (lf 92369916755996) (lf 7674728322658879438870) (lf 12147925125)) (node (lf 100617327796375) (lf 9150359765465805717532) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549304248285167688) (lf 9372080992216517935150) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 9372063017957968363702) (lf 1130500274633703462) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 15101075615) (lf 11544059948) (lf 1044931877552980016) (lf 15101075615)) (node (lf 16980091037) (lf 9297933719155262193694) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 8265105220901695832128) (lf 1843297) (lf 1843297)) (node (lf 8389599329) (lf 1130538761970434152) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 2483200005) (lf 3522869) (lf 9076861010750892507148) (lf 2483200005)) (node (lf 59926672416781) (lf 639043) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035209) (lf 1144019869743693888) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150634525732254580904) (lf 1130500272620437512) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 918820095354028164) (lf 3309933) (lf 7231871355800711905300) (lf 918820095354028164)) (node (lf 97318457409704) (lf 918834384642424848) (lf 97318457409704) (lf 97318457409704)) (node (lf 5839167571) (lf 9371954890327439704108) (lf 5839167571) (lf 5839167571)) (node (lf 136905641320629) (lf 698140415546802196) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12282159251) (lf 1134992876326379548) (lf 792723698129174564) (lf 12282159251)) (node (lf 1405189058262908980) (lf 864776895597117468) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1827019) (lf 117659824472116) (lf 1827019) (lf 1827019)) (node (lf 8121131113) (lf 96760781733915) (lf 8121131113) (lf 8121131113))) (node (node (lf 10773348927598900822020) (lf 11677491246) (lf 9076861030542101807152) (lf 10773348927598900822020)) (node (lf 17114341567) (lf 9371765731446508404766) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 117661166649416) (lf 1990885) (lf 1990885)) (node (lf 3416479) (lf 78074452836360) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 1098960781980893206) (lf 2617319431)) (node (lf 130304007577741) (lf 1135030262339436640) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947140) (lf 1135023665605214292) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788191944845590572) (lf 698139315498287116) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 44533509398537) (lf 3375485) (lf 8560226080294565445652) (lf 44533509398537)) (node (lf 64324987412517) (lf 1117015860944044048) (lf 64324987412517) (lf 64324987412517)) (node (lf 117112149942421) (lf 7379562416274619760686) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298262528114529304756) (lf 1071941933398343700) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10067542152) (lf 10940039198) (lf 9076734923155465437220) (lf 10067542152)) (node (lf 2056381) (lf 10469621788) (lf 2056381) (lf 2056381)) (node (lf 6241820701) (lf 8265060179407863906358) (lf 6241820701) (lf 6241820701)) (node (lf 2072827) (lf 1130538758212337712) (lf 2072827) (lf 2072827))) (node (node (lf 30239724199943) (lf 864791188510081078) (lf 8707800059272789360708) (lf 30239724199943)) (node (lf 680003) (lf 9371864810638310735902) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 123158993305676) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 8560081958509419560968) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1188989884648439812) (lf 3440975) (lf 936845489046421552) (lf 1188989884648439812)) (node (lf 97318524510375) (lf 900806791724777488) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793800333) (lf 8264925065921484406828) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291503) (lf 1130531059214909452) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 29139004465171) (lf 98966985670672) (lf 8560036930209727168534) (lf 29139004465171)) (node (lf 1098981675319574676) (lf 774711505353801756) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804116164759) (lf 9371864819434403758126) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775538391) (lf 1130534358420930582) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 103914386137229) (lf 123156577935456) (lf 7674728331454972461094) (lf 103914386137229)) (node (lf 8389140541) (lf 819747501761806366) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 109964048269376) (lf 6510338135) (lf 6510338135)) (node (lf 8523800687) (lf 1071964473856475204) (lf 8523800687) (lf 8523800687))) (node (node (lf 92919941079177) (lf 105564055650368) (lf 92919941079177) (lf 92919941079177)) (node (lf 954875284611965060) (lf 139648580960286) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7986815079) (lf 1144052852273938510) (lf 7986815079) (lf 7986815079)) (node (lf 3440927) (lf 936826797214531596) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204363) (lf 3359023) (lf 7674638245168773726220) (lf 1204363)) (node (lf 11611234443) (lf 954875282128011340) (lf 11611234443) (lf 11611234443)) (node (lf 5436416009) (lf 100066833055798) (lf 5436416009) (lf 5436416009)) (node (lf 13282196222757368004680) (lf 698134917183275016) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 42334217707533) (lf 3195235) (lf 1108013061212389480) (lf 42334217707533)) (node (lf 1450033) (lf 1135001672419213328) (lf 1450033) (lf 1450033)) (node (lf 44535523123217) (lf 918828887218683948) (lf 44535523123217) (lf 44535523123217)) (node (lf 2007157) (lf 16845488184) (lf 2007157) (lf 2007157))) (node (node (lf 7822230220957683957892) (lf 819744752848519196) (lf 9076680872263355498518) (lf 7822230220957683957892)) (node (lf 135802505322663) (lf 7895990175650529263644) (lf 135802505322663) (lf 135802505322663)) (node (lf 761931) (lf 7896071253637961613364) (lf 761931) (lf 761931)) (node (lf 9372058511608756486326) (lf 1130511269750145062) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 123158188507292) (lf 1135001675037114412) (lf 1107982273275691056) (lf 123158188507292)) (node (lf 4362592303) (lf 783713201815928862) (lf 4362592303) (lf 4362592303)) (node (lf 15101305041) (lf 9150593972437638709312) (lf 15101305041) (lf 15101305041)) (node (lf 1729451534465302592) (lf 1108015261108060268) (lf 1729451534465302592) (lf 1729451534465302592)))) (node (node (node (lf 10000343173) (lf 3178809) (lf 882786900355088404) (lf 10000343173)) (node (lf 90673421238059478307651620) (lf 963886874261880899) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7181295691) (lf 963880282695057480) (lf 7181295691) (lf 7181295691)) (node (lf 16040960235) (lf 1130511267736879112) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828892453707908) (lf 3482023) (lf 792714902036152340) (lf 918828892453707908)) (node (lf 1466419) (lf 1008916274136809488) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 9372062976718496792620) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028053) (lf 792718756500865044) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429708439) (lf 774708756708950046) (lf 8707655926492527198244) (lf 14429708439)) (node (lf 499763) (lf 105563585773596) (lf 499763) (lf 499763)) (node (lf 2056403) (lf 138550545711156) (lf 2056403) (lf 2056403)) (node (lf 8121032761) (lf 882802294390292528) (lf 8121032761) (lf 8121032761))) (node (node (lf 125905692598437) (lf 1144009973803499566) (lf 1062957271447273528) (lf 125905692598437)) (node (lf 12819226783) (lf 7822284265248361283614) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 138551887888456) (lf 1892515) (lf 1892515)) (node (lf 3547567) (lf 1062927586512699400) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122439) (lf 3178821) (lf 936838891976654884) (lf 1122439)) (node (lf 6936768500368374268044) (lf 16912769148) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114897932) (lf 1144037461929738336) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307900154029) (lf 747682759690207244) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1225023082331250696) (lf 3539325) (lf 6125057705276382412822) (lf 1225023082331250696)) (node (lf 64324987297813) (lf 756691609286066204) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 7896071250339426730030) (lf 134704470204565) (lf 134704470204565)) (node (lf 69827109511223) (lf 1130538756333289492) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1302683) (lf 1134993975838007326) (lf 7231916401692590342182) (lf 1302683)) (node (lf 2056383) (lf 9150539909450900865052) (lf 2056383) (lf 2056383)) (node (lf 15101305045) (lf 12214452278) (lf 15101305045) (lf 15101305045)) (node (lf 2072701) (lf 138002668585016) (lf 2072701) (lf 2072701))) (node (node (lf 10847144907794593103878) (lf 954863187500105782) (lf 9003056057440805912656) (lf 10847144907794593103878)) (node (lf 97926681115943860034904130) (lf 1144001175227056158) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906709733) (lf 138552156323916) (lf 15906709733) (lf 15906709733)) (node (lf 3162391) (lf 1098953083654176776) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13490004103) (lf 3539285) (lf 1107982274886811696) (lf 13490004103)) (node (lf 97318524477583) (lf 1144001175226662928) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 7527082324569524437036) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773452463) (lf 1130534357749841932) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10182981046450943836164) (lf 10939383824) (lf 9076545764274534137878) (lf 10182981046450943836164)) (node (lf 1499191) (lf 954855490448949276) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 116559910174766) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204444672183) (lf 792723704772952100) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1288081172555055126) (lf 138549740724348) (lf 9076680881059448520742) (lf 1288081172555055126)) (node (lf 4094009373) (lf 1116985077168799774) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 112163071557696) (lf 6376054863) (lf 6376054863)) (node (lf 1148555360443678942) (lf 1107993270875504708) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 128104447402121) (lf 963875879145463872) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503909065) (lf 864785697729937452) (lf 15503909065) (lf 15503909065)) (node (lf 7986798631) (lf 138552693194836) (lf 7986798631) (lf 7986798631)) (node (lf 3178789) (lf 8559955859918876213260) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p40207 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c445d879f068e0cf4464925702d122ee00680010baa19641f188819166232c4314831867a1f641a3806f001a000445d87c10fce20c40b484cd07c2221443188c90f5a17544598658906f2bb4181844b0a4e14941d3839d07520e6c1a1833d01a601bc0068007000223ac3cf88e70baa0f8c430886310ca1eac3d687af10821f443ee833b014a08ec3b080550012000441b924901fe13c41739237110120de3ac84cd0a020b9c41887c110e6124433a88370f091e7e21f8525074a0e741d48343067a01bc92e879e95db1b84225852508760f641d3839d0752034c04b805500ae34b241bc5910b2a2bb2370c8370e82034c41b8001089601bc006850f07c2217c3d388b90e52034419e92630fb2219c3d9880710ca1ebc3ee843f0a4a0e941d4834300aa015c00580090dc20c4c933c103107220ec3e087b9106221dc24887330cf60b8c2d181b4a4cb1eec43c52638002112c037800d106e143c1f088650f5e1f7400480ff0e821b8240bc8db102d1b86000844b00de003441b850f07c2218c3d687d110be1e9c45c864d0686034402a80570dc20c4c41c87c10e66496a370c43f0a4a0e941d480d101a601bc39286e124b619ec930c7c110e6124241bc64d087e112c29385250a3e0d1c19e80d300de20dc92b88c902d2239a464c349067a01540068009000213341f0924910ca1ebc3ee810311920c0c16e84f10ec6220447188d691930d241a1833d00aa015c45d87c111ae1d8c2ec88c8a4af0d2419e80550fce1fbc3e087bd110222ec46e830324ad239e22585270a4a147c1d3839d07520e6c1a48345067a0344069806f00aa0034003800111ce0c0c475875924c2124433a87850b221654576850109e20f84440886110c61f043d587ad102a235c42087d10ec60cec05282db047d49861a4833d00de015443988770f821ee446b888324af1d8c27884cb249123ae6d3819317ed239e21f844b0a4e149428f8349068a0d0c19e80d101a601bc02a8057001a001c00088bb0f82205446b8763099617641f0924910c61eb43e880a5047e4944464c6a1189a1bac41ec313107a13c245dc3a507520d0c02a8057107221cc18984911087003400085fb0cf622e445d87a70f5a217c46483e307c2169428086ec906f034c292844b087e49741d2839d07520d0c19e806f24ae1e7e3cf87bf801a000447388e911d61e9c3d587ad1172218442183e307c20cec2d185dd099a0b9c33d88370f7e124292ec39d075201bc006800109960f8443087ab11d21e7a92cc7b91105495e326844b073a0ea4037800d00021e7c47492570f56133443083e0a4a719d49229252a4af112c1d4834301a201bc02a8057001a000447388e90f4e1eac46387cf10c2496c1f183e10f82168c2d2850110721bb41894885868601bc02a8057001a000492c84cb0bb20f8492488650f5e230c35585ab0dce495c189883d910a226c41e525987b20d0c19e806f00aa015c006800b0012000492c83a7073a0ea41a3833d02d234b6696925f0a561654241925ca4bf1d641cd83430f061e1436d86750626124441d88d110ed4976574819917752bb65e0819915d9496e41888150fce112c28f8347068a0d0c19e8007000205a417280a524a208fa696cd2d1792066457a5259899a0f8443288670f5e1ecc3ee8807020603fc17187d90bba06d292bc06f00aa132c2ec9249189a1b9c278525585660f42929c3a7074a0e741d4834706860cf4037805500ae0034004800106261b6c5c09253099a0f8492488650dce1ebc62687dd0bba0b8c0815253979e34b2928c00d001600042ee83e3036e493e4338899100d345e68b924f1b02064c5eb524f8ada120a68bcdab1a2e31ac66082b3249b0e1c914524b8c5e10e2924c00d00020f8428b91f590c2351e46a88889a5b064c5fc4cf7906a23443f54c4d801a002c00083e30b6247d442f4bf9831a2d0a5e7c1690fb21fac3dc883505ca2f3c67b8cab189a36045fc8d2c979f2f3c6d5866719312f3e6a387570cce2f3c65f4d479a2e31ac6608d4717f30acc10e9218979f15b41c586670ede1b046424b81979e2e045fc92478c5e1d3a922c7590f01490e00680010b9e0f8c920c61f247f218446a88a6a47b1d0c3968312a477057c0b180c68fb3026c8f880dd0a3a147c3ec87bf091548e631f866aa46f238c4185235843a0a52919c6030c6118ee10e8665037e098231cc6390b6618ea918c5bd0b821a02917c5b30b6a1a02916c361053948ae0d681af06d91efe3df887aa4530874132522795820a9c64e52258886151a911c757072a199c3b9522180b6022400980c6a4130e74904521f8f761f5c06e521d90aa1fa646d87e8a4370e3410e82af037648642398260a43306ec1c6825ea42f2154419c8db1065485605881c704cd484e161920ea4230ddc1ba8b4ca41f08741c6836ca41b05642ae8168a4170e7c1ce8ccaa4130b0418852078bda0fea902c7ff0d13234c40546878d0e16ec34440cb8196006406648278f7e209a901c7a7113a16c2411c8bf1045207e471881ea403039c01251ff8972139246cc8db11b147f642987f391c61fca3fdc89b0ff5238647188e0a3f70d4419251f9871a09828fbc8a523eb234c44e51f38f7a1fba8f8c159013605ac8f7c0dd158f1fa446d87d4953b2b1c653809d15392b1e04d80a1158d47b632583670a8d) (ReplayFast.packedGroup 6 0x20f604d8ddb1079235e21290f490e7061409f8b7b20cd1f060d581f28607235c1d383a50736064c1818b8316ea12d61c382b507a10c0e46b8193074e0e6c5e7809d074e2e041cd830311920e9c5c0839b17162e245b983eb07d20fb43e08b8f029e12d441bc38507a112d649f8b8503a603f4109843121810d1e25a87c1030a0d1a3e0c425220912d683a818522050d1e21290768607457c88191930c260c0c20684fd2351063e1d383a5073a0344069806f00a60f64474818f096a025c1a3809d032a2ee45bc8b9b170e2eec25482af11ba1ede83b8443018d12d604d8347832a066c572418f831e23a41d3839d177a0e741d288e9031e336c0c6806f073a0e9c474818f096a03440698097166e02741ec839d00da30b46ba8d8713ee32346bc8551043a0abc90c8d1d068e03d407e8d830ace13ac27186930a7a120c333865f0cca171c368862503ce08421a3c34706860cf402a81690fce1f0441c8d4700aa015c0c2910521de10ac1479107189a442a25ac09b15d5063e5e388e9031e0e9c1ce80d3012e12d45e1819f170e23ac0ae8393177e15ac08a8178896b23a40c783d9074a0e741a48347067a034c41b8ce10af223ac0c6848b19ba2c6c4398875013a15443e087b719b21f9c4498567096920de5e388e9031e0e9c1ce83a907360344069805500ae014c5cf809d193220dc6ca9049246f418c09f8b7a9b2b16543ac818521de0a3c3c2483787b20d241a3833d106e36042bc88eb0aa2122c6ca887310ea159c3e087b70fce224c25ac1690a5203d425a84e2993332646edc5950eb2057c3c187850c120a140c5813f0819326664c82af186d2e7e474818f074e0e941ce83a901a2034c037809700aa015c036883d173e11242ca83d9073a063459e8b3515f615e492f8741095e492c5a04bc791d2063c1d383a5073a0ea406880d300de025c04d809f173f2f1c5cf883c978f0f641a4834717862eec572857911d615bc0ae848b177e21d408a87b702f2138c4498397096a2f1c2a78528973f2e7c696c18d16352e7e5cf805500a600340048001031a2cf449088eb16720f8443287af0fba03fc6968d47a092053c81d4d2d830a03045c690a6973f16545cf4d17888602525cfc15f0736015402b8053001a0024000818d167a24844758b3907c221943d787dd01fe2e7c0c5813f029e2dec81c4b9f830a030413f90a5171b042c08c802491d3067447488d7074e0e940c98b9f074e2e041cd88c91719313691e8876981f087414c48e981a6063c47448b3801a001c00080a511660f82475c349068e15e42a5848b10ea1edc44984c70a5123a646b83a7074a23ac04e819311d22e945c18b75056a303a474c3a7074a0e6c5c088e9181f0f641d3839b06920d1c19e85790aa2122c43988750f821edc3f3889302d214a407a84cd096a0f441c38b8b171e2fe62b384e291d70e9c1d2839b032623ac5e7cb810332232457048d78136235a5c8c60f0819235e0c983a7047f0664578418f847e0e9c1d2839d031e235c6c44b8185620acc5b94b7b8c26103246bc8d703262e7a46bc39b03262dec46b8b8c831f026c11f83a7073a063c575cbbd031a2cda0c7c09b047e0e9c1d2839b15d62dec0c78afc95d723ac15983d10712064c5754aed83562b8e30981f291d706640c98ae291d323a41c383d105620ad460748e983262e42473c86111aa210246ec561095211f246bc2b311930e1c1e848bb86624942459c863110b232c3e848778bea490a41ecbf9179120de5f881931b4120c647188728f7f2194370c8bd0fb90c4e46588b2847f015c02a80d3012e01bc1d4839d07b210ec22586e10f7e08fc292874106251f6634886ce8f7f1efc6ed819d1b011efe709856108fa12a46e047bd8ac211f2373cd470fb508fe370843f089614941d2839d07520d0c19e80d300de1e8411f84cb0f7e1e8a189c3a724be16342ca8bec847f0d0c2928527089610fc37086e70bb2175403787a1099a147c1d3839d07520e6c1a48347067a034c02a8057047e1d8c46b88dd0f821ef441c88730fde0c4c24881690db619d49228b8103262d0c0cd8da0847f0d0c2928527089610fc37086e70bb201bc3d084cd0a3e10ec1ec83a7074a0e741d4839b068e0cf406880d3012e015402b823f0fb205a43f387c1107221cc18984910db619d49228bcf1a2d20662b183910f9f1d5c3b847a1801a000428d91f507c11bae46a88608dcf01bc02a8057001a00041f188610f5622243738518847f1b841ce83a9047e1eac47487a08dcf20f437586e718991e7e30981f0847f1334265843f0896149c292851f08760e6c1a28343067a0344069806f012e015402b800d000e00043e78861014a0f8c2d185d50bba08fc92d881910361f043dc87bb107221cc41a87ed0626124444286db24a51b86370874101a6034419e88310fb21b84000844b00de003428783e110be1e9c45c872910ce1ecc40388650f5e1f7421f8525074a0ea41a1805500ae002c004831324ce1e7a418c001089601bc00686e10a1e0f8443287af0fba002407f87410f3f034c3708001089601bc006850f07c2217c3d388b90e52218c3d688b30fa210fc29283a507520d0c068805500ae0c4c41c883b0f821ee443b84910f2e1ccc33d925b0b461952370c6e1087e112c29385250a3e10ec19e80d101a601bc04b88370fb2)) (q (ReplayFast.packedGroup 6 0x41f2886110ca1eac3d788890fba145c07f8743217d0c0e8619197236a13343989248814b0bfc06880d300aa015c02980a506060d1c21f87bfa09e09fc87a443f830a04fc3d69068868f10fc8824303832a12c4224806f00aa015c02983470f7e0c0c1df815f04fe062c2c987ac8f7f01bc02b8053030a04fc3d690650856103483585f30e86490a3d6cae103ce10321a3c0d100de015402b8053068e10fe0c29236814b112421f83d901a2034c037809700aa014c052822901361eb42cb819b0ac21efc23e853d0886031c827814f2082138c84184cd16720ccc3d047bf89522d2a3d6c3d905fe01bc02b8053033e15bc3d687d108fa110c06390690c2606ac3df81f08fa312c40cf844905fe01bc02a8057057a1efc3e88303a08e10ac14290f7060643ea3e8c56f02ba053c0bc8357071e01b4029842b041e06a43e8840d029a16cc00a81d28fa315bc0ae844900de015c02984fb09fa13d42a38443018e41ac43990708f7f11241ec806f00aa01b402981ab050209fc0fe81f503ce1efc8289055208a412c45d88768f7f15bc0ae814f02f201441ab840d027213ec27a922500491eb622480550f7e12c40cf844900aa015c3d68347a1de0d1c82447ad8ade0574029814f02f20d3c1a983570fa22b8414a860b0f591f4602b806d1086079c3d6c56f02ba1124029842b081a13ec27e84f50a8e110c0638b58814b0bfc06880d3012e1eb405247b783fa2b823d6c56107b201bc02b806d00a61eb43db847d0886031c83481ab0c2607c420481fd08711ede2548c9d055e31023d6c3d900ae014c3db888300a6015c02a83d90f6e2bac57e85610b3a32743e8821d08c61eb491447d180ae014c20484070c2613d478b85468f5b014c1a784090c16112e3098294814b112421f83d905fe0344069806f012e015402b8053001a001c000819f02ba05942b780a511661f443d6886307c6173c2ee8879072605e40a7844b055e2324242825321cd232625888c915c306ac3cf444b80aa015c02987bf21de112c5724879833e0594224805500ae014c43c87bf0962112e02a844b0856053c8834879833e15bc1ec887908fa110c06390690356184c3dc81f090f312c443c82bd029e1ee4464c42b21ed21e615e87b90856133485d47b984fe07d40fe9060889710ac26690c2887f10fc03780d301a21ee404e844b15c20ecc464819d10f20e2c65a8b1b8f1a32ea586c2d924a12c0e4398f5695fb48ec74a4ae188960ecc464805508960ecc1ec82ff00ae01b40298ae11e8a41dc8829161232a0a3c309840d035610240f884fb09fa10e48d987890c5e1cc465f4ae180a6015c02a844b10f20d5c1c58ae121de41248808613051e2cdc2044ae1833a2b842584ae7803e0532570cc07076601b40298b1b03ce103427d84fd0f06491c65b8cbf0f2e330243cc44b0f770ecc1e8444b85620acc603443f8f72064c0c780d101a601bc21f87bb0896066402a887915bd220e572916090f3066443c888295bf2b84588815b0b1205f44d5c48b11d749943fc48838766232243cc2b105662bda21fc1990f72064c1d9818f01a2034c0378055135610fc224887900aa0f6402b806d00a626ac0cc819d07660bfc2578f4520ee44148b08613081a13ec0d5828f03e213f48ca843923661e24317873116dd10fe02a80d3031e064c4d581990f720ecc068806f087e21e64648b0c8f73064c0c780d101a601bc04d809f0f761ee23dbc8dd09521eda3ddcafd076606740cc87bb16921e341e8838b16991efe0068009000244140a790c1099a03fc3df83e08f77014c02b805515fa2e0c029805700aa0bfc57e80c7003e00843dd916121de053421584fd22c621cc8b547bb83320674029805505fe2bf41478879220a184c20684fd0f7607c243ccadf00aa2dcc0cc819d05fe014c0a684fd0f772d8c3c8924716d11ee61d98055033a066421f8b4f15ce2d240ad817d0afa1fdc3fc87b90f76220c43c8b450eb2122c24885270cea1e1492285910db613c45a3443f8332067402a83b311d601b402b805300aa0bfc57e884303ce06640ce83b304d62c0c0ad817d0fee1fe43dc87bb107621e421f8b2d209241dc2158b8096b32dd483c4b2d87660a3c58085910819210e58d9160887f015402b8b5916ce15e42458491087e0f441c5838516e22cb43cb82c110860c52581c19900aa015c0298af516062e0e824907720c610ac3098b81881a41e427e8b7590e641fa581c3b300aa015c02980c7003e2dd48829161051e2c0a5bac3b300aa01b40298b1b051e2c0c5b9d101166f442c2159107166b1d0c43b4b039606053258dc42b04212c0e2c88b018eb21e1257ec2b315bf066458249ab85660ecc0ce819911d72b7c5818b0902b615f40be87590fee1fe457e87b90f76220c43c848b0922149c33a92450f0a1b6c2c884f11601235e31f868090e71cb42fb9242868f10ac147910722160c0e39e8876831f0344069806f00aa015c0368053031e0c0c1d383a5073a0ea41cd82ff068e0e9c1ce8bc4907b09fc8264347812e20f41a38ce919ae26ac6378595031a2c6c04e8cd910e60fb447588d715c71d640f9860d0c221e22475c15f030a04d4012821f1a2d21ce4398ae321e50d1e64c834711d62bae8778ae58c261022475c13f080d23a630881f0907b026c4748347107a34b2474c18d1669) (q (ReplayFast.packedGroup 6 0x11bc39684ab8e9e1ddc6b9446fa33e210c86540a581a2034c052846f05fe015402b80530956441487a87bf15d912ae17f805500ae014c41e90f31dc6411c7728425080e12ac20485b30c16183c87d90ff169a43e433d80cd019206240098093170519ee02b805500a622ec87b806f04d61cb433d483d80aa014c3098aed117220f48814b858352013c0124b8387f62e0625c854696eb0b6459a4b73820623144204b35801600042fa87430ba22cd2237c0a505fe034c02b805308de2bb45b98adf20d12dce17f8aed15be419c7498e9116df1094372c409080e16cc2dd84fb09ea12ac2a38461088e004c1fc44ab8b3e11a4255446f8dca09ac05280d101a601bc02b814f08de45dc8b09069217245bc0c28285230a3c8c79082ff00a6031c3ee8013003e053427684fb09fa13d48c485470e621b9c23a91830cf62d7e8c08b59884e22ca23ac5e908ea0ff2373c4c509b21b9c16e918688df09ac037805700a62cdc237906720ca1094037805700a622ec204906b0c16183c3a1906f20e219ec8368b4d88d612b2237c26b05fe014c0c28285018e1f7445d923b0026007c0a684fb09fa13d42378425081216cc1fc846b08d2151c7968f1b1e4e3cd479487430cf511be8be8f1f22da45e48bf85470e8619ec2cf846f22f52cde8af8f1320c63c5c2128185018e1f742048407002616cc27d84f507f20fec2b385468f67109484646e585fe014c0d5861303e2029406880d300de01b40058001029e1b943d990772082420c14081fd03ea426484a905f0e8617d459b47b380a6184c13f91a121821ecc8d58b49884e1022373c00900021b9a462c8d50fb51ece13f828f235e46540c282ff00a606ac30981f104d6185410985f1009e1d0c7a18f4500a610343ee84ed09f613f427a91b30a8e19ec8d6847507fa131426c85172362223416e85cd0d1e1abc3d988c48dcb0bfc02981ab0c2607c405280d100de1b9413f81fd169222e48464b4985fe014c0d5861303e201bc06880a50dca07d413f8281029e2d125a3ceb11d5e151a5a2c05300160004204840d084a13f481f90912102417484985fb0e862cde2e882d9166b187c0db8b0d114d1b9602986130dca41d445cc425081122762f8804f07f11b96029861304d606141478afd11761f74204840d084a13ec27e84f51e82464c8d391a32352151c3a1859f0cf64694237c46f095d19ee2fd800d0016172c31e861f114a1e9c44e88b90b621b9433d48679132219a596c05700aa014c06990f5117643dc3a1806f099a1e1c0c784ed21f62c0e305840c814b029417f80d300aa015c0298b03165a2bb487a4b2d829e034c037805700a62bb483490b922de0614062801f029a13b427e87870e624622581c2ff014a2c0c02a805700a62bb482380c90126007c00980cb032a06340c988bb21ee034487783d9012e01b458c90f110ee43ec305868505760ae4257863f041e120c0dd8567023d2c6603681569607053c5814787899a002400087868dcf040c3738516961b23544004b0380a62bb4037805700a6003400088bb15be40e4832906b099a173c3a1818f07ca41bc430860b0f5610344448ae189da145a56fc18501952326348871a90ef01bc02a80570e86063c43b88090996115486f90fd21f206a402585eb04a60bc40e948bb885622ce3028408910713340c79100901317d42e7800b000221dc30f809f115e06d43dac7b5101102560b1809490f341bc421c4cd031d1ede13e827706d9063e00680010b9e17d43a18842814b0bfc05287b7031e065425747b781a2034c037805500ae0d1c3df814f0f6e014c0068001080e102427e85f30c26181485c91892302133439688638b9e210e30f923f07c91ede1ec80d300de015c03680530012000421c8605081a13b427e87b7217245bc8c484cd0e621e1e28b92491112235404e87db01fd0d1e1ec805500ae01b4029800d000244148b0814f0356184c8609195081210340f884cd087213b427e81f9236644ec39885dd0a2e47d41f2418f814a0bfc1a3818f095a015c02a806f00a610ac257819b0f0e411c828828115c21cf482a82af10ee1eb604e809f16291e1e037805500ae0a1413f90fb21ee17d439e9243013a027c58282af1629063e1a380a5029e12bc0cd859f0b3a12b417f805700a610ac421818f029a1eb4206801f02c203bc74985bb088e151a0c7c05300ae0bfc42183d900de04e427e84f50e9e138c0c79065207241ac8388743099a21cc04e8b5e831f0f640c782ff01a601bc04b805500da014c0d5827d050209dc5708787055e07d4028802502c6025421d87b9013a027c56f8b188f730a0443187b9210a2c34821486390e6428c59a908890870f64141923b050a09fc06387dd003e053427e84f50f0e1d3c27185471e5a3c6c7938f351d7a1d0c3bb84cd1c050d1e05280d100de015402b8053068e12ac575859f0b3a053c029840708121814181434780a60344052806f00aa015c1a390ef0856184c883840d0b9e13b425785970e7a188c28c88ab0fa322f4445443f8d2a0b321a3c2ff029e1f442cf859d01a201bc02b805308560c0c0a6840d003e184c06390628607014c57e84ed09fa13d4181809d068e151c3ee843e868f3b0c1a38f488607014c57e83031606151c5ba87dd8126031a3e8c0a5095d10fe81d9079068f13342e7800d0012) (ReplayFast.packedGroup 6 0x55c14687110d0e3bdc87684dd22351e1e13f828120a913660068613031e034402a805700a64124575910b081a1094147910315da063c02a80d100de13b43c390a72092014c14780c9003e004c0668189030e096e0c6828d0e221a1a006c18f00aa014c12d800d0f4213642b9c73d0e82445226cc25b00a606ac309800d03de07d43d0818f014a01bc02a800b000213648289045209617d43d744d984b6014c0d58613001a07bc0fa87a1031e01bc02a8409084a136488891151012438a26cc053001a03240498091003e004c0668189030e184c2048425081a48ec12d81ab03de07d43d08aed031e0294037805509b243a4779911911ce42ac26ec01f0026014c309840d031a0654146831909e60db42a384dd0ace12ba26ec01f0026047c167839124a211242b944d9831e01bc02a806d031a06540ab828d09e613648728eef0a8e2cd416782db023e137488e44d98bea490c22484ae851b0c9c27f82c30972047a006c25b031e0154029827f001a1c8426c81e5051a20f6215863889b3184c0d581f103fa0a3682887432095003612d827f051a07940c78613035601bc02a806d00a622ec2049051084a17d40ab904d001a2024265904520ae012c2f782f103a10a3612d86130356063c068806f00aa014c41e81f103fa07d482888092089096e309818f01a2015402b805320922bac45d840d084a441c276910304b603340648013003e0a3421fc74322010a360c7805501a201bc8838883214e17d40068809098a132c870910d05e2063408f425b831e0154068904900de0a1c146873d0bea3ba477381ab24860034404878708aa132c87090a72212443402582f10bce07440e981e504b60db4074843e89ab135426c85468f73165c0cf47af8ba21e9e30f88a711561eac3d78801108a06d419c8229078e0ae23d0c1ab0c0e07f40f746e78642232227dc5f50c410c0e41f88450f4e1ebc46388ab04f31bc42d2861e839b007c063400d801a0004431418f839a034c0378057031e1e84834916f0e82053c85c8279060511d6165836c860706148b7805315be10340638283050a16cc2df860f0c0a004c00f9185230205345ba8325225e0b0c0e882af03a509e68b7814f217213b43c3917709ea13ec27681851e463c840298adf018e1f7413c8285002600842a391850dce11d48c1864b16be2dd4181912f0d1a17c42e383ff07f51e860e6805700a61e8483287b90e621d0c838906b09fa2cda3dcc1cd00ae1e84832814f20721ee44214b37885621e6302840a9087015c7488e9300de014c45d8b6f081a41ac833860b10f11ee60e680570f42053c81c8e911d2601bc02984ed0f0e2dbc83347a1831e0734052805700da014c0c28adf018e1f7445d923b05060a14009801f00421e843dc8843081a183c59b91710e5a45d259bc7430e624632421c4fb09fa051442187891852167c3c88c228f7322ec10782b3055e1ee4421840d166e0532421c4fb09fa13d42a38f270e5a3cd23d0c053030a031c010801f0026063c56f8285050622ec0a781cd014a01bc02b87a116aa1034203814d0b66183c212832505860744421916d22e245cc404912a90872dcc42191792176239c8984b73a2fa42f447391349087210c85b88092159210e5ba884322592d5602988bb09fa05145a2c74f184d1e860298185018e0084009818f15be0a0c45d81cd014a01bc02b806d041e0acc15787b90f4205142068b378b66183c0e988b985860c923d0c053030a031c00f923b11761f740a7814d09da13ec27e84f50a8e1e84212874f1aa91ee62cf84af0ade067a3d0cf1f0f0e3af20c7c14f039a0344069806f00ae014c8b0915d216a2cdc26688bb22c61d0c0c7878722ce13b458141cd839a184c3dc4347961a2102181c5f5001a002c31e85cb0b6247dc31041cd839a0c0c30981ab01a601bc0298aed03e209fc14081fd03ea420c84c909520be053c5ba9040839b184c3dc830301a2034c0e691a120ee184c052805315da0a3c1468b49081a13ec27e91af0f1246cc8ca91ab0e8612aa0e6c0d301a20c0c83b8adf01a603441819077030a3d0c7a2861303560294037806d050e0a341a3832103ca0c5c8ca91b306da0f64029814f028a430420584cd0e6210e4473913b0bca22e416781cd0726096c1c3819f235a165c22a87a0917300240008b73066d0d1e18180d101a601bc1a343038606184c0298aed0f73014c3d9430380a60c0c30987b3828a1032181c3030c26014c0d581f103ea07f414087b9117201bc0a7805308122d143d947b98c26014c3dc840c91cf17740068001099a0b641f288e7066d2d3654e8b55013e2c5a3dcc4fd060622e4309805311761ee40a28aec8f73029403781450356014c3dc81f08f131d643c447b9855e053c3dc8449013a027c257819b161522e613f8ade8607034402983031d323a5445c8b6f20e922e606883030c2601bc02988bb081a41e427684fd20fe1cb40a7878720750c0e30980a501a201bc029818515be1f7457e8409081a0a3c21284fb09fa13d418191a9234e3d042a3859f1176468c39685fb030a464c257859f0ade067c1e38621067219ee455846f917a2112181c0530c26103456f828d051e06140a284fd09f613b402988bb014a0344037814f060614c43c4867b08de466c86391b90e5e1e1a33dd0c3232e46d4398878688df)))) (q (q (ReplayFast.packedGroup 6 0xb3c8b346f380ae01e43e288d510c21f2c44c88110e82211c0d1860505fe1bcc0f0833721ce16b42ff82cf22ae45ec8bf916322bd462617f83052302461627e90e6a1d3451c8749150a263132c267914b173642c2874d13121ce18142048427229600bc03d87c511aa21841e983e5099a43a28bec7e90fe944c60d5917d0f3e07f489d8aed04d601548988078a3031814205871b084e1a448a5917322a945f60d5860505fe1d0437990e7062e0c748be8b499692452a8bec02f22fa01ec5e1cbc310c145fe0a2840aa2fb3c2478383d3005e0f941f184cd00f6131422a90b10f96403c0738899008a211c0128337011a0b3c1b6817782ee047a379c2ff00aa01e43e287cd0f961f0c46a88511132234c430888f119e211c3ef8339066e0b3c8b3917b22ae13bc28c87950ddf1bcc2d586eea2f7181438291758e8a102c8aa8427229645ce01790f0a2cf0154561914b07a600bc1f283e322c61314266845522ae42c480784ef008a04bc071816f023d2b0e2138ac2a2c700bc1f290f1098a45542f0871ca2bf109c8a55135834617fc18681e0a2631f2c44c882f055544ae1e4913aa24707f4135913b05570f24155512183460c140f0880b11a61f0c03c511d85fe446e1e48338a2270a043d0510d809a055a885c62f151d441639e861ea14b42944095103a1f601da836c5f9060a1d0c8368bbb21ed43fe46990fd8f8601da87dc7cd10a222bc30e424984aa09241b650f98a6e11ea87bc5cb0c3d43d613781dea1e30f4c2ec90ed89960f92874c14f21612e7e2148b9ea1c70b3c36a50df80d62b92865c4b909fd431e34885ed0b8d430e0aa90b0a17b13341f250b980aa04bc0018076a15b05bc66c50a7861a41b2852c851115e186a851c02d0052403a848c8ad00ee41fe44c87ca8657183c02f840a86530ca41ac832aa0df00f46a34b5583422d52836c1a3208941860d1830703c22eec31050578f061a2a829c1a303be413e5e38076a08b17e402c81e0a087068c072830503c204bc81fc80f207322f43f042fd80ca102217cc2fd06a20be23cfc06b0f3d3d5e08a856b09c93b9e21885e30c613b8e298852b077a1e0a36cc6ff00191b4e0d48047039519ce36c85b70da519be33985b50cdd3b0e1ab834f0f093ac625485610909206e45f881a9d5f085c1394e998be2074a26bc4d70a8d380e04580b49bb71a443684d9587760efc0f9410d8be2074c086811d004a02a41fe4d8787720c8a6bacd751b0e35d48e34d878e76477a6bcc851115d06d60d08033047606d26bac7430e6e472a6b9c08b0189351e04580b89a5b022c012471d8d221b5238cc7190b7a1c7268ec1ab1a2f18440f94cdb8192087c04582669077234441d4cd9811602da660c16302ba02da65fc4bb0d39326646a88c084b7022c063418f831e096a646c1ad043e0092637c30703c1313600e85c698531cdc3a191d29187201445e88c298470b0c1b64bcf835618342e34bc78d121f0a400c07510022f0e46a87c4919722a4416c8cb10592efe30e8bbd83be2eee34488a49053234c41441cd803607325dcc21d052521f6468887c973f010c1fd46978b8e1d6c34b8546973701341fd4b8f8c0218ca5c3cad1094237aa0dcc1a1249e06e25c1c3d307c52dd6299854508f92dce0d081b496bf1d6c5af4b6f87a6173c20983e296bf1a4c2a34b5585b2174401b81b6966f173c20b861e966b068c02c830503be2cb619b880b11a620fa575c6cd0edd239e21e854d08b1232609f8593031502fe2ca83c30f0902ee05d8013017d220e25280dc90ef159c1f4847c90e71d642c887110f05218e0ad83ab030521163ac86f50f05210e36486b90b8d1dc63ac83b70b1a1e0c304838b0ac61dc4404c63f0f0d117e2c687be88b7116c28f845e8f7f1d641db87848f5f49643fb47ab9c1e1e2c70947a99b3a384c3c78e108f4f15b43b847878eae1dbc3b886910bce171a373c04d07ed15ce00f801b0b26031a26ec7c5001e1eac3d444d98c8a111a146c069051910fe3ac86f50f0614d434e428d89fa2e42141c4fd0dcd096e8cb87312369063e3a1872d233d03361e08788814b178c1fa40918bca07e431a406f8ba206d2006c3bd2489002e0c780a501a2034c037805500ae01b4029800d220a413c87a87bf0356184c57687a103de44840fa90e722261cfc00580cd01921034009801f209e06240c3912304b6055a005d1210bea1744889800b00021e9a006c18f014a0344037805500ae014c00690ef208e22ec87b809121f6182c1428687081a102434284250c7e43cc87c845510e643fc37e87110e7a35aa048c09100ae00340c7805500a622ec39e90f68123015c006818f00aa014c8238283019a061c048428380ae00340c78055208e034487782830123024402b805500a622ec87b80d121de0cac878860f081210948798877165a4292048c053031e015402b800d11760294037809121e610942048d550127183c3a7409180aa015c87890f701a243bc036887702ad00360c780d100aa014c006809101261e1c3d08572812722ec21f910681230034309818f00de015402984d90f0e2bb43d0809120aa4144343840d08121a1438884250c7e4164826905308aa21ca048c4d9031e003402980550f0e03240498091003e004c0668189030e184c2048425081a48ec0d581ef03ea2bb4037806d031a) (q (ReplayFast.packedGroup 6 0x18143a2915522f62b84317879e81ff1aac0f880ff201e002c8d68077225e1f2c44c88110632092487387db22ad03fe07f8c6fa3be439a3edc6ab0c0a16a42d184fd0816109c8a585d922aa1a4438d82ff064244bc02b91b081ff07c435585a50b46015403b87c50f9a1f2c46a8851113221843ed88cf10220c6489780ff22ae1cc4377c4ef06121bc218cc5a90b46062618281e081ff417c355860503e217242d38f091e0e06ac0c4914b0baa17648a891550d22171c18c90b1099a03941f080ff020611240b282cf017619743684319a0be01140b7827d0cbe380a155c049231107c6155831903e2451a18cc057235244ba0f8c6ab063201dc3e588991022345c8ab8249225e46b40f8900e8493068c63741f186321aac03b8d1722ae1f2c44c88470f9a21444678605230a0aac3908f091e0e06ac0f887a122260bfc1dc915306720f1c37790e7062e092415e46ef8e4213bc3bb86ee9a2f1f34428888f0f8a235443086ab0e421d148aa8d1721e243a28c2c2ab06321c84315862f0c4e07f489781a300ae102c8c086ab00ee1f143e687cb11aa214444c8861111e20440f085ff22ae1d1468b9154a3030c1c182918522ad0aae89d86ab2302439c02a82ab00ed46060689180a3bf466c82f51d390c2133446a88890a3535563138d54a39718f432c51b981ca04ba8d3c17b04b50c6618c80550016439c8c0d05f2336403a827c04524010c668d3912f0632455c355904f0bfe068c8c051b1a09e07828d3d1a70d57181435551af830a031a8d6c0d1227646a65a4905ea34f417c03b8b4922760aae3e288d510c20aaa5a4c27f0f410aae30282ab169146962df8024a337061412d519780ae01da8c9c86111aa1f1403b518d8bbe0124213918988f20fe28b1c05500ed42b6068900f005e00ac8a590b1105f11e413e4319863244bc41786031e123c1c013802f2146452c2f1842708160fe427984f9173711dc2338546905f451c02b80770f8a1f2c46a889910c2204442387412312015c0d1860303c20cdc2d682cf22c6452c3c0c5e317351aae0178b488c6f13cc2a345738ae6151a2d5c26b01910c663018f091e0e06ac2d581ef03e218dc18c83212296439c1e9802f00aa01dc3e288d510c2458c87883e505564554262913b0bc21a4436783910f6d16ae7848f0703fa44ec068905f201e06248a5802f0556218446a87c500ee015414690e6855700bc1e980d1201e0f8c1f28449099a09f485841898bc6109c0c4427d808a42b482f4189811606ac02483f907f6009423b8467097a151c0c480c680f3453c2d585a90b4646348ab8079228e4634355807b0f962264423882f0c0e06ac39082ab22761e840fe827d03e20bfc3c083388557181c0d5919305fe0aac0f951938e42446a8c6c6ab0e421724301874522aa176403d914b0f9a2144447842715c11d9e37a85c68d5716a42d186ab22ae1d9c03cd12f00ae01e43e58899102246060f08307228d1d9e2e486050d56451c03d87cb113220bc42391570e621d9c89d911b05fe2bb4155c26b0555448e34a836c8d57168c2d486ab225e015c03c87c50f96235444c88611022078417f9181228e13f489090e68ecf07f431946ab80f61f1446a88610356172489186051e123c1c3188427229600bc2ec91550d22171c31f86430ece0c7c57691810e2e13e4355431f86320c7c1b647678b92169c3b386d10d9e0e34262866f08920f82891d1510baa448a8bfc4270c6945d642888ce913f235444f85b0a2cf180c3195131835607c2463c8d3118d448e5ac914a8c6f181421385e30c6d43b65e18072a1d3178c8a54a93811603224f6c003025d16ae8a785ab228e27b439085df00f61f143e687cb11aa214444c8861111e2044549912f0346015c68b91550e8a31bc8ab4d178c0a2b84213914b07a600bc8764ae18816345c5704a9393da18140d58a9303e2355631784089a2f13148984a9393da345c0d5807b0f96226442387210c0a0bfc19c8d5503de0ee43c0d1571e120f2489d911322a61e043bb8a929a2f06ac03d87cb113220bc3e288d510c218148bd91231a2d27b68a389ed22ae01ec3e58899102243a4897915f8346015c637c5ff18dd43a603d87cb113220bc4f691570e6218140d590e905fe2bb4891d12303e144ae31f866c80f701e4000807aa1d31f2c44c8847067218142ef86331aab07f489549ed93da44bc02b80790f8a1f2c46a889910c22044423914723121d0402b81a30c0a177c19b81e1059e16b48b1914b1737109c31849eda28e27b4000805500f6439c3e284fd06422354430918093db06ac30285df00f21f143e588d511322184423874113da1e7c0fe913b0c62109c8a583d322c60b3c561c3c9067527b603c87cb1132211c3e288d510c20bfc19b82cf1586452c1e9916291830f4c01783e48f0b18fc34246f38c021a12355c3c10f0916ae8a7915121d244bc8a380570c0a01e43e287cb11aa226443088c11022211c3a086f30b560c1418390e722ae13f48ba45ab8346078419b85ab0bfe455c3a291550ec20b7435590b1098a132c8a584270bc62e6a379c6f300ae01e43e288d510c21f2c44c88110e82211c8af90e713da0c1c8ab84fd230127b602b81a303c227b419b8d550bfe0b3c213915722c6452a8afc05700f21f1446a88610f9622643a087c311a61f7c4238305066e) (ReplayFast.packedGroup 6 0x17e40d187df03c109a602e81ab03f609fc0f74079860601e402e83390c26494a131c26306a609a2457c4290811218687891f50a35204e02c81a3237240fc822427d882e09f23cfc60f081119ee02f832b89da101a03cc30321ce44bc02c80790bf2451c19c840f23be0cac1814339a1ce0c0c03c91470e860ce489781a30bf20c14822881310a2223c4578b370c3e452c2e48429173e131428b832b89da13bc195915686730c0c02f861308120ce418191470852452c03c85cf0356184c181805f03f607bc14091530bea1d0c30c879f114d0ce619c867a8f3f2354430905f218519ee5728302867301e48a3913b03561d0c181808708521e7c8a582ff0b9e0f2419c867b0c45417e01c827ca01f007c05a4fcb80be310e305840895cb017c57242ab8bd20aaa44dc3b924251fbe3f7834d1136213a5dfc18501892ef6428881287c700d404f83e29777068c27d826f177923a60d1826f177d222e2c880cc908f1824414c63f0b8d202e01c8b37247e09f23f0c72f04921f7e5dd861e864306ac19088e88f9710e420444db905204ba181cfcb00f2108c0f9427d87a6173c85e4279805e01da0f9c4db09da09f489d8fcb00f2451c3a1830300a6015c02a912f21ce417c0d5861309fa09fc8ab81f305fe052c13c88510f9a01ec0058d73201d0c0e856814f228e01e43a184db1f96185487387e122ae0c0c200806b225e083c8c08c430e0a3072181c4db00f2451c3a18fcb21ce1f848ab90b10c1e42b43e5830300f24244423914a8f9701e47e590e70fc2455c307874309b613b413e913b114a22ac45688d3117a22643ef880b11161f2c0c4851900ee42e489785970006428c17f90e903e604ac0b782b321ff05ec0cf50b1a28e01e430a81ab225e083c8c0897d0e0a25aa856d1471f9601e43a184db216230fc3e68851115e055c27e91570bee1882784d21d0795136e784814f09b542460179091166d136e7e58467225e015c03c85f9034618541078f0900d2451c3a1827d227642c40158c3f20a61f343e5826b10a222644578811166e0784124914b05fe455c30784db004605340c982ba81df2d7c2a380ef09853c267e5914700f21d0c13e913b0c2a439c02a8467225e083c182818920da202c8a888d30f8620fc03b833921460f1c12b82bc8fc313bc3f048cf81d6151a26dc7cd10a222bc42344d789b6135a423c0790c3e43dc2e6915122aa431c31f84fb22a51f8639783090fc209e62fb827887cb0f4c1f2482f834607820c4c1a30bf206223f2c6090f0909e645788cf04f11f8642887cd0fca42e2181c5a30c4509f67e5882f00f2108c14f8615228e084c3a1827d21ce13f48ab85f7060643a4897805720c10c0e03c84ed228e09f487384fd22ae17dc3a1842305fe0c0c88d427d80f2108c02a827d225e068c2fc918120da44840f09151101642b487f427d80aa13b403c842303561e7c17f87e12162211c03d807704fa00bc8a5484785fe01e43a187cb1132211c88d47e180aa30fc3f091b8987f00ac03b482f80f23f2c2118615228e1d0c61f8439236220bc87380691e1201a403c828d22ae17dc5bd9061225d20be4178467225d20be02a8079084617e4836912122a20344417900ea36301e47e591470e86108c858815700d23c24034802b00f201dc3e68851115e13ec5819152987f3f2c8a380790e860a7c30a8213084630fc8d890e700d2053c20590b10c2600ac897805724ad46c627791570c1e46c420550f5834643d292bc07900ee1f3442888af09f646c48a9860b08153c2602b8b7b225d3c1e032840c8ae7173c2fa861c88cf01ac5bd427d809a06ac7848f0701a2417c8078063011609f4012847708ce03ac2b94d799af21f32928c5cb0c3918de27c8636a493204c2d888511145453e3029252a08701a427e840a89e701648214079a29e181403c840f09e6490e02f840889e7490c897914700f2103c8a78fcb00ae4924008806921ce0c1427991570bfe13bc20c8d172086452c8aa90b10bc6137c1fd44f3a492007400892511f96453c3028079081e3c2478384192296178c1fd83f90ace495c27984f90dee151c22085c6a4af453c03c840f2359494e2078408a4a33f2c03c914f24a2178c20c914aa4a3453c3028079081e18c268bc0570bfe1c9c68b524980f2103c459914ea487453c3028079247b103c0358408a46f180431a48b191aa22c2596c307165a0922900c2370baa11548e551f78d560aa28efd04321852126471884906991f863f088bd0f9101e603c91b180ca417a8d6c60508091e063028780a35303942668039020546263488714a30b177c895517b8b821a128bac39105e501e68a780791f96444e302842f081143a60d5879e9a2f09243478c6f8de245d440944eb8e0a0ca2273c4e70a5a13aa573c38704bd20a63f28851111d1f6e2da86848d5720a440545a98072133407283e5025e07c642f80ff91a61f7a03cd14f00f21aac0f885a90b46451c07f900f001646b482f912f20a601dc13587cb1132204418c81e121ce0bfc8c081850ddf2b9c06240ffa28e03fc355860503e216a42d186ef225e015c03b87cb1132204412481e122ae46043a2840b22aa109c2ec914a8ddf03fc0f885c90b4a168c63787210d56015403b87cd10a2233c3ed86ef22ad2b8627786f08fb71f34428888f0f8a235443081ab0e42))) (q (ReplayFast.packedGroup 6 0x133c1fd85ed23d119ee0aa90dd23a207dc102918f23ca17e433d84f2966b010c0fd91b7045208cc151915b03ee081474c918f23ca0b3c2fc87431669477e600805b03f646dc01a9295253208cc8ad81f7040a477c8e8529982aa474486e84cd252e456c0fb820523bf463c8ef91e4a52f17745b9924f07c9300602d809703f646dc04480430082476c8ad82630466300494ac411082e478445d91e4a527025c9498429085a476c8f0847f08a22b12949c1fb236e035421691e0a523181c2f2928fa26207bc0e8889b039d4a162f881d0a5070d6c132528180be02220fdc1fb214149e62f881cea40b09440e7511380be444a614c8a722092b5e02f88b28dcb055486e41fba50a081c8f281fb23b6105c37281fb23b64a14100915b040e479461490370066174494191d115ae49e401f91e121ba2d5440388671706112425646e583f6476c942840f010a2b5a0fdd285010e010c942820122b6081c8f28c29206e00cc2e891d103f6463c37290dd223605448f4912705b601640db920503111b9694291d1040e479402d81fb231e1d0c100915b25063e8c7cf82d916aa2014586846f114e0cdc9408305083a449c37291e0a50b016c0aa90dd251e479494891db00724a4c020915b0bba474416c81b7100a1b848d49284a527016c044840f15ad4a46021843501114a3e8e8928302aa43743a1880b23b6016c021928d8852022256bc05b15ae4794103842f01112b5e56b92838be617e4134918e95af30a49418ad723c14a0e02d842d25060222945c74323a14a0e0fd820122b6463c8e885d10bf24a0c86e8b55161a4a26453873f0c3d4a0e0a8912723bf016418291de985300f494191e1251207ec100918f22b617e461491db08264a1a614c41d0ba217e48e8861d114e22ac586846f16aa4374214911b23d230a40a882db066e0c148935289807a016c04492890852476a944d28922b6016c01e8089081e49ec943918f0be609a2944c05b007a0224207808b04a202e40e785b307d609a48ed927b231d4a0e045805b2506479c2fa803d085a0224100915b2512476c236906f19b20abc0c68d72a513105c943c03b0ba2187445386eb161a2e0c5b98449045241ba942c153224d4a0e14280c8a50308048e8915b0e86174430f527fa36e49f61428a92a4f717e45dd88a7114a1bac344885121ba05448e89209224d49e601e8ad7a0be40da569c4511511121602b8c3e88ff11fc297848487c300e41f04acf95a62b5c2808acea4ef0a3c30687c091d30a3c474505fa0be2baa93ac025018a0b241dd8326a4e7039409452718d66171a046c643011949be40d884aa4db08942e3526ba47e188a934c0f30049499e26f83fca4c716ec33442278c8e02360468226a4bf18042ef8632a4bb113c5b743e1899a0f8292dc6030e8a18ca92bc5610b41488e1de836ca43b48c438f52138ac61daa904c059031147ee42787e6a3a7474c42851f18abe138a8f6c56108f5477e2e7874303c1043e08780f2a363173439c861e95d700d457545d98bb20f928c0c4ef22890cb61a7832ca2af00e487851558e86188a829c4cd20a5454e0ff805d0111454629a85a0a297180c3a29188a28f2ae40938ad08993132489dc7fd0a5144be0ff86348c47188c2d18620a237137c90350e780be101a473c72f11cd21e602f8878a18716540c550bd8b1a1682858c443012942b62288b82a0c3177c31a505fa47e2eea829cbbb0b9e00e445386eb07c9345e2fc81de9777173c30e4b2da3f60f42575c45116dd2b8e3a886910e9d23b62e687390c4523a630681ee8817184c20548e78bf24182471c05720a504360d4810c91b70dfc8f848d38bf223a21f1c3d307c523462fc8bba8fc317e43f048cd80ae2cb245fc1ab15c522f63ae91ec91470c1c68b431980b20c62037c1a100dd22863ab8aea8ee31dc422f48998932239a0b4c15902d105f60ad817c8307056c0c147638ea61d8a0d9c1a1036506de0d081b682d705640b5416d82b205b20b3c15902cd0f7e1e983de87c30f4c1f043e787a60f9a42ec32f241106060ad818082ff056c0bf41e38346078a0edc1a303b5077e0d181de83bb068c0ee47798eaa1de231dc2af0c75214620b905e8ffb21743fe47f190ba1fc23e6c8510f991ec644c87b0911b226444647e391321f8a437c8bf10dd1f5e45f87d6906b234441a484d91b621323d2c8db0f4921b646d886c909f238c427483991c620e244bc8bd11d9225645e88cc801f234c00745b1914616c2449c8a10b6114a644b852891232254294484f912214a2426c8930a510d36427834c909721341a647a590960d32007c7a5001d1ec63d8800ea147182c2024d958356365274cc1a91d3132fe3ad8cbe836b175c0da4ec38b1a3b0a464c15f11911e9e3ab87a6a123161c43140918c0e0242079c16101e51a763ad869c844f06b4113477f8eb21dfa3c1c7590f0507be0d581ee82f305740bc41d38352074a0e8c1a903a1073e0d481ce8c971d74325476f8eae1dba3b6c7570ed91dae3ab876a859b06bc16641cb8352072a0c5c15f03151dce3ab87728643019c19050438c1e410a5a4c063169121ce1de8872817f1d6405f4aed80d62bb2822c56d244540fe2fc880a95cb11b41fc48d586c20d6c19243038296079406540798606054c03c4135826a0092405c41710150ce6348871e83c3) (q (ReplayFast.packedGroup 6 0x3fc421181891fe246bc04891e50256456c2e892a323ce17d40c491031fe146be029805516f7449c8cd90a08257428402381a9254602448f281891fe2022c032802501c6096c0bd8b7b00ee1f0c34480ff235e13b40a3812b224d2dee0c48ff100aa015c893918f028e2dea8d7c065019210341358613235d043608680b4a54706247f8802f23b600b48ad85f115ca4784000809123ca42840458065019209ac95388a525461a2406b8d17236e09fc8c752a783123fc401590dd005e476c016915b0be2479c850808b00ca2e1407480c904b60efc04891e5004e17d47d18f9f0c3a18842e6872123d2137c178867303a60e54126836ca54706247f89297915a41fc03d4ae5884a2b928d7cd17231d20f603091ae812306247f88091236e20f406b91e10b56428288dc5dd17062dcc22482291a8d43d6026911a95cb0124572504f90de224241ed0a103123fc47d18f9f00ca16ac8f0883d0002015402b9127231e107c03d87c521ea1bac8ed904f22b63654023804b206e4a7486e504f8b5647840c48ff1083e06ac03290ad252e40dc86e808b209d20f68508065229e20f2950c233055120f68f38091236e06247f8883d21ba00ac03887c30d122d248c787c50dd642840328fa31f3e43d48ed929d206e4a5c8ad80471b294a5e0c48ff100564a462ee867aa1eb01945ac483da14216ac8f0806503123fc4951883d005e2d648ed483d812246dc8f390a10b56478403281891fe201d43e287c30f8e1bac344882d1692463c0d590f5206e022c022883d004a039c89350f5a1ea012c026915b21fb42b48ed50f59f463e7c459842723b642b48ad8d9583f24a4241ec12123ce02448db8b49231e06ac85080650c0a022c022883d0f82009416483271b2a033a5a4c5fd21e920f60228091236e428413582a9045205bc70143e389da10321a3c2db07c502461a3809084ab01a44594091a3ce09540fe918f0bfa47440c48ff1012240dc0148b49214220f487e4adf88922a1e2ee8b82907b1a240ef91df107916ae302929e84ab06247f88091206e09548f080d3083e2b7c54343e38bb606da12ac1891fe24a5c12a91db0bc618145df425583123fc4048903700522d248c985ab22b617740c48ff1012240dc0148b4904aa1f145868b7307c62a3a56fc5ab22b62b7c20781891fe2024481b80291692034c03a87c50dd642b494cc42723b542b62ee90ac8b5718142f286350b562b7e21591e0907b09ac56f91268b5720f48ed81891fe2024481b84950b5520f641e85e5012240dc0c48ff10c0a2efc8f080d3084e2a1a5dfc4310c692b4e08d82f6907b179494c48058882192a2d5c47f01a62b4a12ac1891fe200a441e409183123fc42d58091004e00b4402915a81232d240c48ff10122463c12a87c3107b01dc1a3c40f0c0a0bf48504255a3ce17f48e885ab16921a248ef81df224e09ac15b90a104a209540308cda812347445df85ab169206247f88607068e01dc3e4846f085620f487480910c6a1c8417f915b0bc20cdc16d91e8868f181c2078639012218d4390915b0b92178487491e905fe0b6c0db8347066d2d260c48ff100ae2d2294bd29908324a8260ec4cd252d16ae8f381fd231e17f40c48ff100ae080c8ad91d1177e16ac0ef91df04d6449c8508061152516ae0c48ff1005a204483f8077081e10648ed80490b552efe0c48ff123c2107c8f38c1d03fa463c2fe81891fe2015c101915b005a4744850808b254e01dc3e1868923be449c0308bbea54f06247f8826b11c530768f08c1d1693463c5a490a0983b42848f385fd03123fc402b91d101164a8c60e8065084e476c017807711c61f0c1358689018a477c0c29126983b3074952c18500c2096a60ec1d523a2449c194830518394a8e0c4841f1fe14a862f191da978f01d45e381dea53f10ac17e529d9176478494dc45107c14a6620792958c0a18d2949c42707f14a1e30981ee900b0944402527b806608cc5b9527580720b640db51df80b20c1441751a78bde07428a9c2c307720c9a465c2a91196188a600c52b09fd2cd62d98408952b0e349144841823647fa41fc13901e520162f281ce8dcb00ec2ee867b05b221a43da81b68cf713341f2418982a6062485045ab8bc62b920c4c67b206e00f402d8189011216ac8c7840f085210bc8ed927b23c916ae02d867b206e00f40c4808b0356184c874802503de0ee40fdc2c9064d062633d9037224e06248ad81fb0b56463c0ff91e50356103c045805b007a10a48ed92870bea479c93b828f24e916ae207818922b610a421791db23ca17e494341fb8cf640dc8e8874100b600f4893818922b6022c0fd8841107e11bc58686891156201437291e503fe463c02c85ab03b51b96372915a900b016c17f8305231e454c93b91e523ce17442fa861a83f7456c40282ff03f60c148f281ff231d07ee8ad805b03f618542e8820b24ee479c2fa861b114e2c34372cb550dc9201619b82d90dc90626045805b03ee08148e8918f23ca01642fc8189060a1d0c40786892072229459b91db170a038c8d381288cf7449c8509293180219ec59a805b012e07ec8db915b04c600cc1198a97252a476c8e8804302aa456c86e80e505b22a540d982f9100a17b437083fb098a040a59acc0123be476c021815523a243740728031166a19ec8ad82d9036620143708103098a) (ReplayFast.packedGroup 6 0x73a413c273104e123a945c22b05c149f634c8258a4a7494c13952778dfe1e0a929c7fb104948f60f28294a46f0e5c3e7445d887a1172895c6c10edd224e2f3912a8f631ec444952318c7e179c334521d8ac60e542c683bd0f9e1e0c580865d22c547a635f91daa3cb14dc24051e18bd20fea8edc39523a3158c3b751b782361392371c3a70b06049c371918f83020c46188917f90761fda8b1c6090f0d456e25e80f2a24f097c88dc5eb03a1440e08982f6a1fb06ec17a50e3887a123a86ec06300494286475848ea06f182490e4ff18c1e10127d1c587024e26ac0c04fa1897213827cfc09704c534b6374812706210b5e16b88489a2f21e422c4b7b86f2154c050816d81fa05b2441d22f246d209e413887a90f321bc3f6480d8c1e490a3d9c1e505251886932848a8b5301a42034303813e0a8c0c1888305231f5c3fc424d8bba49ea11cc42f10f106262f1917e8123024485092bf049a109c12682390c5e18b420780910c0242840c48ff123b600bc14891b7050a080c8e8915b0bba1a142e083030f8a1bac58683e5068e06dc26290e323d10a4614891da86070c0c68b4319a4f60344400429183123fc4017824d081e0c0c0488601214201942158291081a47843e287c309da1bac586868901fe18848ad8319224e16a481b929d257116a6126823903f2463c0d481891fe200bc18190a1008e022c01280e7028e4374067867b04d6168c0ef4319849a08e48e881f9231e06a40c48ff1005e0f4c18190a106320c142d48b83025e437422880e3009634b481b462183123fc4017840f21e247a412682390c5e18b485080910bba42b40db867b07ca40dc16790dd098a022c36a80450b8a1a4c91880250b22039c27f43038122093430090a103123fc4029805500ae449c8c7828f0f662bb2126c239214202440c48ff1049a014c02a8057224e463c306828f15da0c0c206424da3ca4a2c8f280910c164284032925303123fc412690dd00564a9c68b429183123fc403a8b7b01a240da12cc0e9059909368f280910c164284032925303123fc412691db005e173c03b907f115a1cf48f280910c16428403292530c3e17e48c7828f22062bb2126c09121420194305880d22b6012c8f2925303123fc47d18f9f049a40dc0148a9320fe22b412c91d10bf21d0c91e918e84b306247f88f9f1f460244850880d22b6012c032824d206e00a48f2860b24a62a4c83f88ad0c41093604585f103520094074810903a60964126836d052203227cec06324ed1bbe0c280610ddd345e0c480771fe120360d88239214202440c48065101a40dc045927d041a0a3c0644b7ba14201945bd818922c63fc2406c189036208e4406829f0425212e403907f1525203604890a1236e182c032925303123fc4016880d231e212c3e48a93a54601da425c23921420244032927705fe0a14305840d09da06247f88303019640e4893817b00aa04c2406c189036208e40ea820e8bb320841394239a142024433a81891fe23e747d088e9231e015c2ec915b005a4b14032880d00ea1f143e18b0d0d12446c94c8a93206e43f48f285f90ba201bc68b882f036e08e411782c1074a09cc411884aa1fb0244850911b00ca2a4c81b92c503123fc4474918f00ae17648ad802d101a01d43e286eb257e10ac21390fd23c14a6696281891fe2024485088e9231e015c2ec915b005a203403a87c5161a4afc965903724f64ac42ee929923c94b2e88d90a100ca2a4a93fc5f90ba2187288dd2c503123fc404890a111d2463c02b85d922b600b440680750f861a243e28b0d0dd64afc13582851a2e077c8db91e50b4649ec2138b73206e476c114808b25762e0c86e8449008a02e2406c09121424afc96281891fe217648ad802d11d2463c02b927f23c216ac21291e523b64b0486e92cb04d60a1468b91b7101a03443758b0d206e011488d52cb81224284032860b081a032c343859307861e0a93fd0a100ca02440c48ff101a6035c93f9036a5930f0c2ca8782a58f16343c152c5a142024420792bf80ca310a2ecc091257e1764628c40f188517662ec90dd256a47a40c48ff101224284474918f00ae4afc62192c523ca17342fc860b081a13b439b861f114e22ac45686eb0fa241fc8b991db084a47843a68c5100f6128428c52c583123fc421391db258700bc8c9d19321e1176695f80910c16428420684ed03123fc4474918f00ae00ac2ec91db258647942d591e100ee13343e487d10b361452961c1891fe2024485088e9231e015c960c02b187e2f0c13e45d9a57e02448508c4303123fc4474918f00ae109c8f28c3f20fe22b48aa91d089a313442ec52bf80ca4282474c06311d14af62fc8743166d44162119104a2f716f48bd52bb8056106433d41b385b206ca8d7c5f1235d4ae60a790dca56f1a541664177808a05da91ec6230122183491e52b5809617bc17881d0a5671cf431152b18ba249ea957c5f1009e0ff226cc08f09b14ab63a0833aa55708cc54052a98e864a9e83f88ad0c45479e41682a8a1f7174487d40eb81d6130a881c091081a21cc343412b8b8216d436a40918122440c095903703123fc48f392a3801601ea8f3d10303123fc40959037005201da048d07f115a440c8f3809123ca17d4310d28b0c4146be02783faa1f743ec03a5103812247940c484231fe104ae04891e50312))))) (q (q (q (ReplayFast.packedGroup 6 0x1f1437583e10892175c0de866d0b764a7c74a45d782ba2bfc04e8a8c836b001c2ef81b5086e175c303912e8baf0d9c1ae829526423a520dac0a51e7e00fc75f84cd0a8214cc2718e631e862dd42288c4506ce0d740b1815f03fe4c72052c0071cc60d9c1aa804f04be109c30280431c6601342998541036a11ac77380a50cde0c6635f84e4836b3d0c069841f1e8614ec299859b0b422afa003cf0d000e3d2c73183191e7e010c71981b5081e108c2eb41b5808638cc0278eff004e212c0da4319800e398c7a58f0d004e175418c823b1dfe01040258e331d7e106495d85fb90d21f3454945d791663d1a18cc5330a8a0f6424180071cc63d2c22a8f0d06aa0d9c13285d700963afc1ec83188baf14cc2a283d90906001c7318f4b08aa3c34013835506ce09942eb8eff08aa17540da8c03100e084c433914f1705175e77f803f1d7e175c16c8f388baf0d541b1867689d303542288a9884fb48ec7554007a4763aac786835506ce09942a285330a8217ec003827d046e175c0218041007e120c2718c43110a10b42744885846e1154650888524763a22442c15d161e0d541b180fd0cef0bcc63f45d7800e48ec71144e9a6323db406a8a9884fb009c2a285331c3e010c020803f090639ac73c8e5d1cae09f473a88bb2632395c73583198a66150427184cd194109f6037880710ce09f2003c007261901c643487cd00f5001e2fd835506ce09940388006855348ec75340a388aa106c5c1407181a21514299860b08121094241923b046e19dc7504007800e034411b8f0d18da114c98c8f83009e01e49588803105a0aa413593211d49001e2fd8f0d09d222ec2eb927b100e41fc401888501a208dc0138319081e01c400380a308a62a8218cc5d724f6200c44280d1046e0c6400380a308a64c647528427257d31b6068823706aa0d9c13285450a66120454c4aa1a57e3a92274c0d1046e3c34013835506ce09942a281610a6615040b18aa118da31cc5c2804b0bca070424184e9190a11547ac8f1d00ae01c43e1868904923dfc348874509c61b52642c3550a661f3c0ae8b0f18fe14cc2a08c8501fa138c6504c8598fe0d741b18ec91d8a321465386d106621a441928c86990b18bc20c8c9a89d314cc2a2848306aa05742a0877309d2321463f8b0f1952328435480fd1db5321622a8f591ef63b2416e8c8098e701b41044c6d846e0d541b38265180d2a86068823706aa0d9c1328a810bf607e4747898782c6057c14780ce917b22dc4338b829057031c14c46ab961a20aa346c68d009e010c716468d9c7a0104782467788aa2a622fdc36706ba17ec91d82988bf71aac655930f02c6057c2fd80c51c4517ee2fd86ab18e618f473c85d7036a200c189882d0cae034415680d11cf20d541b382650a760d74580878f154117ee987835506ce099478686ab18e639e4299853b0a8a150445e80271cba387c2eb8b730ffe1a242fd8e5f00ae2d222fdc63d1cba175c0138b7310060c4c32c8b0d114e1ffc8828e750c0e1f042fd93190b5639522fdce671cba068400b835506c601342f18e5705e6171c16c868d130e31b490185fb0cee3a143848c84a20b17d4882531180aa46e2987d30f1e1a010c3558c7302c6057c65581b510060c4c90080c51d4132ae0b1815f018a3a3a639c5450a7614cc2a0816302be033c5a346ab9e1a0d541b382650a8a05842998163170a010424186ab1eee39f47258455046e034454c46ab8a6615140b18161170a120c786804106aa0d9c13286ab261a058c0af8237262211546398cab019e4c8a655cc730a760d740f786110f1232ac33c8c9ea62308dc71e80d115011aae025804102c605845c2802703824c3411b93111c7a034498b8f1d04de17f402b82a90d56077a98bc16302c22e140fc8f710bea108c9288d7915254c4611b815d08aa17549008c73161e31fc45b826f10ce2e0c1f380fd1d76389c0fc841b1da14c3e0b1815f019e3952786d31b262139e6786930f1cf14c4698f931706aa0d9c132816106ba058c01281ab052a4c8499193111caa3c3611982371e194c8e2a2853b0a661504748826f168d4c860b1815f019d4c7e98b836702c20d740b1815f004a06ac98ec295019e3a5298dc16102c606a40125319a632114c2278e6aa63339bc22a8f6ca62f058c0b080250b8616fc1ae923b25fe1a1298ad23b05254c4e214842704194c460b0816313060092987c2351cb94c360b1815f018e3952450c56907222282985c0a102d54c260f28210a5ef12642a680a102d621e497b53078bd2179c27053058b261c140a584fe90af20ec42b53038eba4c063228546a5ff06b40d58292a5fb15ec3aa81590aa2213297dc4b909c54be617892e4a5ef153422e52f58d761b2c2e352f38b7a16cc36a52f18872181420652ef8aa24bb21a0c5ed21ea0fec0578178848b14f429b84fe848309141a08240a5db0dfc04d816aa5d715ac35f92e9872e1dba26cc4d90a8d48de2b89236a5cf044c17c52dd86e60a8496e52e58bde074a971c1e904114b861e092df8dfa0a6e2c88782852f0a6c1ad8296a5bb085c12152b983ca0ca2388c71125714b6e08a84e2a5b317940e952d7863e083a96ac58d25a70f0458052d18cf209ca967c86f0ff14b3635482e4a597130407952c587161f3a95cc145064d4a8e2c887bea53b025c11e52998bd6) (ReplayFast.packedGroup 6 0x14cc0d58aa908fa0d9c1aa825f16aa00fc943826b082603542748f711e0a32a435592b0882739d47358413168d20b64168a9903562aa44428b59082639d41198f0a96b306ac554888502c2058c012803f168e08cc7858f0f0bea417a5a3ce751cfa395c2fa905283ff033c1f0836706ba058c0af81ff0c0e20ae41581ee953339bc1198078910b2a647354497828a1c1419343e1a4760d541b3888504be0f840678033000e0d741498e55092e4c8c4578e8f04663a9c958880710ce2d1c5758ea0968f03544798aa8915f18fc37944979caa0d741b3829306aa221412f80cf02ba125c2df8983123602844d788af16e9125e1f080331caa03541ae83670526033c0b08163092e0092554c16102c6010c01244978a8a14cc021847d154e2aa45418497010a2a9254cc2331e092216067882d82c2058c2ebc1a90082009220ac25f0cd90f8691d8ea4836b48ec5a340cf98da033c01985d7036a39141f08f83083e39d40b18161170a3c2c11981ab004a01347688027110a1f1458681b31ec10f8601980cf18da06d472285d71ee2058c0b081ab004a009c73a8f83105a3c2c0258ed108a210541f08884905b105464d47c78d661a720dad14f03690ab620c841f1ed906d60198c6d18a22a642a2853316b211f41aa853b06ba0f442d08c71055a3d747ac845103690ab603d87c7105a05741e48b3f1afe02841564c718a6614ec2d08e6f1cce0f242cd8d9c98a31514636853316b211f40198e1f1c8238f42288e3906aa0d741e883c91afd2d3e2d083d1033d175e5a7914f18da31447208e1f169e001c2ef854502c214cc2a0816318e218fc63981a9170a009423e8e3d009619b422885d71c4d31ce0038b4f18e218fc63685df0a8a0d9c1aa853304be31cc23e866c98e331447178c6d1c3e2d3c019836702c20d541ae8163052a392c1378c7f170a109c12f8e2d046631c263fce411c3e1514299847d1c7a114467a4c51806631b454c8b4f0c0a001c2ef854506ce05841aa853302c6321472f8057195631fc23e8c511cd601d43e287c30dd61a245a48e7d0c7e19b4334825f035243c401285c71d0206f4359925e995732146368e6f082a31fc7354c85969e453c6424ca9a5423c12642c03318da2a645a78605000e177c2a2836702c20d54299816318fe11f4642863f0cda19a412f81a9004a171c0de925f194f1acc3b74c85805205840b18c85035200940258ca700ae01d43e287c30dd61a245a48f891eee4a6c76b4ca7990a058c0b081a9004a012c7908f1d1d76114403d83e18f8a1bac1f04c85805232147908f1d1dfa326e126924f21593216014805700ea1f143e18b0d0d122d24787824d1eed31fe5ac8b4e98e718141048188969f31b4067803306ce05841aa81631cea39147c18f2501a22d3c7b88b8504be3c2c10692aa969f015c068802908a2105403a87c50f861bac3448b830b46077c5a78ea698db033c45d82a898a300a40178e6a979f2ab455d882985422a6a225c04b25f1033e4148c511052108c414840f1c460d9c1ae816302be033c22582fc969f09ac9904b0fa4763a3a550d23b1d412a6606b80d11cdd2a5e1508a96905300cc0b0816310522a6470f8e3d170a38b49588b0d114e4aca54cc73d261a4a9c549c0291525221603d8a9301ae39ba414c0330e7a173c0b0815d110a187c40588a7115a1bac586907f1052387c7138035049a0f948788e2d098a393c025896f85e2047a442c885114e188a442c5f902c2058c3758b0d10a2188c456907f1052387c7178e27049a06ac716804b004920a60178a932619029631f8bce8067001c73180a51e8e3ce40198e330052108c54987c520fe1bac58688ad0e86221479f85cf21e24af459b8a991ea23c4c2f985f51eaa179c34881ab10523d3a442c16102c62e144428eff004a17440d5861f0bf23c4a019c0a51e8e3ce43a18e63000e0d9c1aa8aa1161e06a40d5825f1dfe3c4c10580330ba217e45a7896f0c3e259445380a10dd62e0c2148f3e961f02947a38f39000e2a845878b5582c2058c0124b0f8086010401f8f3f1dfe1b9475f4aa1882e2a845874b4f82ba245a587c40f082e107479f8f43161317a43da4aa180863cfa54cc5f70e5a187a442c04f009a3bfc5aa8ebe8f6b11ac1fc40a582c2058c052802503520d541b3825f0b8606ac05285fb000e177c3da88850cda10ac9898b74910b06ac78981a91dfe0d541b3825f0b86177c0b0815d06ba14cc1b1866b0c621dbc3a286bf0d823ce41928f55023e0c1c75f82d91385212e35f876e8f6b398c0d4835506ce097c0ae8965122e19de04d88f08bf705840b191a4836b166c6eb40a5814a3cfc01380070bbe0d9c1aa81b50c7e17ec7198041007e097c77f8ebf0cda1774266844907ce21a43da92751e7117ee0da80070bbe18fc05288bb00da3cfc73185330a823d0c5ba84510cee19b475f80510baf138c0de84cd188906d60528f3f004e398c0da8e330832175c7a184510cee3afc2fd83e08cef1064013804b1dfe17ec85645d7814a3cfc0da8e3308323d3c01380070bbe398c1b3835502ba14ec1ae85d70096097c77f85dd15261f143758b0d22e62e0c1f28b73036e3d4422480a1098a0b3c33685c10daa2c043a28f550eee2c243178b4e8baf001c0528f3f036a38cc20c80270bbe398c29985411d7e014427184cd1526)) (q (ReplayFast.packedGroup 6 0x9f40da85df06ce0d74268860515ee01941498aa5264618fc34185c705521e02268cb75084e06d2210c0d71d490aa629d835d108908362188b08806700cc0f98af71e26015c0da827d02c205740b18007004a32a48c681a91e7e3bfc2ee841900ee1f143758b0d150e2dcc2248e1e83e70044003804903e63cfc20c8011000e01140f98ebf008e3bfc0248f3f0dca3ce20f9c1b5002222ec0f98011000e011c02280490552035c10642a98022001c02381f30092009c154807b0f8a1f24375846f08423d649488f02884300440038049008a011c10685410a66138c2108f05099a0d5429d835d0a660f442d083c90b36363a210c2d907924ab2154c1f30022001c02380451d72012476485dd004e057403d87c50dd62c345438b73089208a405d420d9eda3b3403c86e51eb907ce008914f036b06d421181b509d209f420782ab08323dc20dac1b503e6019475341f3855206d6274806d04fa05740b1820d036a009c017802d15ee32ac71780bd0a8a09740f941b5841a13a40da842109a2137c2108af7130e012475044d189d208340da842109a22bdc0248aa089a313a410681b5084209f40b0816315422e142a280791f123d0c79085d109a115162f48ae4884309f46558011198106d610684e904fa06d4008806517fa3a920dac421036a137e13e836706ba4c540ff41b58842173c10684e9036a3c4c7a1805709be01149608ebe89bf2ff413e41b5a4763a440da84d180ae234a210c20d09d22bdc02384d100d61082268caf7008e011403589871d123a9413e815d08e602ec1148c1d1d1d1086036836706ba48ec14c82130f6906d62a2853b0a6615040da420d89d2137c106801100920114023842109a22dbc4c38c73252e15cc76b807110a131ce78285d11eee17d494b861c96df0124750801109a2011c022807116de1f1403d4b6fa52e2c342e783e5098a09f45dd86230bee1c844288eb91dba06dc16786a51db6179c38e4afd82be096a268c15f01ae096c74a4421841a004421080d715f9108603d84e9041a011c0228049002e137c83f88ad16de134402b842089a341fc45687c50dd609f478e8c731d7618fc30584d117763cbc2fb85e71e661a442e34b6f9e0a3bf42e788078bf21872106c4df09d209f40b0816315ee201c22484791c4e083471680750f8a1bac5b78f05035200940328c9a9c5b05840b1805300ae00940d48efc841b13a426f88071c4e2bdc03681b1041a38e47194e2784fa05740b180d7016a389c9278e2c9c6738cc03a4e3984fa11e422487c520fe1bac4568b6f24fe3c72719c16102c6014c4788024900f330427444df89d201b413e815d02c6009c017802d005632a457b80d71c5e17a423c83fd017a08a412e8eb909be3c4439b88cb193609ac4034e2f9e0a08446014e2d889211cc23c8f4316de3cfa713c27d045209740378efe995305740b18ca89c3f08a405e4cab88e611e47b64c9b82ba058c7508c9b1d1d32a6013802f005a3cfc77f8c9b88f2097405e4c858b9e2e0a63fc425161113a6003806b00da08442744c739e4a3cac2b98f1c98db109463844e9800e019401f8c6d09d131c6235889c98db0d74003806506ce01ac14981ff04f9314630586849807011c6014a75809e29d261ecd891bea1e4c6f84c058c1a0a043c24c038bd609740e74bfd88e6330214ec68105392d662ef866c96ab05840b185c300492d1e304868494eb094c94c496f89be25ba13eca7504f906263028188961f0d9c1aa815d02c602dc05d804704c12bde0b08163035601ac0124aa9807a02da400c5dd007620045b94a9d850a032a54cc2af12f529d60328eaa910b015c03a482d881e01ca210c4210bf243ea415c5890305201e0329320900714ec1ae8b008f6b01ac94346ab90aa0f2a346ca9d14e919de7118e5501a63a922fdc15d0baf057c0cf44e986ce0d7414c8a831d2a01ac9914415878e067a126c26f23ee2d220ffc60b0f0900fe003803f00ca395201fc085007e0344067ce2300ca001a042c05f000d00fe003803380ca3a52003c0cf02c2058c2eb8415007e112400380cf010a0f8401984e9161e2a8401d85dd03fe0932274c007019e02141f0923b1d42105c45d8ea6882b001c067808507c239ac72e84151cd6055473386e51cad105620b88bb1ce9104e27f90e6807f001c067808507c200fc040816102c6104c2dc8024882705840b18025000e0d9c1aa81a90b8610521f0c5e9008610cc3da403f80660d9c1aa803f0352097c4b283e104664c321f0c15d122e06a433b8e5c807f0d541b380cf16aa010412f83e10066104c01f802702ba13a472b8ec904664ac420b8a8115ee201c04e8867150d13a62a08533007e138c02084e9110a105c2668083187913a61aa815d06c6301457b80fd05e62ff2209c03f008201b40ae85330a821a3472e8eb909c613346028aff01362a321f0c2a9010a033c019800706ce0d742ef84370c6a1804303829526424c8c60841ffa49e2e0a042c3e1019e06ac042860d02c2058c01280830811021606783e103fe06ac0b081630c260094042840883ff07fc2a28533019e0f840d58aa908fa00cc1b3816106aa05740b1882d082639bc7c19287004a09ac020825f00f24ac457b8c03100602748f34413819e0f841b3835d02c6057c20980410bf620aa209c033019e0f840ff882d0a8a) (q (ReplayFast.packedGroup 6 0x42b67b88dec9ea34b2437f84779e7e3c8433a8cb51a12085c13988210fd23aac0c68b6288e311c43178c5a88e31d4435b874f0efa1dec2fd86fd0c121b1c7d1838d0eb218fc110864506da3d4416282eb0986099c2a3847708e23cba587cf13215a1ea45878d3886cf0d841a983671e8d3a560608024961f2c3c74a8eed8b7216d47764e958782491437d86d9017e4b4c7bf8bb30aea14dc2958377196a3e8c7c482250c961fd432687e911b23aac5b18c1d1d2a37ec34f85550ec542b68568f12a1870b1c34e50ad8f5234e41e08f7f0cfa19fc7d1862920bf1b143a84fa394aa171a7bfc2c70d6e10fa587cb0f1efe3e8a7c4c18317d93dfe1c683c10eb24b4c922853b24563dfc32f86651f113dfe05f83c10eb23dfc0cf4fa3961e1d6496980bf0a76164444d8ded1bae359c5f68e05087a126c737488b8dfa222a776c6c51dd93d462578f2f1ea20ff27c4c7671e253dee1628024961f2c3c10e838d07821d647bd85b90cca07247bf826104ce0a1405880ab033e16540c581351f07165409d818a9eff08741c6815d0ade02cc907826705d205e27bdc67d0cfe0f043ac85fb1eed2c3e58782851ef63dfc0cf4f77871a483c9158f769eff19f433f838d07821d640ae920f24560b1c2e381c925ce1b147894f7b87821654964828d03152c3e33e867f043a0e341e08759161e19a42f381c905f2097c7bd92e7033d3dee02283c10b2a05bc66c814f03152c3e10e838d152a098458781a90392483c7bbc2c70b8d3dc684883ab24a50c2e138830b02f93db63f387f303053d762b781789eab046c74c4f0d8e1e3c327a8c01108193d3e1e087590e1e1c247a34f4b8f322d927a3d22b24da0db25d9c3a1073a2eca63bc2a5054e31da79fc39f1e7d3d0e3cc8c5c9e7f0e746684c0f8782303a6e6c2c706d92d6e5ad8aa51b990bee74882fa9e7347f41e54cdb80b6336a799c04907f93cbe21c805f08193cae96487e5017d3c962c381829e430a9c65a4f1da5922d1c05f4e75871a0a7c1528c5b1a1206ec73a4f138f32383a788c11d02f13c3e33f85c69e1b1c242e34f0b813e117624d845c9cfb194c73e4f05813e0372781c22110093bb63a8874b0c521d9a773c58303053b761c980b304c93b6e33e88049daf08843254ecd808e4812764c1270b06060275fc53d08f53ae608d84e69d5715749764ea59c72073c02084389d330fa42734e95871e044c973875102f218bc6014e9186c2099a745c2e904cd3a160d882409d031be438185c69cfb027c1214e7984e6207c4294e75843a0982737c3a71f450c0e1d58302821b013c086454588461512735c5f924a1399e1bf92f69cc7105c8e943418bda0d0272fc5f521ed13462e684d090530a944144711877a1c42727c07d25c5392e25c92da9c8b0e3c8814e41871a43f2242c423090906ce01b81b2977f178c5df467b807219ea716c2af1c5938f61bf8e2696e70e445b94b5587062d52543c03b150d1f7e20c917285db17ac3ef40e985da03a22a0c5ed0a8138e602792789c6715c4974440b80d6102a717c04f1d31211e1db87bf108e1e0a716c3c10cfe079c91a4e278ab64c2a711c55b1e124c2a155c89d0556097a6c3c1e51b0d387e2c683bd0f0533061b982a707950d061fa856f068132ae2ab92ec954b156c5524ca98d8e139264dc2c3027a2e1445d828f017d0a460c1829101bd1ece1dc87b298e710f42a98528983b14ac29a8bfd8d8e46da5c2c13d07760c8a5b9c6c10ed92dbe14a8299011643725aac55d02d52d3e21d8aa296130edc6bb4afd8dfa1d2a572c04d09ae478256fc56b25b52b5e33387a6956f04540bc4aa5813a05aa551c5870f061dfc1cd86752142060a3b3c6fb0ecd2a866778d77130f0a9456048bb8786430a422c34b073a0c041e54801873a0a8410b83cb069a0c0618082708fbf011c12e81d28f03179c05245d1830e0f0406545a38b0e26ac0bf40e981d24ada2a2c5cf22e61cdc9204541809a499a21ac43515ad13a631f84df8c161a02268c5f70e46187a210c3f900221022156c3e90871093639e87df03bd07fe18281e0810b093471140338066021471180650066021457e80ce810b021413e81ff17fa0d540ae853b06ba14cc0af8b4e8553054c27f41ff802200f400341f3807617745b941b582c2058c4b38024806700cc0f981b504fa0d9c1ae8af703fe001c0348065052622bc9918e9106ba0d9c149803f06c60c8c5518e8b060a3a6a126c065247507fe0ff840f04fa0aac156827d03e62ff20ffc03303e609f40da836706ba093457b842b0b560a4c0ff932319dd0936154842115fa07cc57b824d00ae3a42126c35d03e62bdc1b382930066058c0b08421004a06a45aa82a9036a09f48c686050d0a0932210c2a9036a09f48c681f315ee00cc1b3815d06ba058c029806900ca108414988af2646093412e80bd0892134401780750f8a1f0c37586891706168c0ef8e9089a33bb478e8f771eb217f4890424d884209340ae81631e1e3ddc016880100ea08a43e280bd0dd62b7a126c15d02c6093411480bd089213445a4881120fe01d40178ea089a33bf478e802d21da2a1a126c24d1dfa200478e42a983e6001c01f84d1055209f40da85df15ee01a403292931caa3a4474d8e8b06ba0d8c18283231d42114455b44d180ca3a92154cb75000e007401f803303e6) (ReplayFast.packedGroup 6 0x19342a48375013a2a9470bc7ed10de11746f64d0f9936018a65bc09702cd328e7848b6299371e4c7074ba58d8e046c17c41c3871a3a44179406380c6070c9028e1307221b045b9876f0a5615b49698ba518bf46143a84ba58d820e443b7852b25a60f0433e867f1efe2dcc5b3c6631f45226e1579218851319fc33e8f76850f1bfc771876e8387018c0e1920504eb1b0471941c380c64814360839103862d9c6878275196e026c5b9876f0c9a43f464d427594b21b0462f8b731c82198c32e82c70b8e189c3a841c3a40a018c5b98f2b033d023636281c305f1018e13a8ca3050e05741c7811300c60b0c72282f30bde06a404683b911360db411182890ae205e402381cf1b0e050409b802485130b0c0ae838f19460ee41b6889b02260bcc72285ef1c2e3d3c19281e505123d2a046c06305860a1c089838f05e6057413a8ca31c2215c40bc818d012e2e9491b864d04ba02341b683bd1c2a343c65b92dd102e21543a08cc080c7384c9028287031a018c9208bb317da493c8f08cc11969493e5d988530fe63c946f652419c661b2c35d92370cba316c7168fa2a477126c6f6521f85e60db40d882150479018e8f08287031a018c15c8f511ae7032c8394063a40a0a1c91b8113031a0e3c2b8817904ae09748f08f5120e635cc031805b0412316a2ebc73d21090a1e13a8ca30bae487c7088e1305860e440cf83b902be04f45c2836d050e22ea90fc5d704ea328c9028e1305860e440cf83bd02be02fc964836d0c8e2d1a8c6d17d154939d630882948baf478413a85d71c2239d45b14e858cfe19f43c34e7586ea3c846b38e75073a1aaa657c0f5023605a40b38557013632ba73ac8170fd20e447908cb516c647dc04d8c9b0d9a046c74245d7a31a09d46519205243e316c73a8e131c5a197433183c10bae3dda90fd1e116c60e349028ad71e130dd46b38dd7073a3c24552520584ea38428c6d18d04ea3d4479f8e1116c60dd490287e910aa47841e55205914247de65a8cab1bf5326e2b6856919353a163b982f90c9a3a128c6d18d16c5479604e91eea31b0e3413a8e1115ae46348f0cd670666383a8c6c3751ea23cfc1e58855225f1fa482fcaa51bad3d0e25c930299471d643ab8e1696270f2c66083751625326e1ba8b5b154a32ac651447186ea2a9213ac275193605741c7811308e20b0c72282f30bde0ee4161875f0f523c4c7bf87590db219fc7a344719936044c1c78f431e421d7c1678471196a359c6dc839d1bda127c0c68bed1e4a1fd43fc886d0fae3bb406e918d1bad326e82f8f4304ea1d7c3d488bf19361f9c5f68ded0fe6440e1d08f24a15b18bc3a8505f9e8609d43af8c5b0f523c4c45f8d6707821f9c1ce8f7f1bda1fcc7928bed259202fc37d867d1f4618ac82f410582a64c22080c105000604027cec52d0a7a120a7aec23d03620be27a1c2750ebe0b3c1c684710f523c4c6dc8759078237b424f8f4302ba044c0c6889b161e2fb46b38dd7087a39bc96f8e049e871d7c13a87a91bda0f043ac821d071a2d8c2ae8c5b055e06ec90c8e2d04c2025c3268b5500661fb4437845d1bae18ec32f8f7699b711548de44778a56479213ac75f04ea1ea2185c75d04420db209dc15b0fe6207c1858848826b04ec09a42759ea209d423b8f131a1232d437f86d9042e4b2433a90ad17d911de13a82b91ea20ddc79f84771e2634246b38bed196a056c10b8cdb117e044c7a187f510423e7437e912e9e870e3c3a988170f4a39f415f91e11bad336e1bb87530fce1fa48f9881f10aa200223bc27508ee02fa45fccb51d562d8a13ac8bf1ea2440c5d282c30e220ef478986d91a122fb470286ff0cea441419287f903aa208c13a4b0f81663d7245fcd09117e1d7c1678471161e19d46dc8ded17da161c24f90910ff249942484b0f917e032c3af82cf08e212c41c68f51033e044c6dc8ded17da127c84890770ff20aec3eb81bb01ba0bcc04b835902f214ac58048bf9a121d7c16784711ea202fc45f92c90c121bf420248bf8786165445f8675031a057c79f838d0eb24b245a386090b6a18fc3188b0f11923d0c0dd8cdb041d2c3e587871aa3cf072436282f8a2070e341619102a3c30bcc2b781b1253a05e28e9d21f0ff146de3268762a34b45cc29384f0a31b025c7ae4de9a20a42446f45173893e122a8a7c7991a153d5e25c8f56a25f0e940be8271061a0c148cf4e9582c20b1490740c381863a52890c1c7022e0be27a5c2c302ba0e3c0898e4505e617bc7a781cf019a011c7a5510587563b9a881c3bd0eb2057c5c2813d06da22ec10f8063019143f696e90fb90361fb2876c7f90fe61fec4118853100133ce5908aa519e5437602f8156961f0ddc163869106da0bdc10a80f504e620843f48b0e89b30fa497d41ef82ea02cc26c406780ce07ba440c0c91175196644086589e9714ac0bc4f0b8fda0274437845c9ddb15643298f0a88e311c47894ba5873e0e845d24b0fa41a3d2a238cb0f1a721ea42388eec9f3b2fb46b38ec91c093d461528d089ddb1b6479f80bf06ee1d4c6848bed1ace0a940ad8eed0db61bf47028583024e060c3fc87f70fe61fec411883b10a6211418a8c5b03aa18bc0438801041e06ec65a4eeda48e316a3edc5b30fb511c63d48d39161e11c245fcf9d117e019c0c544719dda11c47a88f210cea32d45f68d09042e)))) (q (q (ReplayFast.packedGroup 6 0x54c063820900264b6298cd32317d9381e62d82271d56381c3f34105820a361a703d31917da34243d483b90fe60acc1e883511b0e04840bf92670b0605147034227844e38429b3c217073e09c43d281d5057e2e1290fc20b04221d4404092e4844f064c62d8b631a1a089c99d4399897a12ec1664227a43e018c1cc815f0f520f0c05f92c90dea089c6b3832f1b39089e3ac922b044e34246b38cb505820e0c75587eb0fd220d442a8f0f0c564b349a58d8f26aa1d429a5c39d1981089e790826b057232d4135809b203a089c1b682bf2696359a945c7e70fd6212441a928a845708ac42453658fce1fb4424881b05a10d2e02092e485a30d2c168823ca6bb17ac9ae53638d6a32fa13bc27711a94d863ac86ff0db21e0c13d853b06da0b2c787874b0bc21d3a9afc6ff0db20a3c192535d808207429adc1450f6a13aa9acc265042a1e929abc5e504c5215e42b885ca59b03f496653558d861ad478753538bc21b5a42bc85707954d463618750a69f0dec2ab80fd02d14cae9958bec9d930e9c764534d8c061c7a942c04f2509485e3f5883505c1463e0938583231d0b8e1e5921705c54d2e10b83811d560e943a9930ca6931784368534799ee0b92440c01f0036220299dc0631a714cc636185c691bf15741c188df16a94a5e1328261008e469a358c021002e02da356c6b10b4a1ab2787c67d1e1d018e0319296a0531cf4814501585ee012c17a5003a02a0c14801523b895e407c3d5d23b1bad018e03187ab07224cb662d925587664952992c589075e0602933c3af10553e2699d8dec950f103c54347ab9c223e243d5932d1a1a487e78887a89f13064c3d547b79ca21d8472447aba52e0664031932505664cb41c283b90586499c7c48cb50f562d8c1c0875901363aac3f6881b0f6e14ec3df8783050219f494d814f2662076400b8f0c8f6f0e141dc82c3053e1edc90f814f25353e260319325265a0ee49a38bed24ce384c1d78f88a68f497c9a2c2810db14d0e1ce83caa65b4a5c0cc81931c22499c45fcbed1ace4cb445f4f898b1222fc8be8f889e433c846ce53418b8216ec38d533f89724cf61f48bf8a677127c6dc53398c221c6a99bc1ad03560a5299ac5910f114cce8cc91370476407297fc0c725fd4cc617981d9039d4cbe2f5866aa65b1f9c3f9932ba64237b2992d29700c61eee1c287baa6430e9c7924dcd8eb63732898c29905261834898514f872244aa686ce911b392e062b38b8099c334348a78ce0a63f48ac98ec571246e458c31f80bea63715b43d3865b22c54c562f582f4a59f4b3c22e5277877a49da0ecc2f30bde0bda031c1d900c607646ce4c93a49e20aa63bcc7719263382782c49b1e09494e4398cd0a49f1fec1a650fb91ca1de27aec20b042601743e04f2b8cea494a0ecc19903b22d8a649c2a50546324a0ecd2671a1207641c8932111421db43b7864d0ada32d41bf809b0546085c9928befa1f6090a3d8c1d5064907665b18f2b17dd075e0ec81d70f612fbe5f78d9c995f1bfc1934bef8326499c68493171eba0edc1c29321263a085c98a8caf05864c6c9278beea6374c7c5f64f5d9a12064c98d4caf81360dfc93387e7102a32bc7ae531581360dfc93382f505ee06c498a8caea6434c8494b5329a5f63672968c3ad25a14c9e107862f1b714c860c99321263a34249938bed076e085c15186cd070a493c5b188150fce0dfc04d9325048619343d3524f87561fcc40f818304e615d492753279a121b349338bf117da2d8c709882b0fea1fa48fb532586fe32ac5ad532183264c745f68d092636384499082c30e222d8c991ceab0fce1fcc6f45321a4ce4c5c5b1931f87021d4c1d582171d561f9c09d8d66a63b499c65a44dd89ba01da98dd2671c224c6665a8bf117da2d8c75587e70fe620ac7095317854632d298ad0fb04790c063fa87f90f4a208c18048df8fe2237a989c3b707a14c3e04d927497e30eac1d68bf0a61b05643f7530b8a7e14c42714fb781a63eda984c09b1fe54bee64d8e12a523180494852f98936037297bc21d055e0982454cac701c10c4e18988a8a5d347f441552e780b601741495163a592458c05f5267a52e0e3462d82b50f76499a971c15504114b6e1fe92af0092097a960c3b305620f4295dc38d0d96198c3b652b187062a92956c383241941968328309208d4a860658094a4cf499c1d88aed25414aae25f86f70d6e430a950d2a124ce0d6462d838d03760824953c15505e54a861e69266a53f1644969529d871a044c587529b85860c8a46fc8df0ec54a660a98208a4cf499c94bcf2b1b39499e933838d07a14a4e7da8ff301a641da948c6030f114a1e3f48b548c6718cc5c78603248949fe02d80890026031293dc4c30a8d49e65f681271c0949d65aa8ac701b1499e9338c5aa4db03d40ab52679e560ad46ce525f85861bfc192524f8cea2c02920c62f041d48162619302a3c30a64149860d00ba44c28bfd17f06293dde207861e9e97084c105805d1a393cae1e3806285130f041444f139d223c4637f92c89e1315ac7884cb781ea32da748cf131c21385e46186ae9a1f02fc33a827280c7343c90285711d22018a687cd0f240a018c7848c9b1d2222845b98cb516c6375c2a4864d0136385c8fb4f0980c648142b68e91872244ac64d4d0fa40a0e4468786c1208a2dcc3b78b631bae) (q (ReplayFast.packedGroup 6 0x2d6c3d44131877e16fc2e18681266d03060608b5b265103060988b5b02522d8c1df815f055e08743d4875706da48ac060922909d2097a060c7a915ae212c06080631a720b4c3f6886f16c913a6331865d077e0abc55484e924692aa60f381f90b8e1acc5544b6582be0efc10e875706da2b5c04b8b650c9a2fc4166801f002a02da5f8c6b30ede15246f6845d1bad2d9656b92f70eda06f495b801f016d2aa634c874881830efc0af82af043a07943d980c10f521d5c56b836d24560b2455481bd01852aa612f8aa904112d6e0988129070e495241cd2f70eda1f3c0df86951c0d07a631782ac8263316c7098b631a1207a4098812910722fc441587f50fd2018c2c08dd7154a0dec69c483982622fb2169c37b269e2d6a0f4ce13267604c40948d0903d2067c5b1837b05a62fc45f6882b225e1fd2169c2b5070e0f441ad8839269e37ec2b38e11269e37ec5f88bed10561fd446c837b0eaa15745aa920d05a6025c07a8b6504ca47fc63bc64d0d3e1d8a169c8d906f6157490682d305ba46da5b2cbf117da20ac3fb883b1ace38141608d2c90732fc43f387f318ed07a641c819e826307a462d412d8262002409641e983264ca46848d5503d204a45b2839515ae3a12171c2c1065e0b8a742c0631a72061615281849aab064c6ce41e983d2384a2c0c39515ad07a60948b65072a212c56b81931b3a04f42c084eb1a7607a46aa458180c634e41b88b631bae37ec7028159154a1fc42c047a189d634ec0f487a08b031d542c084b718e637b244fc6a1113d35a60d481ab04150b4e0ac837d0fd22d54906809705a64d6269dc7050e9d328e7a88d9c96cb064c3d4484b8ad2212a589c43d0936123a45fc0fd268d21760de80b104c520e615a83871cc904a60948cb4847b0cbc1998d3a844f0cd46b442238fe622fa094cc5b02522d8a0bbc32f269504a682f812902ee088c05d809b16c9088e14f8d9d00c634e40c2cd67065e328a0bbd05f033e3a1411381290136417c0bb8f2104463b046ce8d6725921b6c0318d39073a0cbc660901d10a620e442e8121030a22ea111cf210136018c6d08d9d044602fc964867f0cfa1bd42e38021002e271c4f280b5065e4072111cd671c260e7479083bf0136018c3aa8d39047a2c4c1978215203a061446482990cea088a742d05f033e05dc1df8e851d8202fc142867f1f0623242064ec1a0be4ca2742d05f02ee089c2b681291b423a1405f92c90cfe19f437a8fa29d0b384c14f809b06fe018c69c8d9d162621543f4816723ee03d435f8b2109ca47fc3a5862709761c7a589c3a3162538560108017016936862b68ec0830b380c0c28045007a055a589cb1311c30cbc6b342238746214c42a88e10fd24bb428e87791ace1ba47024129a0be026c111812901762d96790923a8253088c05d809b20be05dc0cf81e505fe09ac0bd93190f5612bc80c9329027a13ac95c900700b2076c4078811207241fc93981291ffa000c0aa8faf232e103c7f8422382ee417c1138b65033e15b404d806324e234e47908e1503ca088c6d08b85017e4b240d783511d0938563ba93288697082c1a582108447088c80e4da19b420cd470a53178d7e1d2a5b2d05f033e05dc82f8227262e4c645b29328a63302fc142813d11752d967888a5903ca2d9298bc17720be089c3ba932924e3079452a8b65827a2e1495c8351167b1c0c59642e783620b9a111c1e504461ecc5b28e02844707941b082231b0e02d40a98b3ca4df1a4438b505f82ee089c1c5932ca01f156c22e4f3b8c9a4b1279bc5690edd05de0bb8cb484870e2c3b7417782ee090c0cf423d8136056411e4ec18cc21af43b54b2d8ada1e9c3b7865b0cc249c211ecb2d10aa3304991823c9ccb0ec41e842439cca090c5b14e65a62e3422121c0631a72090c6844d0f8c0a171a121c1771cca090c1d58bec8487085c68782430fea19d45f687bf0aea060a732ce13042e05dc5f88d0f0fea31de4158bec82ef05dc65a4b6581022cf6023820896630d441934b218d7e1d422ecc6bf0ed5090e10b8d0f0bb105de0c98c7700c60ae40bb8243164e2c8459e8e65066a0cbc5b28f111661399659e839f042e018c59383791e6e3cec660885310aa207c42482c126ce2cc2121c0631a72090c6844d8f8796334619a832f1a163c446684d0f81361fa4596852125d9090e0bb819318ee090a40ec011019108f604d837f02b24bb40b385210479090e121839f1b39090e05f8675042e026c12192ed0a422cb42ec4243842e1f9c40f8d0e82ef018c69c8193044e2d8c684809b02b20ae463b82172632417c2b6881d048605dc73293232039090e98c8217013605641bc92ed02ce14845968855048608f616c82d324de08f2121d319198236720bbc09b02b20de403187ed0fd2206c42a8243047a19343b593290d7e05dc76080fd05b233046c74ec1a17e3b049914177808a403c0bb505fa632085c04d815906f202ec732901d20be4c8e1bc9364a6330e7c1d68da0903b085c04d837918ee15b43d3876f0c9a090c40e91f323ee1afc9944e2785821fbc7134e078ad21b52596c37f02b21fa440b87a502ce0b5616a823c844f089c70848bf90a63302113c22716c510561d886ff1659089e65a8227082a089c45f822718b6381c6ce83bd00c621cc98c8d0903ca0acc1e8835106a6361c08287b30282) (ReplayFast.packedGroup 6 0x2c3e0b88e1101962a7692384b11f1241da169ce1102e2036406087ab0dfe1bf46b380630db60b4a3d5c38926251bce71781d30bd611ea0b8c17101b20f043799245050a0a0454e8d67248e12c47c481fc8de703640b883c125be2a740de8e110db60612169d2791c0d07f684e8bad210503b6076836c82e30b4c58781bd02e2030415c92370cba1bcc3a7417196ca0b4c03181bd05722a7406080d91ace1d3c103862b0f5616440fe874b048a055c86581710dad1eae1698b650f5505c60ae817116be1d2a5b2ce1101952c3e06c82d30efe49142c885d10f5738440de82b9153a359c70281fd16ca412c82c830715da411a0fec0c10726053c587874f1aba1eac25781fd213a2eb6183906885a706f415c8a9d0182036437a86fb05a60e4c6c78e33246e19741a58c4d0e8a094c0aa8d1d041d0b4e06c86fd153a38446b38e0505a62d960938bec85a706f454e8d670db6018c169434b872615c41a59236953b036437f86d9153a0ef41408325035e0d449b04a9d818206f415c83931c22036436c8a9d0dfe3b8c439806316ca05e4587809704a235743d584af01ba01e48208d090fa60b643f98de917593a16835830520a107be84290830c5e12c2094cf0f03de04a2709c3c302ba1d641cb931e9c2306340604e079ace0b4e6ce8e1106ee0b4a6fdc0c919f903b618d80ec85a7367469c839d05a52076009881c9bdf07446ecc0130022031a6dcc30b168d06160c28d9c9b3f032c6ae4d8f8cc61af43b64d5d895e1eac8414d5781862d1a696c20b0412021c3184d2785b60b648644d1982be1d64915931a9a171cf489e4633876e0e2c31985e10bbe1db2680d32b1acd03b60768cfc85cb0b946ce4cfd8d320b32670c2c119a30e9c8c745858b0a33820b6c37b0aae05b2577c15902b62bba653c6c715a52d9e1c98b0e90570eb44154b3d8b26432a06cc0d918b5295616088be8f430e2c42540d981b24bec668434b84ae05e2172cd39066a383a170c37105c903667098cd100c6036440a80c116ce03643d08cd1069638cc35986bd072e212c91b83c71ace37ec1708f210b02087432e92db1bae3e8c31381e70422021c6dc84b319f90b860318d3906e20e8c17083ca86970abc1d18d67196a3304170c8530fe606349954241872602cc587825f01ea06c417040d98f4203045b38e330d661af41dc815d0eae0e5c915923700c62cf406c8d0b07720794653834b06ce461414a40d99bae19340f2829f055e32d404f818d17da499c3fa87f9102e1f5c12080dd01b206c4251806d264d23860d1924903b91e8666880630f4220540608cd11ea20e8c0318d011a7120564708d388f4333441e380c116ce1e8471986b30d7a48dc52a8d09102a342e32e8fa31d02331240aca55246e193471986bd072e0e8c0318ca7196a2cb46eb809f25ba20543f9882b031a2fb2680c18d06e22fb497483ca8f4348dc71983970ae21d5c0ae82b904a6092c12b817902aa053c5b287a122964b5a5b2c14f16ca1d3a136c26d061d33f625183db23791a5e307869699ef1fd4679c21706f21e92670c679162533460de8d9c967b0e5c5968b3d198b189c3a74ca78c4e07ac108820b0082074a5b3c1bd0f512d960fe8328837b0664060c0c118b502c60de80b0818333dc060819e96c746347924857872a329a41ccf2509d30cbc79c43118042007497f40618782079434086ff064a06bc03041859766018c69c8bed1bda38146b38f2505820cbc093831080c30abc1e0821d03ca1ecc192832906a20b2c0308f0f04b604a60df825e8183018c09480c119ee061442b84e9017e19f4964815f1c5a0f0410e87591a1a0e541b6869916ce20e2274c7590782057c5b180bf0cfa4b2471686f509d2171a5b1d22b072a295a56bc39506d9215e06092c9017e06140948cf710ad13a615784e890af29543af867d055e34343b384e9837e18ac1058213051e054c45d418599ee067c99d8129018233dc0c28d9d072a3d447898f3f1d220d3c2ca8b010f06182436d836f25be359c16981211e0e22ea169c32f10ad09ce2f686d4830b2d8c67b819f1b3e0dd467b80c10252018c1398185198a13a469382a516c906161ba818505a633cc3f4885519a20dd46908ad70ad2342c67e86a5117e141416092531a010b4e152839f030a0dd4690856905a61fb43f487d710aa0f2c1978ce11aae027497c8d5c99c30dd41cf82a50fd221541e583350fda1f5c7888dd9013a34620c2c375030a33cc3f4885519c22b5e7888f3f1ea2363a0c2cf13030909ce99d8d090182367c56b8063054a3cfc1ba8d671a5a214c42a881f0fd24d3c1398dfa95af367c06081291e222b5c7484d9f99ee36726aac5eb0cd122fe1bd88bf269d3526010801d01892d965b28aa49a5f19743318f0c9a430f0c3ac815f245634843e740c9803e006c06443998dfa432a139c567074a16541e1815f0eb202fc964867504e608541b6839926062d1a696c32f0795348632e91629a334be46f74cf798b603040948bf1870e0ad49894b658fda1f5c97c8d2e96b706fc3328262816302c412f4b2786f64d3c67b92cc8183030462d423d872a199c94b904481832d6c060819e844f089c690823d1a31089e593823d044d2c9e6cf83311a912aa616583248d030abc0f283b924690ce63a783390ea113a6593809d1a4d030609480c1072a))) (q (ReplayFast.packedGroup 6 0xd7c30582951f2609bc0438cca91db3c9c7b1875d06d2150c3ad836b0a720d7c2988365035217c421486970b8e3e5c192860b060e0a547c9826f199515ce3ae854306d614e429881a909f617c434b900289f71d743ac84fb1eb615cc26f8f6689f71d742a1875b06d614e429881a911da1a5c2e385f30c163e9c7bc8f810e5e13ea7d3c5cf0ae6187c3978fa6a08f3e642b98f7491db17ac2f790470bf223b47985047a4a246c47cd50458c121a0a820c7590d0d400e8aa8f6b0e5a188a7fed1af09524aba02ec05d008207dc0444fdd8bda3a427d7c8710fe238f2174c2e904b13eae2fc861e9bb71d146ed424d8bf209320dec3a106e20f2c0de88529f1316241d690910cf21fec87d42898eb20a227c1c6390d52180c31a4f7b8722158c8954f5d876e1e0a0dcc5dd03713cfe1c6920f06161a124e1c305138513e627c8ff0899f133c60a48c392d625b41978968917b094471c434788aa00d445e920085b700ec26582db11860d1a354c62b0c521aa46204f098f1e3702354c6a90e8a18a42ef862b1e123d7479f8c310a06316437e8f828d53179431586a9174a314a354c62b182e18a43158c410d521d142f184e70c52177c3158f091eba3cfc6188f7b1f1230941978761237e10640aa8fdc9f1318ac7848c310e8a18a42ef8f5d1f123cfa7bdc62b1e1230c43a286290bbe3d7479f8f7b065e3e246124f7b8bc61d147bd46a98e8a18a42ef85e30c563c247ae8f3f1862314c3548f89184a0cbc7bdd1c308323dea7c4c6ff1f071e3c6324f7b8e8a18a430192431fbd3d76172876b0ac63104629850d18b53d463ca8d409e7f18ac6314f33875615f41484f218f1a3802789c3851a320f421f3c56709c106e60dc83e690c3132c4304f099e1218ac314819d1882316c2838c590dfa1e3463248c391861ab2784c62b0e8a177c7608c629db7158487c85a09d830e2c3b64e918abe47fa17dc38d03760bea727d2ad22fa0602725c2c315a5388e2a88a729c230f0492248058cb62012707c59721fd381e1bd81689bdb0e5c98e4c9b8f2a326a6c7c3951b1d37a61128eda805b00b403c4801904a20025b7d33716dd20fe1bf8e22821f0fbc0878024838f0dfc0b54117838e045a084c109107d367e2bd857d14fd367606b80d51f55366e00c80110169363630985c69ae701241fc4b6588f22d92540ca8107ed35761c8877298fb0a941538c7c9a330d641a782f4803f007c00a80b899b706a466d4d098ae21dca25ec38f1e1101460e38050821f12f40874d018aa2236a66dc1ad04c1328e2a6854b1af531362f58670981f1934019483f898220fa5f5c5e10bca0bd25f2c5e307f52a060278a8097c32f94284850f17c12f965f2850117d5302e4b282a712d92ffe1c892f50ee50b161628365058e49ea5fdc1a90356083a5d9c1a91765043e162810e907f0b1441f4bed99b647225d9c1ab04112eb62f483f496cb17a47994b0f96f22dfc1998b7695530ef43848aa8822f045c0284a8580be01040444a838eb20b0c9114a81871a012402682fa8f571eac6cd850f1b191dee801901c8e1f1c3c3bd4893871e05749158f7b06d91dee605889317fd1c3e3bd870e917f17f4279489385462a1240ac50917291eae28485011b251c3e3878a828ef70a9c1528bfa8e1f0a845404695a69e17668be8ec88697006c008811e837b0eac0de431b8d6a4cc2176c3c31a310b962b485d885a7056407e928b269d03b60af80ed031509ee7198893246d092e2f3866c848315a4421876e83db03f490b934e839b1a9445f41bd8fe605f2094c2c119e501860308c5a81b305040f683288183177c2f3874880c3018c06c875900c2092c65183c1018205747908393043a0db415f8e11037a0a7c69c81290f0649142ba86751b3a34046f6881506e21fd43fc883324ca09045898dd682531d6465183c102ba3c841c9821d06da0a7c188869919fa03c40e68c0f0ef604a2125c061053e092a0dec0d90eb20ef4060815d00c20a7c0de8f210726328c10e836d05961a0433e87b31c5a384413d81bf1f4509ee727825b04bd06f61c483d080c3018c13d8061037a384458741bd80c6030413d80611a1a38cc91b85e701b21d641de815d072e48ac2b881bd05a60794172800d15523c3a172c5e70e1e1c2469686d505da2ada169ce1100c206f413d82e51ae509ee0de824b81821eac06c42278d0a1efa0dec06301820b4c71992370bce0e5c030815d01b21d640de831b044e0f04922863f04f619fc1b686951f45089e0608e33246e179c1cb8e1102ba03643ac82b90b02092c1a586d50d2a0db41de82271b3d0c6e7088061037a036406082d31c6648dc2f386910daa0d2c15c839702ba15c408a81791c1e0bb418d8b0f9b3a2ecc1138d3906e20f2c8fe8d0086370f043ac870f03ca2c3c103815706363d1a587c20f00fa096c0b8434b822a0d2a54ec5ef0da1175e2b58e4a85a7018406081991a1906163a08733210d05c63a085d680c306140b88a9d00c6036416983c1030a49140b88e11051e01843a7862f09623e248d9919522c20c1c6b3406187824914147831100c24d7c165921f0c563c3a0c2c0d90dfe1b6c16983c125be03040b887ab1c220612169c2d300c6036406081711c6648dc58786b30d7a15c41cb86ff0df61d147ae82ed02f2055422582110cba313468e42d385a6) (q (ReplayFast.packedGroup 6 0x39c096805b06be0d9408680a31c6238fc2fc85cf03820004712828d064a394c39783070c36016c72985cf0bf21d6c3ab88a7114a1bac34488c703ba09ac37784ed0de21a3c20b880b1ca20f9471485ef0955078602382511a8d070602d85f90eb61d6495e88a50d1209244178e5305fe23b2051c485021a016c30a821101ce04b40d480a31e3e015c0e0915f0d12229421185f921ee104c7ba41c18eb61d647c081df09fa183c82185c90e3e103c17f81e081471214073812d0b9e106c05183e303821bac4538fab051a3cd20e0c0e7090a028c20d85cf065641fc4568fab03810cae073848501460cac0e043e38836173c2fb861f114e2294375868922be07063ef8f308147106c2e7802f0eba1d6c3ab85ef07c617dc30f88a7114a1bac34488c11706457c26284490dae07040dd86711e52028c7308d471d250f8e2f7841b0b9e1d742a1875b06d614e429881a90b8e1a5c2f9861f115a41fc1f144ab898a0bc436b44858e7e039a1f1cf350657015c13c41df8eba150c1b585390a621a5c7c0404f809e25ba086c5f100b61854073875d0a860dac29c835f0a620d940d4810d1c621a5c1928e530e5e0c1c470860b1c9a14e42f881a90a621d742a1836b0d2e394c3ac84aa821b0434073805b0c2a08442f8875d0a860dac29c853103521a5c2098f290122015c21188e6821b039c02d8615042204b447085390be206a4298875d0a860dac34b80690b9617cc086872f0656186c456842320fe2a4c730919b1d25043647085f31e6a108c0ef90f7115a41fc75a848515263b7c743825101160432195c72f214a457a0fbc423232d039e096805b1c763c6c0fb8f5b11c218147b18069009e06a41f188ad20fe3a7c21184851d8e039c012808b06550f8e47086051ec6108c959432b952639a20fbc75d0eb606a40fb8f630bca343a0fbcf1b035204b402d8e3b00ae07dc7b585ff0836145c5dd41f78eba150c3ad836b0a7214c43ac904309fa183c34b840f0e3e1c542e4862b05fe1c840f08f62825b016c0fb8203025a38ec78d8f6300ae17e41958f6b09a20f8c7ad84f31775145e02b84f3915a41fc13c44d188363d6c1f1c60f11c10cae02d812d1c763c6c02b8eeb03ee080c7b190a710221a2483f88a50656108c2688f69089630fc763432b83ee080c0968f6300b638ec1298f650846172c78d8eeb214e1a244528806814700a42e580a283ff11545c1412d83ee080c0ff851707c63c9c7798057060e17fc8af880f102240e483f885f1ee600bc03b840f0fc20b3c195812d25ca074c7ca85b3114613b4202432b8022012c769832b09e5217e1018f2722be204483f880f20720c1c0968e2f059e1f8639888cc825b080c12882af1cee2a4c2078ea9019601940bd840709da04b21f1c1f703fe145c20983e31e52172c21187e087c7104c39785f70a2e015c8af88110d1241fc45283e3119a0b3c42f82791ee9217e2098e2f04a239ec2118a928fc317dc397861b10be015c3f0485f915a41fc45280ff1dca0c2427790b888271d743ab84128d171d742d2c75909bd145e101805b1c8e38c471590a70d1222944078895060e1cbc2fc861b0b4a2b82209c253265d07fe0fb820306ca0d7c191805b0eb61d640ff8e471c6238ac72985f92412183c34488e10e2e229471f8721166d07fe3ae854306d614e429881a903fe3c9c7728f3500aa183c34b88e10bde3c7c798868b04f107fe02b81ff0be6183c7cb8efb24122044344907f114a108c2094279883609e20ffc0570eba1d6c3ac81a911c2171c2e485ef0a2e217c0ff8b490e3d07fe77d8fa90e7207fa5a4c5f900ae1d6c29c87590a7e13fc38b872103fe187c7778ef90ae715cc453485f8a2e3dcc9618f948d171f142b9c6eb0fbd145e21184191ee5104e549807723623a1c0158fa904a2112c76f43e38b96186a0fbc05b042218140d4805b042217943ae875b0b8d016e02d840f101a054c02d840f0a7214fc20941df8e5a1d0c7b5405b840a07dc100805b1e920f8c3448f631e4e077c0a98ef283bf1d743ac805923be0c145a485f303b61a2c7c9405b87c61a2410081f70eba1d6442f8573114e1bac0a985170bf2077c7758e8d00b6332c77d875d0a860dac29c85310352183c34b88e10bd617bc7778ef51df2174c778842d05f9332e29c853f0db60c1c27f81dd04de2c0c77b41df80b2477c85381df16923d9c7b5826b2089145e0a981f71dca3c6c1b2835f06460f8c2b988ab0fa2231c29c853f0a2e183c79a84ff09de0c240438d508a2f332c3ae875b035223842e38f1f0bde3cc439c85171e6a0c243478ae08a2f1d6c3ac871f09da145a665c75d0eb61d640d485f30bee23842e38f351e3e17bc38f87171e6213b439085178996145a476c60f09fa1c7a42fcf170d123cf490481531dd10f8e1008205114a0f8c7a491551e790f8e452885f03ee15cc1f148e18eba1d6c0d485f10b8d174e2e984cb089e0f7a1f1c20503ee08043ae854306d614e429881a911da3dcc1f18f970d2e17242f781bf1f2a132c87883df006a112473b906f1d510f8e10281f7040223b47b983d31e4e3d8c3ae875b06be1d641b281a90db617fc18383251996171c2e485eb0bde3e447ca87270d1e23847c983e30d1709ac34543e39e4e0c1c2ff805f03ba203c44a83e30de12386137863d11c1332e793830706d2) (ReplayFast.packedGroup 6 0x3c9c2fe826f11c5097612e84130d163de2209c25d000a104c19b868b1c99093602b824c88270974345805b00021d743ad81a9082617bc95a85c71db217cc82944139ece15cc7d243218e6e134212ec005006a172c02d85f504ba0cdc2098f411c6e00bc26f861d0dd622b483f854510a2465c1908f528827001419b85f5006a104c26f86eb0c9e00d42e5805b0352194430e88a5115a1a2483f86571efa17bc28b81df22be3c7a32bc5cb00b607fc02d802f190a1124428919706423a0c0f08eb2864300040d485ef256a0c82328c0011eb63da442892b51d8d193e00280350bea0cdc20984df0dd6000432787df1eb5193e34f86150eae1ce43b0875118cd137e2fa85cb00b630a2209c0350b96016c71d92891c7e00d42e5864d00b600043758c9903fe38841288ecd0da617bc1678e510e86132c3db86ac87c71bac39b88a71cbd0cde00081f884bb00043ac8c650eae000414f835706be097463143218a2e3af212ec78f07a230c20e4cbc3110900d602d80010eba1d6c0d4810d03923dcc7c88c030bd6104c73b85170b8e3d2401a8f270be6182c7c9826f04ba07e4723425d81a2015c5e341c98eba1d6426f80010392104c7ba8f990bea07e4724802f1eea016c000825d1f364ad423d8ed50e42202a12ed0f1247e0f8a0fcc42d150907260e4805b00020da41af81a91eea3de47a085eb0a2e077c78f829500f609bc4688c0d00ae10b471f41c980b606a40e490470bd6145c27d41c9914e1bac02d800103923e646018e7f006a214487883368393229c37585cf00b600042fa8c41085a07242f586f104ba11240178b828393000472488510a8a07e2002c75d0eae0714393866904523dbc0868f850b9e0f4c02d80010eba150c1b585390a6206a43978f8d0e6e00147c5863d0bea397c45388a51162195c4bc92030d1e1a847c78c1703921a5a002c66903521d6c3ae860b0b8e07240868f850e5e3e3439b8f6f00b6000431188a7115a1bac83f91571d9e00142fc85f71e463e3c1908ef10ca2055472140059f1a3dbc3758f850b9e0f4c29887570a7e138487884cb000a0f7c62b8c150c9e227a397c10d1f0a3dbc000875d0a861d6c1b585390a6206a42f792b50d2e171c76785f31f1e3d7c397880a8cd33dbc0868f850b9e071402d81a90cd239cc3e58f8703fe1bac45387c11f1a17bc28b8e6b1e451f2e3ae875718991f067b784550ec21a7c7b785310eae14fc27084cb1ba119a60e28001008e073c369835706ca19a40ec46598cb207fa338cf270e7e3c6a129c75d0eae17ac12986708e57113c62447279aaa3e1a378c75d0eae3552377c0011f36300c7414669822602ea0ffc03503fd187e000844f08a2185e76a8c031cb513ce33c8c6488f717bc23d44ab9c8a02ea23dc0010eb61d5c95a930b0d9d0cde7d292b51db107e676a92b51f3507d66d786791b81071600085430a6211f4601847a80e314c429f8ca880b7103c000805b150a01c202dc423021a016c7b98539035214c43ae854306d617c434b8f970a2e3c9c0009285059e1f847b1407b8e5e3d6a038c05b021a103c0008e471c7e4a148d780710b9a185c72886c718c101c60d4805b1c7e17c428b8e310a7214c43ae854306d61a5c7298001250a0b3c207810d1c8e10747218071116a11bc71d872f060e0cda038c8e10c16393444e8449000238e41148c6d2396392202dc4170002043420c8e47081e2a12000c00100b6103c86f405b8c3e016c00081f503f20d9429f81a900d6145c2f781bf038a01c4255807b1e92034473b86691d5101ee27980d10dde15cc03d46ef86ca14fc7418eb30cd3380c045816f24d1194602a827889e73cf47a98ee90e7201542798622895712ac7a480d11cee466c75444ab805e12ac06886510ae639a48cd8e9e8ca33a0c8cd8eb28ae71ce42b9862289573cf47a987390ca101c600081f900b606a428b85ef00e2187a03dcf691dd6015425587370c4501c603d802f1f2a01c4878407b805e01ec7b487370ca349ac878407ba55201ea30fc61f00b600040fa81f903523d6c7b98f4100d6145c2f781bf038a3df439c8623115a41fc03d83650a7e03447368ea31c06022c0b78025107a03ca30fc001035217c428b461b892a184c03587ca8b6300bc92e45178eba1d6c6c644d18e863da202dc00103ea07e402d875d0eb606a4723861311c2171c2e485ef037e071471d8e510e72188c455846f114e1bac71f806b0c2614c429f84e1099643c41ef80350892388428b84d11c99145e71b8e3b06ae0d7c62183d1215a0f246c944d19c6e19d4268911d0f8113461b4835f1a8e0a6212ec75d0eae4cbc334825d0892388401a8c84895700bc45388ad0dd641fc6428075089203447348d471d3d12163ad87590c221c521f1c737166d0cae39b8f7c8493173c20d88c083bb108c31141c18f26338a096c26b20823de2073c61d1af22212000c12d021a00043a7853901ce06a4298875d0a860dac34b40e78bde42b48214001821a070400080e7025a1d743ad8759035207744708f7307a6171c2e485eb0bde06fc7c88f95049213f438a42499e4e068c1af875706ca0c947cb85ff060e457c393868f177a35c464586510b6107763078001021a3c9c073835f06ca0c947cb83070e5635aa086c1a902190706000805b0352391c086c5e501471d743ad8d0e8003)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x97610b8f7084a745f49a7424d876e4b7a0ffce03205907c61cb817883c315b48a741df85860ef465741cf85820cc437141cb8daa38ca0e4c3b1064507160dd82f883732c4c41887e6834f1b1c75c41a5877a497a0a4c7f118e504ce158924c825b158c85e410d8dae1d42081c3b3177104062b180f38b16168203ac03b037101ce22a827c80b706940d387a4808f027468b40418b6616ec3364031976625b2004c58d096100162b18242800306a400080050be24a1447082cf0082011c03a8f5f00121314309875d0a860dac29c85311e462e7c34b8e43119a3e3a004c047008200240868f848013011c020800511c200243058f8a801301040238f5f000201d40029285059e016c0048f450c4622ac2378ac280130104023800101e64ad47678075000a4a141678e390452016c45e8a751ce63e1c01885cb1cbe229c45688b1118a41fc8e581010206027400480e500e63bc40a98e4281e7011c0208f5f000a23842f9805b1f1a46c40208047000a23840009285059e01d47c685cd114e3264357868f0c1e3e3a073ce0100f737fc3c78d9080eb0104023800511c23d7c39887431f1e180c7c240478002001494285f10eb61d5c03a92b500f61c8436780f3008e039a079c00500f610c4073407b800a1094079807500020014942805b0eae1d648d786c700f503ce000805b000a4a1403a92b51ffa1b1c0798425113903ce25480471b7a039e3a0873d1ec501ee6dd8dc50f1a370a03ac00500ea10948d7407580020014942835706ca2b4a038cc650f1a318a023c0710c71010624a85390a6216840008c5b006b313c2508a8e800b0104086803500da186c0024041808e043401a800500b6010403a85cb00f63d0478f8057049a234c096407b800a011c02d8035021a010403a85b10dd6229c27d40759ee63d24793802f0baa113c06b81c917050106023810d006a001402d80411ee63c9c01785d5089e015c5c188690f9a01d40868035000a12540e280d31d52078473b4041808e001424a81c500f601042298e6d03c23a8a03dc05b006a011c00285b10dd6229c735810d0ce2188a023c10d006a001424a81c500b6010403d8f751f2200bc22885cf1cf603cc79480470bf2035c07340f380f603cc7cc800111d23ab2079c07b1eea04347c88035035217d40798f290a2e17bc2a28f9a81e701ec00280411eea114473d810d1f22173c01a8495038a016c02b88d3008f3ab40f08f4c808300d4036810d000a125421c8005092a071402d8001187100d60868005092a071401a8041008e1bc47244047808e01ec3ae85a51f3101ee0028495038a1bc2023c005092a071402d80010352011c7ba8c030bd6094c3e58e6d0a2e077c7a082291e3e01ec06a826f1195011e2fa800500b600042e780470c32229c3758aeb10a203cc37792b50c2d03ce02d85f5000a173c0238619114e1bac8ab84cb07be055430f4047800a12540e2872108f61cdc3788f9a808300d40028495038a00043ae83690eb60d7c0d48f911ee6300c2f582531cee145c2e38f4908a23c9c30580d51f260a541378aa6806b001402d875d0eb606a401a8041008e3dcc7c9860b0b8e17bc7ca85d310ca1b840a981551de63b4c7b182dd2351011e0238f7903521d6c3ae860b0b8e17bc7be805b000214c429f84e101e63c7c7ad906d1dde05447ad835706ca3b2c0ec82dd099d03ce00088e91d45011e0d480470a2e17bc00080f31f4a23a475940f38352011c28b85ef0a7e14c42708005089e12540e284cb00023112023c05b008e3cb40a98ef720da3d9a023c005089e06a43ad875d0c16171c2f78005092a071400085390a6214fc27085a10ea23114623850f189501060208004806b001401a80419c7e113c24a81c50002312201ac005092a071400081a9008200d4395805f06ca14fc0238ea301163364012810702a603ca023c29f0c9a0da41ab82651cda114c11b8ca4806b00d42e580050c7a12540e2805b026617bc02381491efa0cac72f88a711623a8c0f08e6d08a61d8432a414980b604cc2f780350bea0524453832121ed052602d80050292113c2e58041092a0714000836511621bac8e58aeb04523a0c25581ca82930f8c2e940478a6214fc7a08f53089e011a099c0350082001433a8495038a00041af87590352145c0e7813304a23d0491a844f1bc233d433c8dc68267010400081cf0452172c002805b035204cc0ef8e6d00f6114c72f8313239504ce0208001039e08a429c81a90a621d742a1836b0d2e17d42e5800500b6113c8e588b71162219c4538aeb21ee1cb474340358082001431e805b00023dcc2ea844f006a3d2409981cf1d9a08a432c8e76826717bc7ca80051ee6113c24a81c50a621d5c29f84e109961d846e840359ee6001424a81c50a6214fc01a85ef1f2a011e27084cb1b9d00d602d8005092a07146d6829f0cea00041af81a90a2e3a94793923504de33d2002c00504ba00d408683371c8d00d6023825d021a3dcc0028035005e1754086805b000204cc7938057232e4b0c3e28f950dd617bc95a81ff0cf63b347ff4133821a00043da827f1d51011e086825d0d163e4c7b9802f000a00d42ea805b00020da41af81a91e920d1c73b804708261ed430990e900d6145c14c8b6f081a0bfc2f7825b01c613b40a48f9502f63bcc02a813303e21f7a209cf491f26) (ReplayFast.packedGroup 6 0x28ba14ec19d032a23ec4908017003a0084063829d0b0202dc4f9809d1fe90a7647d8921002e008405a898b01363fd20c0c9c9035606a40c0829d069e212c4a6819d128e0cbc4a2893d09d625442818949064b021c920429d833a139c4a3832f128a24f40d781ab064a0c8c0a981ab0352083c14e874523b5139e30f819d128a0cbc4a341819392060430f819d09cd06060ce88cb13921d5c00b8023035200840c088c123b616041ca86bf016e48ac08f8a01065e234446688e1013a24c2470c1ab035e2764515832311a7048499248cd9cae0b6472e48c18302067446088d311c224844c5837b119923864698371065e262448f88cd8136233446ec7e70fe6499a466c017119a059c07a820c91a7282c19789f09183005c0c0819d035606bc1918325029e054c106829d002e008405a82bd11a623044b68965114625d415380fd1ff5234e2b185c30b7e16e400e80210c6a496c3b580c70cda12a4068429d803a0084063829c830306740d58017035e23ec488832f0742162447c83230242053c0c0820d11a10a762e185bf035606b45d9829d0571232e4e48563119616842ba89c9069e212c1cd88d10305232e1a7884b0b8a008c46584c30ac61f3c1ae87570b8600842ce854708c6111a468c7f50fd2290c9a7893091970d3c42581ab033a13ac46687e70fe6232a466c8cd065e247c9a789de919b24849a789fa919706ac275819d0736232c1978f2513ed232e79289da89d7051427544e785220cbc500420d8ac60b9435f84e70ea213941069150918306ac0d4820f122d0e662c88398917b06ac0d488bd05b23b841828efc917b3aec1828eb6916f05743ab8397245522d62df801d081122c63ca878f14ad22961a783229147259404d8916913f24d404d899a910b0cbc67048698a5e192a433cf0d0019217e386872690830cbc52a483d8d9a2102417cac1093b129c24e8ac881a34a4c6ce8fbb01a23fda14cc4a11959029614c80a50525209634f864d11bd20862508bd89017082c4b248098032004405b4805834e22745d247e18abe0fa446e853d09c51b863a9855510991ab66a5879b0f32359c1488d6a837306e4552451d8afe127c248429181d62ccc6a583750a3a35942c68bb50b060e8455c86e10fea1fe43fb86ad0fd2499492c8d6108e2157c6ac85a1092a12a46af8d5322e6147c293849102d219d407a92d30efe334c36d82a509e20a440908b188d5b14746b28ab901d62ccc2c687f50fd211c46ac85610b4212a42818d528a3b163437e8f5d25924b7c1e0839b06ba0d3c3938ab90e961d3c30086850a3a157c7a1451d81d62ccc6b085570c0217846a58bb506ea334c6af88af0d0a42445b1851d0b8219143fa8d590fd215843d3816b02d2168436b809701ea12a435681c28fb3279c32792f50fb235aa377c225100903ae6af86ef0336359c0cc8d4b01d6128455c46ef8336359c0cc8d4b012e1f845da83a10dde2ae46af88079e4a12848e946ef8336359c0cc8d4b0f2a1e6c6b78d6d15720a941538cd319120f0437747e18336359c0cc8d4b13ce1e543cd8d6f1bda35b23ecc3351a351f2e37d867f1c211f16090817c8f8317843ec47b78c7a1e0a0a3c4c1028e13fa3dac70d0e0e171a28ecd4b054a322410b8bb5073e0dcc599809b0a3a067c6af909125a21fd43fc8d6f0fd21f5c75580dd1ada1254096451d904220943f487fb02d614740c147398afa218a397c09b17de4bba370cf251abd03ae3978c890f2a35bc4f3879b1ada37b45da83970f3a35ac4258d611c661acc91b85e70ae21d5c0ae817901d6356459686fb0a02359439386750cfe0c4c66940eb9ac21124370866d0c7e19043bf85470dfa03aa397c7951ade279c3cd8d6d1bda2ed41cb879d1ad6212c6b092371c66179c32e85810ece356421e86e115451cae36390ac8e4f16443bf424b8ae248dc719864f04951b863938bb50b1e164c3708d668e4f357c21e85530aea056c3938d670b1a162c6b78d650eaa1cba393c7271ade164437047279abe126421e85530a561cac393886d098e1e343ca84571ada3cec6a5472b8eaa056c21e85530aea1caa397c4b70e572134393c7f524cd1c6e2b1858b0b420b9435f8e911f42013463f46f187221dba377c39513ce1b4c6b3879d1ad6212c96f8d610dc314046b246d38b1a158c3c1863d16011abe85090908d5b46bc2414697986231943c78c628cf7180c34c85c68ce30c24182916a8cd3443c18390ee8cb301844814657810601fc01246558ede14ac299878324561d9a13cc5cf00ae09e46bc8faa8ca3316c618879b18c5193e1ca88571b1e1f3c32e85c68c7b182440487ce8c3f1bfc70f461d8c02418230dc065080d185e31f860b0b8d17ce37f874e8b9b1c6c5418714809301245b283fd0bda1dca2d8c4090b76111a100c5910dfa1dfa0fcc20103f107d60fa8cee8b4b16cc38a4573876e4cd22a2c36106a60bca2a1c6a90c6914fe33785e908f914e65548f0e8a6316343bf4517877a2c0227dc5950f7d104e1db841289c347ac8c8826f2375137e0ad8755075e324a268c3b72489133e1ab83690002097a255c6c11e2511ee1bf823702d5104e1c583d087c7474c0c141038562040a1efc3950f9d0dae1e192de86cb4a641914347877a1bfc5988e64866f424421e849921410cae1d582908643000494743138542)) (q (ReplayFast.packedGroup 6 0x29ba003c9b5132e0a845004005835e06a4003834f000a0bcc0948033000e0ecc1194033800e00140a8834f035e06a417a82f3029e1b0405e83b703560b5c3a28d69130225fc0ce803282a3001c1db8a630b8a001c1db83b10b7e1c5c05e8005069e06ac0d781a905e608ac11b8bb302a20b5e16b83890cd244021c4c30d0ce2457216bd19f0ce2443a11bc1ab12fa1b7c8cf8671029e443a115c007076608ac119c96712ca0a8c478422b976600140d48007069e06bc95340bd817a001a094c155176502f61d889e6800b001c1d889e7017a1d7c002800707660ec41db85c30b7e16e42e2868302521c5c3688a63136a06ac27086df14b504a605e8007076e298c0638232817b001c1da80bd0766250449f8943042e0de41d8894507360b041db89610eaa23bc0ce819912aa24540ac87ef25dd02f600383b307620edc1da81ab003a06a401080bd13a6268c4f889bf13022ecc06289110546416c8319073060a412416c8151207502f600383b3003a00841da80c502b60ec41cd822b025206740cc82d7017a20ac16087550fea33cc352412982b608ac00383b3003a00841da80c50762005c0cc80b505ae04a44c488f9046e247a16bc017004202d44c288f7123a08de151930882531d540ad82c10712001c1d8839b025233cc3d082368457001c1d980210eaa0ec41cd8017004606a44c189bb134e26a447a837905820b5c3d081991362047c48d80b51956026c07e822a85af0ecc4dc8791033a26ca094c9ef133e04a44e840bd93d61e444f24005800e0ecc1d883b7076a0e6c05e8005133e29bc4e8895d13de19ac4dd4005800a001c1d983b1076e0e6c3a982d702b61a8c4e989a313e226fc1be821705821e943fa87388d471e3400242d7800a001c1db83b50f1a2582002c0bd000a031c00383b307620edc1da839b132a29644aa89e51366271c52b821705820df40ad875510921f9c16b8199125d0b5e7558902817b0014063869f000e0ecc1d883b7076a0e6c1a787a10ede38cc2b680bd132a29644f289b3138e24bc5778a4114421d54160821706f21fbc5bd40bd8d3e001471980170042001c1a7876f0ada02f401187a1023e0ecc1d883b7076a0e6c11b82d713a627c44b089bf145624e452583790582056c10b8b7b014203f43f38e5910910b5e0118017023e15ec16b8943134e271418188f685af1d541bc82d7129625344a28941122a2dec160821726190b5e1bc875502b60b5c49689b113be287c10b8e2685af056c1bc875503521a8c4d489d9123e085c5bd80a101fa1f9c16b8ff88d47056c1bc875503520b04335891b135e4d3c07e80a104571f9c7fc822b1ff508de00383b3076e0ed44d18985127e260c4c98919269e1f9c3f9882a800b1a7c00383b70d46001411b89a30d4b266c3c88994846f1a8c00383b707620ecc1da839b046e2734535895b13d626e4335c75502b60b0467983898fea20aa11bc69f000a0edc1a782370ede15a43c889d30d4a292a11bc69f138e1a9479b8a408467170c2df85b90b8a1e347d140338f1a25da003c00706ae0f42003c017035a00740d7802104660e2c45b836d0066001c32687a7017908ce1198996846b06ac0d4880a846719ac1c483850466385411a80c7114635a431788b4846b16e42e281a90da2238411b88e3046a1cd480648e38c9a06a439a9332846f06a411d8237226e1cd63b0873514cd2386470823b046e450a470d013046a408a451c389122e25fc4bb855d11e24bb43f387f3032624f42be88630622259a335c1ad035e23841b64233920e00cc91588a304662ecc4b282a312ce064c188423392f6228c1c48017004202d41c281ab035e06a4335815302aa0d941199011203640ac80488e3200108ce0d581a9132e08cc04d9133229243ac182891e8cd7170c2dc866a9147170c2dc866b0712005c01080b5070a408445181a9035608248cc9165227e06bc0aa815306ca431488488e385b2270a470c017003a00840ae80b5000d23460d681af070e336c607836c8d47272452d86a314bd2336333839519b5232e1da838b245520e64b480fd122d1ac62648a5e89cf170c2df878309ce1dfa191c2a7132d0a460d581af140e24844a392ad0fce1fcc4fb8f2526420e6c19189d4818f06740638a5f05222804483883902f60a7c15289b50d62132241cc19512ad0a464e4819512ae28041d0837d0992187c1488839146923063748cd0839306ac0d781c88d630f04188455385822c9a0dec2a50379139e1e0868489931e3c531429d8abe1682063c19b018d088e48c809f1249083625485a0818f06544ab80c7120d060600b8021016a160435840c7803a00840ca80c71392060414e83a106e2005c2648581016a083427389291232088c792420d803a00840ca80c70742170c2df85b90356005c0d685c5035e212c172820d262e0d3c0a783230e361c7c2c68b010d0a029414f83cb10a61fcc7928a3489cf005c011811f1fea40f404d80fd1325132600e8021032a031c4e48181053a005c01180b71196047c51183a106e2056c466855309ce24a42c38f25087a3a74264903c89cf0e841b888c109ce2d8c660898e919b24b45b18a2e9197170c2dc884b05ca0e5433648c18742214c42a87f30fd23c942388a1a89cf0e841b881ad0352476c1ca825f0d7e0a7c1e5885310aa1fcc3f48f25269e) (q (ReplayFast.packedGroup 6 0x60008d9481e7157c07941af835e19ea0a3c593028d17ee1c392c08b8b0ec445c45b98abe3e82274c5e11bb50c461ad831089cf03ac59944e18cbe3c0a259c42d1f950b4e0008f0083af0dfc16941a38346075a180c3a5060104ee1d2813a894f216c40043898afe469219fc33f10890b8e1ce82e286c72eb454042c586c60b12168c33f05a10da62bf917286cf0e0473e4323872a3482188c36906cd0b862c880cd0dde1ed2150c5910f6a1e0a119c79118c9089e2c8822387160edc0fe420785961a720fec7b70f7d07c615184c8839704545b341c9974a38e40d341b5835a06bc3ac83b706d9061e3ab8ad683030f041b641778d6228020b9c3a109d23b22018c32f05820b82011c2a10eae005c00e8023072a00c445b922b02be17ec468829f06460ad41588581036a13844b8893d122e02f604e84c8806300c41e6866b03320602018c4e700460e5415081310b0200c41db83c10cb2138405e80971402255c4da80c5854a132205ec0230b020e5409882a100620edc0cf865909c238cc1e080c50b7206b42e281a904be00cc15d8155022a044c5fd86d50c5e1d1425981ab03fa05da018c0230b020e5409882a10eae005c00e88b72456067c0c0803f096a196405e8971127a245c15884e1013a13240da40238542005c0108023012e02d40b988b70736061c01881cb000e07c409881c883e3005c0108023016a22dc0c384e68397005c0108023016a22dc0c382b9002e008401180b5116e061c15083c1046601820e4c977127a201c4b94187879a0012062c01d0042061c06240238542196401184a1146900c614f80071815008e4cb81c9004600c41df88b71261008e01880230b8616fc34280bf046507260e482a71a0107260118a0082530a8c68040318542008c0cf80330226055445b80610252001c018817784660ef4075403185fe08cc1e0803111863524188896682530a8403088b705720f0411940238cd6008c042c2b312f5008e334866b079a22dc3ab838b245604a414f83230b7206ac00b82b7004605540a98207010e072c0e4808502ee1c843d083fb16ea12540f88223117a2614680891c84473c647628f61207e3d620f8c91f013626220bbcd4902e2227a042cd491ca9008e33582b70cd235241c587a70a7615b43b785c30b7e021433b8bfb08d6008c317822714b61e4453140238b7e16e400b8023035218c43d086c1023e3a3c7508e891d36106437241298eae170c2dc812902ee0e2c1e6922b0a6619b4962417783e2139c098839704460e44253832302520a7c0bb84e101b907c625381f10542067c1c48bfa89cf0c8c119c2331401129e15e81288713170c5ac923686470a8432c41f182aa07c4094806d053e0a840e58033044605dc07083231442129c0438a0e864712942518087142105de11182a10faa1fa41918177138e2614977891c86472884492898d0aa2071a0bbc7d710b21f543f482a1046a24640bb8323125d05de0d581af033e24845c28177123d0c8e1c5866924aa245448d83038afa0c0a11ac37b154907c6094806d053e0a840aa81cb0066245c4bb897112d215441bd84a5071104a6003812902aa072c0028c0b035225944b88969013e402c7fd82d92039072e0d781a922e904a6003800518160a8400b80230352072c2b88569033e25944ba823507221da408f88390251072e003800518160a840e581f112ee25944b88917094a340211ac1310645072e0e58234864725dc4b68795130108d60038005181606ac0a7896b12ca25c404f877a8397001415081ab035e072c5c2819e8397001c15081ab116e0ee41dd8d4901a2044c08a814f092a0ca40e582350e8a38ca11ac0050e1e08d44bb893d12ce25c404f84c8839716e42e281ca86230a9483942a183360a840ce8a0084470c8c11142a185420c4454c867109ce163415092d306220a141e0893106ea060405e8757032a296c4ab8997146a0e8404d8f250ff6216c72a83cb24560cd41c889c8862319c427382a10782065418842a1832a0f1c15085810572001c4bd42a1878e0a846a4867112620dd42738181017a158c3ab85c30b7e06b40d78a5b144611c404e8e551fe61fa415c8855072a0f2c3b7836d06660ef43ec4683a3ca11c2338cf7b018d02f60d681a9053e19ac05e839504bd19ae0d681a90716097c002466982be1d5c46544e794c61e4c52d44e1894a288a264d1d30e710ed60d781a9071a0bca0a6c151029a1ac42c586fd09cd0e2619188a902d50c8e04d809d131905360a6815085430e841cf819512810536358858d1262297c0ca80c70046007493b814d05420e34191815701ea4ab43f387f313ce255c9908a3486470f1c05e806d120e4c3c4cb42a1835206bc17980f5255a1f9c3f989e712ae3b24527422f82b2214c42a88490fd208bc0e3423985420f2a098c15f026108de1cf883e84671e54531422b8136059a0a8ca5f0f32296a098c759078648aa094d0af1ff608ec86240078b7e16e40d581a9000e34b2019c57103e1001e6b48bb3000a05540a980bd000e00cc37e8238800f001c3a28005006602f65008323120d00ce0d5832905ae279a003c0050b8616fc0d585c5035e06a417c874b018e00cc719819f170a04c438f80070d0613b44e480bd233a44dc16f90be817b349c0d581a9225243848a088bf215d00ce50088b10992) (ReplayFast.packedGroup 6 0x27fa023ca61008e0ff43cd890487fb1e6c1fe48b587aa15e424448b18afa44ec39c48a987862322451c3d50af2122a44fc1990f36280a421c3a1147612844214621808e1882449c2a7026121de501879d14b919de487878d122517a62508a36844715a411143fd808e0182024c3970ae20124019804d0a820ff42f486768c430184482434987ae0f54376858706921882023c047033a280a409c30d1025216e4ac885b146d219e956855d23f5216e1d786ec90b3064c4b14801a52218c2023c047142a06544ac8801146d213633a86db0a6121262c590ca9003200448441a9835200741f984e29003127c4004847880a101c2d9801107f121161fc85b89087257c3768a3a9073258c51e880187421bb23ecc3f707ea004459a47878db63342388c35d06aa196230cc3c10cb1011e0ca804712b116be2b185a08aab0b0c388404782b615542d78047100220e424a84a90c3200944fa89f90b0e1e1c4d686ed07820d2432c87d9072e248a41cc5550b5e011c0968846900323f40128912808f155430c812d092a12a402347b7872e1962023c3a10dda287448087b707a60f54238855b008d1bb61ea85871356060a30cca650b5f1bb42c483d50c32125425485af143918663768589075e1d540ad86191002287479287f50ed2066c2ab89269003186448485550b121d540ad83d707aa160440087b71322155c8fd8caa900318640cd8589075e1d540ad8f250fea1da42ab89328c33155430c85810ac616842c585370a6a066c52283e9267a21dc0aa8d9b25e11f661eb83d50ab6213c3f3847114051ede0cd892a8ddb112430cc58907aa210c51b85af891621ec3fe92668b5b413c22c45a78b121de22aac8390aaa066c2d385ad0b1a1d4c0ad83d707aa16bc42687f507423c9451b45af8a9215742ac85a10952249a2d6c8390b4e066c2aa83a10f1e1d4c0ad83d707aa24ec2ae884d0fea3c9451e45a78b0e162451e85830b12161c2aa840f0b2e16bc1e985ad0b4e1edc3908519110e223446388ad0dda28cc96f86fd0ba2424c2138619213d1ede3cc8a388aab1f642aa875302b60f5c1ea819d0f6e23f44008a0d0b1a211442787e7256208344fa48458b0e27e2400c15b07ae0f541d785890dc21fd479289f88fb31f640ce89fc8fb3157c42287d9100216842c68847833a2832422c3af0b121d4c0ad83d707aa06744fc88450f6d20062548800908b157489d8f2490032004421ca37144a126c48448019002280a41cca3b02b60f5c1ea8587107216345388755075e066c0ce859d121e24dc5048f2506ea1fd45b187e9109a28a42ab86a3149120e60cd819d121e24dc50483a106ea2d8c514820d8ac20832415c3a110170dd45b14801833220042ae8559124d20063a9815b07ae0f5429488910fe249944008a1d12024ac4495480187aa122a3ecc587033a27e2310c62111211ede0cd819d12451ed61de86588f0f161c1ea8495091621ec3fe90908ef70e14611428787221b04143418b8186062a3b8c1bb1e951da61ea83d710991d9e32d80208e3b158c3b387cf0ed60d3c1c885ed0e3a4b1a3b3c46b17591cd62bd857d17cd1c962ad88da8e2f3e7c5aa41fd876e0e2c2b681fc8e1f4a1436391ae863b0d6491642df85be0c72372c68f0e4a2b8218ece17036d0016002831c83fb00140fe4223800a088a113c005044d0a8600282a085c3001417046df800a219a32bc0050cad185e00286168da700143da463d800a18f2327c0050c9d092e002824a8cb300143694539800a14e2051c0050145043e002810e8b8f00145ff45c3800a355a120c00504810c6e002831a8b7f00146974135800a04d21e7c00516590f360028f0e876b00149aa40c3800a030a148c0051e1906d60028766835b001474041ab800a211a0d4c005171905de00292f482e7001490e40c7800a431a05bc005108500960028770804700143c34021800a171a00ec0050049005e02c9134800f448c3b7400580460014063870e800b031c00e897b000e005c0108005070e066405b88cd26261b92063c023018d05462c5840c818f16fc00e897b000e06ac0d480c725c60ed2002c01d035a06a45738004829b0e4436a413186e205ca042c0a121fa38f200ec02314be00740988085140100763cd865902ee067409883c10eb2008c00b81ad003a00840a880c71126053450041778cb2008c2e1413182ee04c40ce8658826304c401183ce82ef05dc098c1b50e2e0f340118151018e0e341da813101ea053c36f819b05211c5e0da80230e1f196452f879b14011b961e7865882ef008c0bb45c3833a05da2dfc19d02a3054450043cf8b86297a1e6c02314be0f3c1e685bf00c2170e3c68a628b7f067415c43cf857206d61e781b50a761efc2e185bf0d091b7e0cd814c879b008c48688f311ea1d4c1c083cd11f61e6c3cc878f1206242c48886e50c3e23bc47f88f902b643b484843cd91ea23cc10b8023121a0a7c1e683cf0dbe24440da81310a7623bc58086751ee223fa36fc78d0dbd1b960c8814c8047008c48346df833a240a358c3bf030d1a962b5819e863b0e2c5964317863a0c5c1b6400180d60002351c5370a6a21dc65b933c8d3b1aa49a8467b82ba164425c8b9b0bad19de1cb8d088ce317842ef876a8cd700bc20c91928cd30394184812e85c70dc41714129894204a22e9c4110ba5)))) (q (q (ReplayFast.packedGroup 6 0x65424a84dd0fea1fcc46d86ed0fd2214c659809702d20f2c62c80f5065e0c0469b8215071a06ec5d2826705e6118c16241238c3e35943108d0306ee375495887ed0fd2206c42a8367079632cc1978d3718b206ec5d28df9024606545f4412398b24ac43f5887d0fce1fcc04e855d149a1d4c431817d02761bb493a85230242048c0928219094601b40ab80471b6e03d41ee90ad0d3e134a44fc19b0eb71d6c43fc06115a118861cf86208eb71e6c43f875b15a2018456885fb033232cc5b0809b170e1bb2448d2870fe921fe3ad819310fe124c702487f95a206640308b6110ce21de5f88c5890cf2fa42be8d031966218c42dd17d25dd1d6e2cc8d9688eb126c33d42e98eb611d2025c3c10eb2087476e82af16ce02cc1c9815d05d2099c2db8dcd00960742174c15d072602cc5b3836d05d2099a244c3a1091113766f58f2517d10bee1c682fb05760992023c04709b9068e02381a2801f011c00748598f1e3832421c7991c1120e61a88d868f77193422e47698b0e06e21b3c2a3042e0d9a3afc561095242f2376d1ef16a919ee8e992668cef183c7974621873a333a2dfc2a5073e085c73c8cc08b331e6c6cc453f85621eea27dcdcd0b99124e3c68e0c89130e745d844778c9a0212136c7f50fee1e9441d826c88af0e5432c44458af6126421e90910cf242821f6c6090eae1e145a38f3f16e60b0c9a043d787da4bc21eac60f0a7d0f4e2c8834f06aa2c0498182a08693164425c85690eae1dac3e786c9069e0d5415093011601043e2f683f4808f19dc1eb80470326115a023c95908ae0edc023867507a6043c150867d146e0f544db410f94a21424310404787a6115c02383d7076e13ec26882a10dbe1b6c4ac8a51069227a2023c75f08ae011c1eb87bf09a214ac2c89341258a16fc326865b0c42043c5128a371cce26621ebca65008e22f431043d58c4215e41ea844487a7115c2d985b507a61d7c1c5824087a718841e9850f14890f4e310859b0b6a16cc22b8047021e15441e983d507ae0e2c1208a4708ee3b0432686630cc226743768a2688ef043c31085510d3e05dc24989ce87af18842cd85990b6a16cc22b8047021e15440ac83d707aa29a423b87530f1a19ec4488a6d01ea499424486750f7e134429a852b0b22230c27180c709c91d7e31086770f2e298233bc04714b911de51d80470c421e5c51c4457808e21dc31043ef8ad202dc3b5404788ee011c1f7867714e21d4c08786210aa205641eb83d512261d7c4d28eab08ae1f9a3afc10f0c4215440ac83d707aa064c2fd89631162270233bc3ef0c4211dc023810f07ae0f543c692fd0ebe1fd43f8867725de26840c985fb12be1ce44de445788ae213a1f7c47707de1fc4532875f821e18842a8815907ae0f543aa857b0a510fbe02387a1148a11dc1f78a6488af15f442c43ef821e4d3c310855102b20f4c1eb83d50eaa15ec427886b13962dcc8a7864d0ada289422b84a51211011e23b80470c420fbc50646ed9f5e115a29fc40d051a019445d447788ee011c501824d14a214fc36d8349032625621a4c6210aee0f5c1a4453f8c42011c501824d14a215dc23b83d5259213444ac86751d9228dc2cd90a088ef011c08786210aa205641eb83d50dda1d4c3af838310721bfc93b8f110db23b8c29b85750cea213c29487690fce1ff443a816b012e280c4ac8a37212222d424c89b7092a28942fd84770a7e48e241cc10f008e1bb43a986210aa205644eb824d13c627742bb876910ea166c45146ed93d21bb45304445888a4242376c8730c42294450187a110710b2e16587c6808f18843ca8047073a0e8453289e91e222562023c6210f2a2994023862106d625642cd86ed146d011e023862114a220e62808a44808f18843ca8a650c42043c023884b05ca0e543268999262e1a740da865b146e399c51247af8e021bdc01047738c9a0b9233dc10f02b20f5c1ea88668bd315a43b7876b06a2198432d82910dbe32fc1e64493892621fc3f8934e8baf12fc86145138c821f3a198c2c10662073226cc6630ee5124e08783d307ae03f4269410f821e1882222c8eb0925043e087893287fb1b1c7aa4349824e3b243d784f0821f043c1a4818d0bd2216a1f7c79514050d261a4819911f90d263ca810f821e06640c68a0d122628f42508838821f227c087834914c1092e10092370c16092a1a4c3ef1186384c7199237117e179c35986170db20ff42cd834913c20e9c376434982b6152c1a443fd94661404518424b872e08041e7863f04950fbe91b8571044e38cc2f38877015e18fc10040af8da60a8439383c118a102a60a180a9029e00ca054c0a9015e0072087c89f021e4bac0cc8a09121e0634421895e821f227c08783ef113e1e4408743ef83321e54502410f821e29740cc850907f9043e222818d0bae0fbc0cc810f028604e400e84d914da1e7450644d9897204540cc856b02ba1d642c88547011e00cc534879d141111162eb8f570bda045426c851314d2111453644d98bae3d5c2f68115142e2864222c0330cf635ca087c115033215ac26c810f141a28b448984a51071043e2eb8f570bda05743ac859109aa432c38386d30802111408788b90da1230e4618a530a1e28fa461c5090a02291a45fc9530a02253a45ec79114b922e62b5822710ed19ee3ab867b116f045401943fd8f3a) (q (ReplayFast.packedGroup 6 0x1e5c6d248f59b4e1e346d248f38a1a3642466cda70f22368a175c2eb06d609d470e48a99e721ce240ecd411c0237845b68d15269e129404e82a523dd0bae70c8e131c3503260af838d017e4b2445483c301921c3440e8cd91e7e088431f8267119a0baa478cce30e722f12477cda30a1e364241ec569107923b61c6921491d714b475f48b58c422dca17dc6a90ea10bae17582fa8b8701a486540c991524b2405f80c9103a170a458c2a51821222e1d1839d176d171e1528b228a2715b42e344978af210f424c848a848b0f3417040238a26008a0a5c7050776052c982824511c212fc1ff849706821244310802106c219d4325487f89fe050c6214727967a1c0445a47078696055a358c3950a5a12fc3b7887f0f9d154e2f2863089b30874358414782be08741df88c9030e437c27582fd0b7a1c040a382cc893b128424e8dae898308d470380fd1af50d061ca86bd09b10606197855282eb22c4055801c822f2b2424c8ac482231d6410e8180814f0e4c00e8047022205e2028c6fd031a16441c9815d2556044c084929d23ce05d40a18153014e011c297811707fe0084110805105120332028c0cb098202540288858822f05d41a0811682eb044c86e8258822f04240a18153014e011c08b817489834abc21384c086171d64185878506b6099413387070e9d05d637e818d0a5e05d44708143027221646218c8d11164a82383c20305751306147825e88fb232c7ce428f95da083c15d4259831a1bf42c887590726057447084ff048a029c25f84c1008e05e4088801d191a02542e880cb0f120db414784eb04b10c2e23e830b20ad11f62de85c120ad041e672850f19b902ce5a38b00809706344398591072605742b780b316ce4a740888107029e11f41e092d30cfa012c3c186650da511f643985910eb2032c45888eb06b61c1c3be8401048a11f2383c4e10e4e217c36987071196099c13281bf057523ae3c18b0124fa36e2474c2a51a21239e3cd8dde91c7437c27540a78726044c08480a691c314b460048d18c960082466c3611d15232e332865f004122c6458801c89030874157825e88fb12c423e8ae50901231e25084a51b8d0d8e67f850f1a210d061c9834106c5230e3128629004122fe25084a51b95062e1df818a917b12fc27f430b859a0c2a45dc6f70c4122e698184e0916b12e418d87af07e20f9a458cc8d2161228e86f92bf2469227e0a2915290b3050c42c40a782f2011e053804690ff198c36a487d8a9615346e94877894212946e448598272007242bcadb0f2e2b62419cbf50f2e2fca415cbf70f1a2fd2255cadd0f1a2b6a249c4930956128a40bc37b16c512ae43b803089270854018838b25822b440188539042a160438b8b6117d21e842498df91a060a7c62c87390fea1fa49a78d37037612aa38bc19300611aae5b08539833200c226ec6df180a14e200fc571003d128e70487911c1900c6018821515a2205c6cc882b17d20e8426e87f50fe61fa442986ab1c121c5c5b083750b02128c65983cb19560cd46fc88a11a6d1aae1d08f7b1b42160469b8cb319820cbc6b2819b16c24d3c6fc834385ca4c5c32d81ac839b0cd465581cd0fd20d0c355482b832a00c240bcd99042a00c42b18ad11baa37ac24d819b16c20274238855b0fda1f5c437845d0c9a1f3c1ca84a301b91c5e0cd80308a830e5442544899b1e06d21f6c6750dbd0b560da8e10815b205c1b8839f042e0b546794047815a0072018c87f0c220854568803107da2e1c6cc8b61008e128c6808cb287ab0f5496440478f3a3824023871687db12241f68b611a06150465981291bd515065b085811baa11c404e87ed1bd61f5c97c43ed9676337c1f68c91025236121f6cb3b091215042c0815f078602fc9648d7d0cea0fb46c28d1f0af20dec0dc40479b1e02fc3ad92c88017002c0234031970e08542b88ad11b321e747048031003f210c00f40319c661b0469b86bf1bf206345f4869f0912340c2648739012e1fd4019883301ea00c42868d6518b236dc31785f2803f0f041cb815d0eae09d44158e33246e1acc35e8041079a3d1c36c80e9059a007c019482b872e38cc6d083cf0d6620aa421cd8f0c9e215c415c3cd0df638423adc6f507991c5e2c08b6117d237ac4158dd48c43198c32e80208c2336643ca8e0c8a83337c59d8bc1017a16046be44939a062d846ea80bd17d10b166cc879d1c110856705821515a2124c162819d09450ee61dc923c89a7184438f44a3894632ca162c493033a134c249821515a20b140ca8c59053e36641bb8be90742066c5b0885917d20f046f584dd25aa4b1c5b187f50cfa37543f481b50cca06fc38b44d395a2122410a44939c0a134c5688215092615043108c5903322d8492a8cb31bd62fa41a892ef0af21f9c3f9817f264204846c38d648c43064c26945998d3a06d22a0cd03054632ca249ce05042a134c1c3829f2626124a291c31f0d324ce2269c5991c09128e1538d988913340c1528d9886cf0dec0b540bd894a02f210ace0b02471d6c0ce81228277202412d41238eb6048c09d8215058b210c6cc421587822b4430f819b258e06546cc848916c208543af8ff0842b0ddc6f58be916c637520bec54102ad048e091813b90b23662091c89f0eb61d4c568858d1b320ddc421861f1a062d843108d6502b215740918561217a) (ReplayFast.packedGroup 6 0x43470d43378afa0cda47fc1590fde4bb247ecaf317ba2e5c0948a7c91f7027c04e8b16918f15c4113426fa13241dc137906891171834033482f8d821d2a3f2cb57164619e45b64725854e1c9213cc10304f1126624c87e4893b12744174117918e045a054c13901511dee1d8877a8497092c68647a981921ea237cc3a11115124e025849285971be416547c18e8a1f02000caf7000108be1bf822e837b0cbc0de44a786e6129a397c37f0e5d0b6e39d82da91db1e746ee48d1872205dc3b748bb810a2db244cc09707b22262434ccd503be3322339c79d1a21111604f82a325f1106e1c886cb0ed909e667182a31929040e41482a718f101c620d82788097012c1c392c100e103a60818ab080e303a40388a8e85574d6c576413395ba1e4456c41039596424453f40e9809601c40c984b5076e03a42c084aa81d329ec5568add1592111456240b1913a0aac1304071809601c405880e910d214fc0328dd904b604ca074c2b1070e040c73290e88163012c1c3925500e1001e3ab92370ae2001a038c07101d2160405887708c431284200cdf30f2e37c215acd6d0f2e35aa086c7910f2e3872058c0e90b0201c40258387056a04340c9819901960f441ad839b016220cc2be81830fea1fa43108109080118862c08621267e042c200c40102e9188633988bf030a2da49a78d3c821b012c1c382b51cca03a4038819301960f441ac835b016204340a9815500fa4b2c0ba40e980e2012c07492a303261a940658597095e420c84c87411be2344433c8e1a88ab34543c88d108447088c688407588aa01d2003c0070c411f962bc90e281d303a40258193019503a602580e9070e0f441db868684471e5c68940e980e2012c1c3829f056a064c343917b118e1d642c883b710e61e0c14d870d0fca16d45c7819911a2088c113876d0daa14cc79f80e911da01b40b888ba91db13f40ab423384663182468c83311a21e5c5b58d13017a377a468cddd1a2202f45b448bf9bfa1e5c6ff48bb96fe3ccc609429b8d0e2d1c14d485f984a0cc4629477198c21e5c63147658bbe4d5a352c8bf0f2221da2f5cf9d07cd154e0dd8545243107d625f81f4821b2bb408644e1a1be043218dd0df101a0ca2103c80d11c104360868605042107d63858206821b08442a9820880e3012c1c392c1009601c4476838707a20d6c126868710be18146c7864f0a5e22ec359876511a101c602588ed0bd609342cb810d00e20e1c0c980cb049a1a1c73292470c5e1a9404384e1095e07d2086c04b070e23b42cb85eb021a064c732824d00e212c40658687063618ac31388f309c21dc403e88b28ee312c406580d1101222ca18dc74f0ea21c0418d84e1101a07d6068821110123472086c04b11da0e1c1268e6503ea043403841f58096165c0c980cb049a12c424e81f50a1a21f2086c62f0e9e1dc408648f79b7e1e346e0410d8e9e1d4408685ef1e9523d66f9878d1be923b6025824d070e23b4343885f11ea189432788f711771db445d874a91ef14bc35987651dae230a47ac24d0d0e217c6c782b5252923ce3d7831b0e9523b602582b5049a01c245ac78d1bbd22a684084cb210d21f67908dfe90d3064c025485f9b1e1d3c57187010f5e1884327822110d1213e46588ec82670ac410e8387224e04ca40ec4af24951b0e2d992628d634adc67e874c821b2b8c08646a5a48e42b43178f4b0bde1eba2f5c199009507d634381f52131152e3d7874e84cb09942f5825e898f2d7c9a944c18846105c7f1430b87420a94454404b80960c2c24bcabb06471e7456c430b80960bac55d85810f2a2b1456e859106d61bf453d8ac9022e23e2175cabb00a31e6c56d404b80a21604064804b049723dc0a3c79d0f363862064c8f50f2a1e6c70e404b8b2e0dac028804b033d014602880c9028e233447b83950ad20d243b7865d0cc61ae405b861710bd051e06480510972165c2a088f50b220dac97086fd25be08041ac834f06b60d743059363028e00843529302828f1b0c3a3862b0bbe179415d82608193014425c879d0f2a1e6c06488771c3638643ac85910ad20d24191865d0cc62fcc15086d306ba151c5a78df081931e6c3ca80510a82092c70e4051819223bc064805111ea051c144d2ab0d8222d4380874a828f03240288147194636446bf8d891a46369c59f8579087a1d540ac84c1013a1f9c3f6884f10de09662638898828f0324028818d1afe2f146c48da70296499a028c59710e60dac96f819f00a2051c4798b08828f4b7c1ae834f04021bf497088730b22100412c81390e9e011c312830a8193231c3ce87950f36051c6f88dfd1bba386c70c843d0a961d644398d6b073a125c95d82eb16d20dd45b18bf302be02fc14480c885d7386495d8e1b0b2237c4175923717e619743698aa2892f21cc6b583950b2237c421e8dfd1a7a1ac424b8b6908e2027442087ed0d3e1eee43787bb0ed9125e3ac8df102ba384c2b88e3317e6151c97980231545051e3cd8795049621f46fa8de11c3a051c3608b731c6619345b68f0b08e1051e3ca824b1bc237d40a38bf707423c940a5c7f924ca125a0a3c795049635046fa85790f3638746f08e01118e063440e8b6d08e202743f387ed106221bc44c84cb028e21040a58d6e84971e6c2cb859106d61bf40cf824b118e239c6f98bf511f310f455148f79b46))) (q (ReplayFast.packedGroup 6 0xd8c02882f50246077c1c2804b04ee248c67f41df974e077c55685511a2a31e448d926683bf0664591412385ea0d8c028819902462fc40ef8ba716462ab4445849304ee334c2bb83a71d92049c3fa8e4f0a0e1fa407a92b119ea33fc4a58cee84ef140424941df86c6048c2448d1282470bd41b1819900a20a1c5d3824d076e20dc14f81230eb20e145918c79155a3aac3f387f31d92334c13b81de850f0bd41b18199049a1c84028869b09d6154429d893310d2256497687e70fe63b24143831692b32abc3d08aaa90d331ec3d08c748a770d8c17a83b7106e0adc2808958862f1d641c28cd510d209de93b81a504ee14ec18b4959849a341c36090ad0a1a33b2275c24d163e1404275469b849a2eac5d187a10a022e82143c7a1050e3332275cb250f422c7217ac69b0f36338a000c6c107220b0c38284eb202a0bd4000874c8d3701442cb819f06c609d44a28ce689f70ef4342924486c7088c450836280a313ec028819319c50d0e2ca815f068513ee27d819300a2348a166c69b059923366a0878d1a7d13ee0c9895900a223344af88a112be046c4ad859709f61b1c0e2865089f70e3427d495f92b625764a9803092b3064c028895892b7012c0c98959831a2cfc6c48abb0252325227dc3c302be02fc9648b470c12088427d49578cf2362248fc0c90ada087a466c051123e064c4664955896e2b3248fc19300a2369c48f804b0062032445089538a0236424a5c6c71d31247e4a982790192247c5b9894b1575254e0c9818d167d25462b6914f0265253e2c081e11211253615189469297085c49ec64d0e5d0d0e2b683431b4202fc96481b522f64812339c38d1245087e8a780c8828f087c8584051828e01443394877894233e20a3c051028e21dc3ca879d1a8a2ad470980bf1a662cac33a857906ea04a40dc8c830b0234aa47dc4a11a6121de0a380510f3a1e6c6a1414780a20c8c0a3805110ee124c450879d0a0237f2473c4a116ad21de1528147072201441e38597031a1e7423b80bb10ee0ae425788ed11f6407a23bc2ed121d051e0a3805180a211dc49e8ab311ce246249ec47700a2124c4a5893d0aee0dd43ca8d41017e16046988675037234a24a5c49311ce1e5445085011c0111de4a58aad12960144559818d14e60e4454d891905da2dcc23b8ac4929701444a58cc7078e253401888a10a0233fa4a6c36b0f2a34524a5c051129624f4028894b190204a4698494b831a1b043ca914f16e615b44a5894916d9252e8a7856d16e619343ca86c1054a251c65e894998be02fa4a3c2170e5d014602889458f36344a028c0511285248e3638ca71c961d443a582c72699014602884930f36318c0dd8ba50a0237fa028c92300a1250e3cd8d3e927b063459449238f3632ec491818d16d5248e0948df291cf0f0c32a411d8d8e04740e2422d82b60e9c3a98ec90fea1fa43d2822d16a9235646e8e3c8353159c0d448d38f0a16cc91c48a5877a1bfc0fdc13703f50cb61a8832c89832294260893c914b104420e841f1fc9200e02683f88e8f45ec3ed86d68d5f1824010463d8a6614ec31e88028bd307ac46a45d791ce1022164c3511149042e164810b22b514862bf86ae8a27049c8bf8ec8887f1ca48a243ef87de17a432d86610d720f3436f43ef9bd217a41f786c90cfe1b7a1a1cda110961afc1728351069e10fc32d81b500424914300874685c336841a140ad8fd2071c0b3852101590916170865b0cc2091436986bb0bad0b862b68d5d1bd2144c365867f05c102de33e80b68ddf0f046d088d3079e0d4449183cd0dde0082491c6b3087d234e2dd867f05a90a4632d8661052118f631e878290871fcc4698d86847308e484841bf8c5606fc109461791c2185c3e746a78f0a1b62350c6d90dfe0ed43a5448996e61b0432e84890e950c3e1e088430a564b4c3c1867d09110b2e25c892284370f3496940c1a4ee1bfc36c85350a5619fc33e82cb00421af4060876a83470e0c3a982c101ee1a8416e86a70f4a0c3c10d81a28bb3176471e465987221962357c15916f612dc0a4445f88be10f42c386ae89cb157c27249418afe06e249fc6750a2d1abe33a86ae8c37186c20248c185822302413c43d093615fc41346e98dd2221249ed1d508323fa230dc61b11cf182c86f8296822305741c981108bb71bf42984481871a12022e2c8e71afd0b7e2ed82de84ef1bfc73286d904ee191c2e24239a3fa0dcc1cf82388f2334f43c88d409217242c5b6488b8db2069444581de92772da43cb8b6a92732db43c68b6a8c1b0a9456d427984f22f3a2e2cb470d0a18342e24937867a2a92123c2470a8919561c687590d822dcc6c7865d0ca912060dd8480926b34d43d08d3c9267341c67d87a11a0923b64768d7e92632b149768ca4925f1e446ee492d92322aea495c7a906d6092a494cb3f0f3a2da2493cd890f3a37c2492cc950f3a32e2491c569260e0d223e3c5691e76399a25fc4bf0f8d24364868bf6924332f448fc7951929247658d8cbc921332f43c88cb8821b24240864499a4ca126248dd17d25d924663ca8adc922f15c491b804111a124565e2879517ed244e5f9879d178924466a5879d1ad5243e2cb88cd19361e7470d490d8f222fca485c79116d124263c8878d1c31241e68a878d1a25241665883311911240e3cb8ddc920332ec3cb8cb8821b) (q (ReplayFast.packedGroup 6 0x13ec0fd917b0f024bcc2f483290282053c0d484e308f242c215ac2b5033229ca15aca7b056a04121a9cacd06622ae215ac38b056a49541a98ad110e6089c2b4885f15b10d9626e8e6486a7142456c42b5955a088c3fa87e9269e2b645668569044e20a2111d0911591041608285fb1066124c1118739056a1fd43f48857059e154411a934f0a0e142445f84eb0da2240c6f14105820a0ad60cc893a820b240442b8833076e0b3c97787e70fe61ce41118771056649541a88353020a0ad49908400820b07943d98365020a376496c47c78f8e14245ed47c789da14245f08b950f8e2f5240ac1291029256e9a78ca08a270b041d3851292b31d3c3a885ef03691d2610b8748904f13b4413483d8a023372413c83d0a021e340948b388ee70a9c46d430b865e0c2a3b7c57706e20e7c152876f0942192c3b98129042e209c5974773990e06e4585464b8aee0cbc32582d48edf1dbc2808d5a8edf0a9419782d510aa1fa42df8c9f08e22c42325d26110a5153637e874e8297052c84842d586e24d0a12cc7cb0c960b520b5c37f0a9a02840b587ed10de1fc40ac82588c2f38f43f6886f0fe202846c486171cce1dcc6c846179b4e36243aa8258828f4b7c1ac8147069e1bf4100861711c21af43b7425984b231ca4a8cb6d0f2a2cfa2f8cd230f3a34f210dc3c1034e2e947bf8c1d0be2086a4a1c9431a45253e6c8879d1bf9252e6a5879b1ad9251e5c98bd91cce2f4a2ecc4ed1ac21c3465885d91b9d24f66c8879b1bfd24ce2838d768f2f34f43cb8d3e926313b4386492f89ce2bc44428b2888372e9c66981230d2a33fa193c2c30722106c365931483d70c9c194835103d60f3a491c9231be6097468949238f36338c12e8d88923f32543cd8cba8f53165c3d4891b8d5a35b2487cb3f0f362daa47ec75319e509b6764812702b60dc4098832f058209b2468c4851a451c9e1d58726919f380407e8d4090ff1bfc2f98ee30c4a193a41ecd850a02360a31ec7931a450a8694f867d0541148e1d383a11a99136637e887f0401050e3ac859109720e6409c81430887110c0d44485923e243a10fc21f121d07b61bd81ec800f0e4c00342df890a0b7a25fc90f26510d861d0883c850f13b4143435586aa18f2166c15f09b1051e37b84be80030b3c00040f181e20b32055c0ab028d09b61d2826c801700a400541cd86ea0732003c15d000d008e297802285bf0d842914037806e0b7a368c3e91c0e0d9c07a80970da23a642f385668da33a6499e84bb0da122ee2848be8916b0e2c0028da10f4e196c312854a913f0b04273431d863a361a22dc4cb08b5222e13d820090d314042848dfc907b0ebc1d58ce8826f14d4969410b826e042a414c50915a11d76160924f1d911c9e1608cf68d1b05040ab444382c6110a08fc11f02c2233a2c9cb4d0d19159e7ce8bf88887159c2a38443035104fe38b856702be164c09f90cb0e4e1d7422086369043183c783477b817e3c7431f82e48e930b041d288fe8c970c44325471f8e9246143bf464384ea067a299d14f0a6614ac0f08b730d821d5c3a587510d5246143df80410cda1704321877b0e3d1fbe42d91048f1b323c2808c908e1b2f8c2808be8834b4d140d246b78e0a227a352c509159d15ce1d984d10f0619fc33e852b11a1112635b84488a772a442878a8c89d736f43cb8dbe894719fc386857283d312540f4849c88931b141e680be83cf079c313821088270a9c60341c78fd2388c5398b55038e2a7a1b1c38524a90cde6b6878d1add0a2631782128003124c0918051050e2fa40008cb306062b42000c12300020a1c10a8dd50a720e140f087a7094619342098b61053e2b444a38cb2850f0004143812309d6012c19b828909560c0c48e4337866e112441e81990a9a14ec1b18b730d8219343528cb10a1a32748568c068d4b0c0c34dce6715910cde0cc92a3082619d414f804b066e14ec05e8ac88a7729cc1818b1489d700040918051033229ec0258b9315e20b160948bd8850f0a1c00082c5024511ee45a8de0878b24bc6f043638266242435282a311b50b16162804b03320d8c3f387f30e710d8e5a9855112610b16025857d03320b141b184ab10c624743fa87e925de24e21b1c385129e25440f087a7042e0a8c49e890a862f0a8c75742c58b2207f4144c24d00960eac2be885712024a8c431821705463caa143c00102460144143804b0512012c126819903c223f43c68b9915ea29fc0948bde850f012c143828994f22e2c0cc8ae902522f42143c90d0b2207f4419408581160072000c12300a20a1c00086111b321e6c70581e116e609d46ea864d16c202142448cb280030c5c162800101921714100867505121e6c19b8df285130cdc6c44001862e0b141d592ab0eae0e44360914f16e60a240008afd1c661d4429985490c9a01041e289210bbe008410b864306da0afc1b18795117637821b1c15b1afe369c59f80a10eaa0dfc3f7816a858b24541628300862f247c0f082010cea0c0418b879b009620a46f9825d19750c8e84887f50fd211ec12e4317923e078418082010cea012c13c8d8904ba3252180cbc50f362fd2162c6c115f90a1e0918051058a165c0cf804b124a085c13c82b9122615f40ad890f10e603ac143832306e6218c185830105eb032c74b42878b2e092c45088ee83bf208453d4123998e) (ReplayFast.packedGroup 6 0x45474c933d076a04da07dc05b123e001c13c80fb042a080433a892281f70e9c160815b00b63b2409887f51b4a23f467140c180b6001c43986d9006219d406086a101ef140449e40c18602247c13c8922817b016c180891f05d6001c48792ef0fce1fcc39c80bd0f523b2410a92e1128a338a05ec05b06020bac48f890f25de1f9c3f987390136001c4398031034609e443b80c080b7064c02d40679912139c66981291abd016e0cc8141000e0934033838717e2124c989829f0562016c3d0858101ee2c1420d870d017a14046e740f797e21b6493b86ff0a5621fc962861d0e9d016e033838726262fc45828bf116fa0ac45f88141092600d414f80c1182202641bd855102b20a7c2bb832b0e720eac3fa85070fd2381c07b8c630ea6016c00540c189921bb46894067800e019c1c587a10282093407d80c10dde49543868b0506ca14042ec40fb800e019c1c59313056e071c00380670f42050412680fb04322d8207dc7a1049a03ec1b28be881f7106c49887ef0209019e003824d042a050403380fb0346089c5788b9317b21404755809b17c61fb4283886f04862f3477684d10f7e2f4c34e86f50a6a14dc1f48259104a0f9a113c22d044e036c10c422d8f960edc12184d10db61a7437a8311045a036c11884e6845b322428981d5045a301a121c67d076a16643a542319d921fdc41d8127074e0b041db84d10db60c540ea8b05045b0acc14a40db8aee3aac04d87e70fda1fcc3eb8ec91abe128468080db02fe141c14f806d0242354c6128157215a112c14441a381f61a840d182278a0232c20d1c6d90cea068c10cc50116b9068e2bb85011d56379c3f384a124c103ee65d8bf516d64bbc3f385010fe637fc76486a11ad9019e003824d042a050411387530a9e0df403380fb176a2bc45c98749174d03ee3a980fb020a08c420d8b22820b32246588695162903ee1be854f01f62c8c63c887719a6236c160822c81f7056c1be854f0ea615dc39c83ab0fea1fdc3f488d9107608c46448b15195a049c0828b631c9e0d9c10c8507194a03d407d8097034632743b183e90c9a159a118c7390fea0eac0ad87ef113e33ca033c6ff0db209342f9860100ce491c2024067856e0d1c0338414844f32ec5fa8b6b0fde344a0e3d2770dfe14ac9628cc50d4d05060a08bf1151d05060cc8007049a2b441138a731c46050454d837914f6001c1268ad10aee2b6c3a98501159a090c55c914705820e9c76481051c9e1fd446c81c704621d8c34f82dd0f0e1d2a121c6a1000d05060cc8007049a2b440a082278f4206e62808acc82832ab453d8007049a2b447118a731536085c1d583790b2e2b6c3a981051572166c006410582b61d72006caad153629ec36c86ff01962b2433a88d30646425c54792470961001e0038597020a092c709800d0062125c494849306f602fc33a859502be1d6449292ef01361f9c3f688310fae249c25085790372123c06e88ed08760a9c5c088ee801b15dc08285970496001c709892906f6125c05f8675124e00342c081b911d900360828497124e12842cb824b000e384c4948551124a14243b98da2800f165c082824b044e38cc91b85e7001a0f0400382a10061001e284800d0782089c0828597049631840a08925043a38b400341418a12041424b89131b460e84006892718c2165c1258227246e0a9c4038131012e027c488803311da07940a7829106510036082822702ca244c24b800d0062124c43981411b46344427383710615050613c82b905ea0502006c227020a244c24b8597049600342c088ed094a14246d18d11018a025c45b8868801b003408282790b2e092c11381651226125c6d1813104862442006c597020a092c11392371226125c3ce81cf124a23c46718d4b06061fe41d588ed10460a4418b8675001908fe2a884971b46249c49284a10ee5089e08287b88283244c0ad879d1a962494478872719c504ae1d292ef0fce207c18b4105832604ac2fd83b7025612d46308105076e04ac25a86330b02165c08b84af0196425439f9082825704ac11f81050256050415a822707160a6a113c4e7039e10045b08b57044e4a8c990856d0cea1fe424c8b52856b04ac11f814102560ad408282df09ce073c1f68401918e14e21f6cb2316c22c5411383030ada2d4a0a0c12b02820b7e0cc8b68848737c465c8d1116d2085c18182a31c6648dc6ee8f710bce196c1f6414190e604ac28486aa825704140958243176a2fcc0a08569044e22ea095c12b056a041412184011be232e416f8d6a880305941c585970a120d9411385690ada241405d8117095e026c92a873d0c6640ca1b2cdeb1aca32cc16fc85b2641090e09582b5020a0e2c0fd8243053749546304243822e21cc2a8824310d2143c6fc424390e60edc1aa838b0eb215a412192c50d921ae40208f4706220f3426882df052a495414f88db180d07ee1c587a70cc2196c1b2414186622f8a095c141056a04141c582cf0256219c0fd8b930f8e1e9c284864d129a2ea2095c3b7044e4a8c2b4829b025618fc76041fb83f637c465c81291a2107ee0e78cd30fde32220a0c1050716399415b829f056a0b3c0a0811703f634045c941fb8b2e12bc08b80cb10e605940fd85091baa32cc1818d0283f702ec2c98ff68283032c1c583b703fa15b43d386610cb60a4429a82430dbe))))) (q (q (q (ReplayFast.packedGroup 6 0x85c6718115000a001c6a582c10b2e12fc09b80e901fa14346bb90ad0d3e0b9c0038597000a12fc09b80e90a1a35dc317874f15c603246d081290cb60c942a584d2826f001c2cb8005097e032435f813f215a24ca094c3bf000e165c00284bf01920b94074850d0a0235dc0188087064a232413f828881db040c2bd879502b203ec0038005009224542cb84bf019204f41dd80ed022b185c6bf410380b64bbc3f4885501f6001c0028049122a369c15380671ade04f41dd80ed1bc2129439240ed800e165c00284bf01920b840f580e90e0a140430840eb831a254206cc607065101260038597000a12fc06480d9072e38cc91b884b0bce03a407d80eb0f2a040c024850d01da35da081c0070b2e001425f80c91096196c1e7862712a6040a075c0070b2e001425f80fb019203641cb884b01d2016c6d380eb009214346e080ed810e2072075d2371c66179c1cb865b079e189c07680eb1126040e2a5803081f7001c0028c650f2a30c2074c005000e36443ca8e0081b305ec2cb8005033d016e0028007125900160cc800501b20e2c08192551609001606c838b02060ecc1e8829f01d204542fd80d90f420e2c92a800500b61f9c3f9819316fa499c0038c64800b03643d08005025232c428080fb196504a606c838b0f4e19340c987a101d24bbc39787e7068a1fcc5be8f2518a614042868c59116a30ea08ac0d9071649540038232820703a406c80070206242c3d0819316ba04545918af116a60c0c28084931629045606c80070206242c0c980e9071616043d38da10cb604545918af10e721fe44118b15075a0de4151821709be0afc16084e704e20ec40d687b0822b001c5b6410381d2036408187a1032604540948137028209dc5c94141a69e1f9c3f9873904ee31e209bc0070e6a33fc6e782350fce1fcc4318be2825304a4095c2c5174d04a697787e70fe61ce493380071a29045606c81030f420e2c2c080050f4e368432d81151962140465987af01e1045606c838b0f4e193408187a101d2253467f85010a1a33bc45a8d02820703a406c838b000e115408183c5046a1f9c3f987390223064c4864103800e1e9c2c0864d129a2422074c19901b2001c09987a1159a064c6cf838b14e603a42fd92551536040c56280bb0142165c08b84af1ce205ac5454103800e04cc06c87a1159a00142808ad101f71c04078c6050e9d03a600380d9026629cc3d08acd01d209dc54d40e9800e036409981930f422b349a787e70fe6367c07880e9158a1d540b58ac881e303640038133000a1e840788acd0a022b443808cc481e3036400381330326032c34382290f42165c15b80f115a222d415584b1093a09bc60840f18a022a32076c627008d03660cc8007127212ac0c980d90bf6247497787e70fe620ac07680ef866e4c8447a40ed800e12ac06c85fb123a20ac47a92ef0fce1fcc93392ef0fda1f5c3f387f301360ecc2be84a101ba05fc14f812107a220e463240d9800e20ac2be85510956043448388630fea1fa411a8e0725de0d9c9a7847b01ea247404b887d0926141c47b83e9267a159c25d865f1196230c04940c1a642440c6a74067865e0b5202dc23525de256a023c1ad0e9d001e023805b000e019c970801f07aa1ee2053cac9153629cc5628e670c9a14041728acc80cf016c00380c106d600c405f867525923c440238e13078616540af80f1014e1d641678f1d0ef603bc323811701da040c033876f0c9633e2060c0a7008e016c00380bd8b2e032c05e8581022e12bc0cf85710c9e1bec06c90770792420a05ec0cb0b2e067c05e859b018103c6023805b000e03c41b580310ef606e2078ca7b014e011c02d8007159203c42498541037103c655690910fe6214c1cf837104f22a6c1e5825d065e19d436c8ab8814f011c02d8007059e029c054836b00623c4470983c3017e4b242ca815f0eb23c743bd864701e203b61ca81871bf603b2078c827107903be05f8f1d0c8a4b2437d87850ef60dac2ca815f0eb215b41a1876b01de220206cccc50575030615c827920ed02f61cb84af09620f3c37d86250e9d02a63dc92eb12ba051c02580a91115029e02d8aba808f011c05e804b07a9011e060805b060202f4249857705d6001c053879b074237cc79284a10ff2499408a80470f52221436d8e110cea1242053c0c100b60c0405e84930096001c1678d890252243c1c98111008e1ea40788ec90fea21b44ae81cb01f62b7c44c85c4808f0e4c0ae821d07821b6493b86ff114a0ba406c852b0a6e0f3402380a704ca0a1404a412980b636941be854f0182362400387cb060202f4249857705d614046c886a10f520e9c764812716c61fd44998e4f0b8a1fa41f480f506ce3a6499e80970d6a11f207dc56b156d030602d80bd01f6030208ac05b0f7103ee180879b19c6012c2cb8d8912ba052c2e281cb033d030602d8301017a124c2bb82eb000e369468982a50e7204c43fc894b24ca1b646f986750942124205ec05b0b2e02f44958717017e19d400392c90dea3c4448f82eb129603041e680fb0f36041634e895c81f736946f982a70942192a060c007017a3c4402d894b017e19d448f82eb01821e6c671812b031a243a060cda51a260cbc2df40bd80b60c0448f82eb000e02f406087a901f64b840188ec90fea21b44498da51b1224cc77685c512ba) (q (ReplayFast.packedGroup 6 0xbb433e867f11da05dc3b6864d001a399c020400d800e3622000c007000a165c0bd8001019212fc00686431ea100360028001000e348c2cb84bf019209d487f40018b3600cc0bd80070b2e007c321800d00b6007c0198007006a243c00092e1043603dc0184001800e00140918001018a140404b84bd127900d601a80070b8a00341d0879b00b60dd4025cb631be5003600f803302f6001c2cb864300b6007c01a8033000e1714006804b000e00142cb812300020c0c48f85011b220474328401f806605ec00380051286029c06d8b29003e02f206dc005006a029c69483a100b60dd45b18d30814f001c0028943006605ec054405b806a00cc00382eb00b609d4360848915fa029c01840358066001c01a81e105d6036c3cd83a1001a0e3c94e856f0226247c0bc82a7012e201c6f940db806a001c01981e105d60014074838f253a15bc089891f02f2025c06d40e9806a001c01981e1121e03a448f8493000e14042838d9107fa35da074c035000e00cc0f082eb000a026c06dc1f10246012e97080498436257201ac03302f6001c00289430dde02f40544033800e125c01984a1124d00ce2cb8007049600142f888a1006623b4024894f009624a401a82771249012e1d08007092e0dd45b189268093001c0198597049600142f888a1001a00d4020c0db00961eaa01ac597000e092c00285f11c661aec91b815d11da0e4424b82290606245c13d80410246089494f85cd1c2100ce0038497000a17c42cb824b0b0200d43ce83a1124a0a9c0248929022600cc04b8807124d0126003823e806b165c003824b000a17c41c887a70c9a1604450849701b6012449481130066025c0f880350245036e0038924809325340838035848a1eaa006ce0f000f0034024803503262284003804b0e19001e0068049000e078401a819316e6193413a894715e1001e01a8007022100d60068049006a078408b800d009200d45b981e101b603a429f86c1000e0e141d983d1053e09d432688a101d62db458a8b53075e027c4038b5681d702ec2cb84af01d61eb481a80ed197a11d465640eda5de399c3f68de710de116a075cde11b8e32941d7809b100d03a60068049006a2dcc00282870a66197495d80010d822284280882f0ea206bc7208c5281b7012401a80db001a09d4539853f03c22dcc562864d0d362a6a06dc00d0092036c0004035800e012400688a1006a24244348492806b001c0998049000a066448592ef0fce1fcc39c812306c608ca003c00d00920edc0c98035000e03a425a8b7c81d301240068193006a001c450859701d2077c0778be081d301240068193006a06640038af114f600140008123102a2f6201ac3b70caa09342994007801a01240cc83b706aa0e142cb800701d615cc29f803501d203b4122811701df0d8c31992a30946091433e8177095e35d463040ed86ca2d82074c0e9009103ae024800101d300344508868800f003402488a1000e0d8c29d40db914206e201ac32705863d3a003c049001a22840038000801b003401a8193105500d60248035001a0434025867301b6124a01ac049001a12ac086891d006a0d8c0e4819910fa24e465587e70fe603a410a86b701dd03a6024800d021a247401a83630392036e280887c806b012400684ab000a000409187ef033224e2006c00d032620cc1268215006a036c5f88b7c81b701240c980db043624c206dc193172606640958af0806b00340c98a7a801b00345f88035001a012406d853f17e2012c10a817b01d6032c07440eb8a02314a074c3b717e23dfc08d8c1d034e1b1c8f38f5d03561d4437d8bbf2136425c3b08c6281b700341db84b50ee100361db804901d2093441b8215053e066400680eb0436069407684a10532239c06d8df281db14046588d0116b903ae00680e9076e01240cc8837053e093410a82b7000a048c076817b0196141c07540ed85321fbc47340eb8e4215f41e380050b2e0cac2648a930f9241fc23788ad0676188c0f7400d81d20124126800d043606e410a400d81d20edc02481991c4620dc14f824d042a15f40ad800502460adc56d8a9b001a2b243a98117093a424412e8487010e1ff429481e912a900360028123075603a402481991c46093410a815b02f60e142cb8adb153629cc00687530702085c55c8ec90fea14043d28acd057e329a074c3b700920e1442b890103320f4449d829f0c423402024c049000a064c5d7404981d2124c28080eb00921c84002893481d3016c0cc80ed01d21f9c3f9800524ce3502076c0eb00921c84002824d126a140469b40e9800a2ca49778c808093012424980050a1234f2024c19901da03ac1c5925501d2016c0028b2901361e4447d80eb0b2e18cc02480fb017612bc819873d1a7903ee02d800516521e4407680eb03fa07ec2c8836481db03ac00280ed09261404284893481db016c00281230e721fd43f480e925de066459440eb800a23340758bf1182d03ae074805b000a23343cb824d042a066459487ef25de048c3f387f31d92140469a86a11a3503a60028c8080b7001455940498a123062003c4ed0b2e1a92002c005000e0124490804b0c2203242cb84bf0a8214040744049800e0014024891501d603ec02d8007000a012448a83790b2e12fc06481590aa24bbc3f5883502061d543ca857b01da352c16083a911fe) (ReplayFast.packedGroup 6 0x1447bd8adb02be2aec1bb819b14e615743c78add0c3e2ae40b587f50fd22d540bc8ad10b06061c3a587510df6023406d8542811b014401a815f03363dec56d8a7302b62aec1bb855d0f1e2b7430f8ab902d61fd43f48b5502f22b442c1818702d203d43fd8753011a03bc55681c5094e2a6a0c3c8d900a23dec56d869f0d8e1d8c56684b70dc21134562875f0a062b020bcc0511ef62b6c0cd8a730aba057c55d83770f1e2b7430f8ab902d61fd43f4816901ea4b842ed92df15fa1534556867506b20d3c36280db0c020bcc31a81bb15920c4c54d417780a21e3c3c98adb1ef62b620b5c15f15763b24568879915b24b841118aac82bf0674028414b833a35fa0a0c3c703021e643c78d6f1ad60dac356413fa59e440a08bc117027e06545c9413f827e325404a8b1519662a6c0a0814b191105763f387f31dcd05061ba8583022e3b2409387f50ff21fdc3f4926524b22a946528561028232f485e875f092a32746568491109a0e220a0c1170dd21e3c0a0803482972a6c64a83a1022e187c65e814b19763dec01a8ee70fea1fa49a7823519620b84652414b8f1e32520a0cf7b197504fe0ce8116827b1d0c091413791224c8200ec16102c6019400e41358d8a0bec3a5411d8c2609a2083c743000101d611d80748207105c42891f5026500d601a8107175d00d609a8d23023a040c69b81371a7a04f469f80351a6a04143c98d40820b12e42b187570b161c441a482cb0a8e19041e986d30482182c2984035823a04f469f8563026e34f40818d370b162acc0828b29026a348c1ba83a10aae04fc6a088731a360ccc2d084950282331c15283cb11b6215464087e90b0200d20a0c11d020634dc2c5813d1a7e158c0828b29026a348c09b813f1a82168424a855715660f0422b8773190104fe31e8d3c827b04dc69e81350f32348a09bc11d020634dc5598105165204d469181410fea1fa42388d29026e34fc09e8d4125c2176c0a1874715f904de0818d37156604d46918105165205043fa87e908e204dc694413d826a1e3c6914137823a1c6c2c08d3519563202081c1351a46040c09f8d41156604d4691810516521fd43f484711a5204f46408581026d04f609a8d23074204fc6a087931a7a2acc0828b290fea1fa42c1809b054e32ac1f18d35092a047455981351a46041459487f50fd211c46948561027e168469887f924ca35041ba86a31a4a0da428f92ed027a320209fcab3026a348c0828b29023a16340a087f50fd211c46949257020a2ca43fa87e908e234a43fb92590ff2499408e858d095234c4692813f0cea14c428b86db1a36049c1c44141826a040c691413f8ff2499428e8d30827b150409bc78f1a7d04d60ce811c80030004731413380021452095c0010a3104a600087a28247000428d411d800234e208bc001196904560008c5c822700046eb411180022afa086c37f0455041e00081951a710416000819b1a71040e8818d30819336fc7848d7681872dac3cc8b68817b032406180bc81fb1e7c27f40dba216036c31780fd032e30c207ec0fd01b618a4077819d19c503f606d862f0ebe2df46248c4f1862126c22f40db878e18a4077875f0b1a18bc2078c4901fa125421b8431189e036c0c8836b017e2c14018867506ea250206dc0011822313c45883c705761c840658b7d20ea3ed447c802f0e8a218406d40fd8c5e18a4077875f189222c485e812d0aca318c58292b1013a1fb43eb92f9189d03be07780f681f7158c32740f787824b1a077c75b25a903b61a7928281d710147f880f0815302a46d140e98c1a2aba06dc2a520f9032670c8da30f1e386a062c0c50f161e4c61a40c598d61e6461b40c38f321e2c6d340bd9c3a1e4c6d240a9854e32e2031c00100c501de2078076814f1e3c5fb40a5854a0e7c79c9104812b066c030c05100b70004030405180022b52024c6791be501064ab8ce2806b11c46944033854e32f200fc07d0d1900361c681bb1c5a232c97b4007854e2e4a002cacd054e32c2000c597000a001c00680c9097e000413a8f511a4500060028007001a165c25f80c900021e5448c8f5112a212145b9855106ea37843268aa5013a1fb4437845d1be900060028001000e003448a8051077e03243ab8597097e348c10f86c116e614ac297801f1b1e0b3410e8e9522420b1c0c580c3014a04d412b8094803f001c0068b3f000a23446bf80c90b2e12fc6918b730c9a24847338d88801b0004002800d003e00cc7098275175d00ce0068001000e0634180400d801a00cc01a81e116e61b0424489490066003401a86c115fa2284000870c806b00cc0068001000a2ebc02892c9017e1bd41e686a90d7a1d42019c00d0002001c00289430602014496480bf08921bd417d83cc801b00340008007000a165c24b824b0be2244c494839100a202fc23b855106ea249c33e867f11da2a940bb809d0f761fb2006c00d0002001c0c68bc4803f000400385970496384c489400d800e003400f8033006a228402092e1061e1e32020c033001a001c00280510151007e0038b3f0066003401a914f0a562dcc326822903c21b0400f8007000a253409183c125c24b4c38f8f7f020a0f3201ac007000a348a019c00d0002001c002859712862f14028892b0091007e0038aba801b000400380050b2e092c2f8891312520e444508051017e))) (q (ReplayFast.packedGroup 6 0x36bc4c38dbf00a2284c5e686ed2122161c04c87f506561fa49568c41001606ec07c8ba51b6904c64c3832f05aa21543f4934f1b6a050c10a898702622f32012cb4b1ef604b4012861f1aa606540a381ad19862e74550802519ae019c098885500621fa4082934f19d506be1528a96828f09ac7bd8025006a35dc5508195004a187c6a9832f05aa21543f4934f028e29dc55e81310e3600c20a3c61f1aa60cbc16a88550fd24d3c42987f3074a065401280ad035e04c40a38030835f2f2c8f48b88828f1f140a341ad8dde12b20add0910ff6056c2538313127e354a0d5c8790331069e1fc8fdd07ed06966de87991b7d044602d8110818f481c2f680c709aa11041fc41a3a14a48220cfc30d209502b60ac8371013602b20ccc43d093611620cbc095033d064e2db85a482d71d5c0b5404d908a16e40268e908207133408141918cc21d9a0c6c0432219062e6f981878f1e37d20c0c5370b4105e6332817881b30364618417987d63ac20b5c7590179057e60884f3189d050698180ae808301046d34113a37e4724228902a814f029c5fa40d998c61e6463040b397e602963cc8bf48143061c05280351afe03646ea80b3014205e46ac40a18226014406c8dd5016635fc0508113014a00d40cd8b5318920e747bd8ddf0aba0dd47648583024e1fd472787e911b203d49768b55194a025c0dd81c518ee070a059cd7f1bba1e4c6f081410226029401a83bd0cb202ca06cc0511afe03646ee815f0f2637820afcddd0226029401a819b16a635fc1ba85551ab20e7419987991bbe0e440ca861917a633d4152818c81b3044c2c580d91bc2153406d84ad0297136429690bc81b3044c052816b0069029616780a50296044a052c035022601440cd8b5301b23754052819517a60e840c58ddd02be373c0ae934e82bf057c2a08180831703646ea8113014a06545e98583074201440cd8b530f261e646f08ddf02e604b4652849501360a9c1f140a581b237541e38d59065e02946ee8141828214146e740d9822602840c580d91bba0cd41b883a1031b0f2c42987f31e4a371a0c5c0d91bba044c02882a7054a329467a818b1bc20f0422b80b283171e4c6ee40d9814a0cbc06c8d58830332941ba811302ca026c15380bb032a2f4c62481130c3e378405292670fea1fa49a781671b9e0b7416c8b210d7e408c101901282bf044c30f815f1bc105e6089861f1bc205ae7bd815f8f1e377a06cc113031a044c30f8de101b200d47bd81871bbe1e3c6bf40d9828a044c2c587052196373c0ca8bd30c3e057c6f040a5822605e401a818b1bbe158c0ca8bd3030e35fc1d080a50e36066c6e78b5300a24d3c0c087e91ab221540a28cc101b102960b580a51ab105ae089819b16a637540c3819517a605e401a816b0d2a373a052c1871afe05e401a83710226062c6ef819517a6375402880a519ea066c5a983a10ac6187c6f081911b9e4d3c3f387e90fe621549928cc10242036606c8ca48323044c30f8de10742212c2a08351194a330442988431891062e089819d02f200d40898d7f0316187c0cd8d5916a605ac0c08dce831b066c5a9418b9afe1e3c6f041798226066c5a9818702f235fa0c3c19d022505e60898375032a2f4c1d081790796214c3f98113032a2f4c8818dc68303044c0c0934f1082377c3f4869f10aa476c652934b00a105e614f81131ef6377c02882a7054a329467a8c4903760e3410e825f23f2025c326878f11be378434f80ef05f603da0b5cd7f16a606340c38113031600d40b58bd302f201446ea82a50dd233d46f0824325a906361978035031731243958804830f0e741ba83cb10a6061c6ea816b02f22f4a0c3c7f302263b240504179822601442af84b917fa00d438d8ddf0f1e3784970839919ea04840de416b832a044a0a0cd7f1ab237740a080350f32377c089819517a61e4c0e78de1020a37520a0cd7f1bba2284059c7991bbd02860ca8bd2811b16341ad821d044202cc9634051811a29ec0ca8050811b01440ce8abb01422b74046879315b102360a08adb012a29cc0508add0eaa2aec1d0808d00a205ac55c832f11822b4438d8acd10821a7c0bb91db153505de19782c103da155c0eb822f00cd05ae0a08adb012a29cc0508add02d62b342a082e115362354562416b812a29cc0508add011a057e46e934e81b3193c1a085bb0e060364023414181422b743c78aba81432aec04680510b1a0284568815f15b2187c97085db03364b7c55c8a7306ba0cbc0b5817715b60504566855f09724c0c628417780a24b7c1a7858d0ac616bc3e78341092a061a0afc0a115a22aec0468051012a29cc3cc8adb10e604141a940a180a2163455d808d012a29cc0af8ad90f320cd40e7850515b62ae4566856302e6387c28b8709153605ac1f783cd158a02ec33880a1205105ae54d8abb03162ab20afc09514e601442c6808d0c3e2ae444286950db62b343c180f7069e2ab4425826d0ea62b6a046c08d02be2aea046c08d15ba05dc01a408d811a2b64028819d157605e40288035033a2aec0b5858d011a2b642b183910c321f3c36686cb0f6a2ab45668ab90a0a0ccc56885a1092a061c54d818b84722b220c3c0510b1a160432e8ac50da623e456441798f322b6a0b5c05102d6067455d416b80a200d40b58adb011a1e6456c416b8ac61bc2046c03502b6) (q (ReplayFast.packedGroup 6 0x44fc2e581a308ce44a206ec22f039d021626d812a80d744dc1148fc90056438402a80dd228a460418481150256109c2158887111e44e403c868901fe1f34017915f0cd204bc4169129215e038c069806b2016416c0228084822b08a47e481df00f216ac82d40dd8056438406e8f8304523f2402a8427085644e4017822100ee450c3e485e10e8a1f44112811481bb08a47e4820903ee42bc11181dd01b9088e11482890c5a10ac1148fc90056438402a8427227200bc110807722861f243e88123044a131403141f7845200ac93641dd84523f241698eff03be002c03c913908d2118431b840a805708a47e4802b227a077489c800b085601e4118900b01a601420eec02b227a09540158427227900ae0ee88ad005607da0eec22903ba3f22015c2291f9200ac11141f7911a41fc1148fc9039e07dc119d129025608b6276846683ef08a40fb8fc8845308a4214822d227108c6952905a845f223445681ec845b08a4217913d02aa42bc08391368457162c5c04229a48608a403c86050c1e184c89e9145225207ac0a9872d227243841f0913f0b96068c89b4229832e073489c84352279089e685806103b213b421f842f08563f2411391370e76450c8a5812d0f82046c274416781a63db40b34227851a2c62112c6910e8a04ac09184ed098a452c09686ce8447053c857422189961f7c8fa812280c71a4403186d4843f005c1868c6e8437126c02840dd839e002c89e80dd227108660f48050840b38e48f68c030f79080e34886ae84030a5c8f0877d206d05860b181610cad07f65b6878f16d507ee49b8f248267103c099412b881e04aa0f8c40f07c907be2078b828247103c09141ed881e188a005c419001507ae20b800a83d3127c00541e18a22002a0efc41f00150766285800a83af140c00541cf8846002a0e6c41d0015030693380c0834717e40d140498092387209ec423027906f61ae8354833f3dec031414b80220f5a0a0c2a7039903762f18802818f157c2c5884909723a4430784e30812004406340db82964b7c1ae834f25c2176c06e85910dfa050406d854d0c0222bc34287cf0c8a06f206dc14b0bb61bf447080691886036c3a7414182964b7c1ae92e10bb616442af84b90fb605020cbc4110015052e1b5814a82df1244292848c829709340cb40dd80c6164437e874f01b6052c37e81cf0e9e036c2ed860125be0d3c1ac8beb0c6a0e6c1b592e10c3e12547bd84ad0ac2032c3ed92ab0e9e189c3a588af00420bc487a86450906025c0a7816f02aa437c104829f01ba2ed40eb819f20b20c14844419f860e067a0ebd06520e1037602880dd07c61f542c387e916ae2d546f941cfa5be0d3c1ac82f325be0d3c1ac85db0dfa07643a780db0c0218d4102825502ad05363e7814d0ed5072e01892c5042904e625c85c3219604e422141c9833a01820e3c0db00c1070e37b88bc8373171c59f41af8a3a002a0a8c15100c106b62af806082a3184c0358150834b420c7db8ff482e708248b38328828f130421c800a8287114c5f6413f8c5e256414440c5818a31a4619878f18cd04c60348b028223044c812844f204d018e0318050815b0f6c005c00b015a35da064c09d201d02b60ce8110801b0e9c5b1400b8222066c006800b034900365a581ad0192002c6de800d02220f1c2c0813f006204c41cf8aa11582327405687f510aa44146608bcd066a0f0c32c8034827f003467780c90b0206bc0058dbd035a21cc6a98333001a482c5a583750796215456080ad8192160464e87e9015a32ac01a88a11b690326088814300a206e46a9800b1b7a003405080c9027e002c23887ed0fae02746de82a525f21e646d840c9819204440a381731b81051e23887ed0fae027400680c9038631f40a341c3801636f40068111078e0ef432c8035154233bc64e8335046d06e61ba839d001636f41998131054a0f2c42a87e902b711c40504131801a33ba005c00b03962d2c0068111035a187c6a983c7154233bc56080a108e21fa442a80671a4a3dec098400b839604440d6800d001633ba0a3d2f91b6504fe3cc8cf0801b04440cd8b4b028e36fc08881ad0782196469281ad027e1bbc6de800d00a2056c1d08335198206e4429414780a2051c24a800d054e026c376414782b600340a3805103962d2c75587e703731fcc8818dae828f04440d6812d1b7d04fe0d683c10222056c1d0800d06e604fc02880a11b7e1edc0a3413f827e1564050413f82b6003402880a1013e194c09f8dae835b03246e0415b822206545e6400d83922f340648dc1193a014408883c70b1a0f0422b8b010f0619d436d8dbf1b5e1e6488185871b7a1fe4970861f0dea49940188d53162622140508c41001a00d2064c15b078e1dd4064415b835a0dcc08883c7037232742c0815a835b04440e381c30392072c5a581110ac60e8c2c08c9d1582489c5e6809b0b1236bc88187f507c61fa424a8167195606b407a83191b69072e0cd81108393065408841c782b6070e3c98dbc837b1d2c263874e837336f43c98d7682b706545e6815b00a106b6296915082b7028404a8f7b006a0dc41d0814796962d8c6d7414383362d2a098c1950336002c9088b4b0c3e354c0508daf074a2f34012cb6300a1002e012861f1aa616345a58561217a12540ca8131006a002c6d78dbf193a2f343a9815a8017) (ReplayFast.packedGroup 6 0x15c028406b811612c4035819d018a238c0a290df10e61024389832d23a202f2035c873011603140fa88e3033a100c256806b0179022e0e480610b16022c2d040ed8c72002491940c580c221cc47181450b1603b409d855f01e6432c0ce870b0e26437c0ab811b0592050c54e9349041e03120a1c7cf032212b209dc0ed10e6238c0a281570336067487a813b028e437c2cf83290e2610241a582ef05e24a6c107835d06be18dc01180c482771784302863081db051418d40b9951202b45464019817218e400483c1246600643bf40b99002002431c40538f5a327c04d8b50805b08744518292803318043ed8630801318b403090df0bbe1784315921302e618b4076800900a2177c2f085e500f2178c2d98053248616342ef85e10bca03b400480790bc618b431585b30b9200b48d6840904aa16e42d0856502ae0d2c1678d19036e2c043ff87db0d120062029d16f230645dc0ba9186803309ac92182fd235a102412a84e10b7200640088053055e3b6c05c81db034a0c143a09117028637f2004c5e30c5a00240bc813b21be3ecc005906682f316cc31682fc82eb1d8416d40098c5618b400484b10bbe17849098173833a02f2004c62d0bc2178c31585b3001204ec0b9840502ea1ccc7ef800b238505d625885b9115237f20b9c13b001218b42f085e30c5646b412a8873096216e43a08dfd1ad60c1482681438996002c7e3413b8c5a16cc92140098c5a12c40ea80090bbe12b42b085e50bc6174458087db050a0a2c10492e7032a096c3ee8482826f17fc10f41298c6e3fc203bc07700a1044e0058fbe81db01842ef85e10c5a18ac076819d04320422088c0c3167d04266f887991b1103b60309213043237ca066c80309ae16cc06680190811038e0c58d8881af428c7f88788807700ec7f381eb1fd900ee00581cf23b100b603c802d00763f8a068c11302860442066c5b507e2111a063c37506e62c52045c873011601842b180bc81171c140a288e080ff1a44139406b8322484a02dc1ed0252225c455403f90f20322010c08b00b6066c0318021018e0084068808300fe033402d819b00c60a7c02b806b21d2087414b9131040218241a783c111ae098491781d1021205d401f40cd819a016c03580f702e5033602d806b01ee015c01086970e9e189407d408b8042016c0cd8063019a04ec6ec808b0ebe038c05a40d180d643a414f8057043a0a4c1e0817321d20a7c0688097053e01ac14b805b0336018c06b40e38b021a5a06bc0570c1603ec09b8b7c819b016c0718021019a0a7c02b806b02f2035c6188c630f323184077869681af087411e866715290336031805b01c6066c01f40c7895200fa058c64d019100fe61880a1184a2c145be8c4f073a202a010d0e9053e035c01080e300ae00fc06892bf00d6087414a8359069e0f04076825f019a051c05880c70cce02f2066c0e300d6015c10e829f01ae008401f80d1257e0a541a7825f04ca03b4031863920c20334361819f1bdd0336071806b053e015c10e80d7004200fc06892bf052a0d641a7825f0c72031c02d856103021ef2063d285235e1c3c569403f81c601ac02b821d01ae018c14f803f069e2a1412f403f853e015c035821d24424782010c03f0041017600581cf2061008602d80e301ae031c010805d00ae0a7c3b2929480bb12b403580c7053e017402b806b18a6075c01892bf0b024a7c34b405d83463ee40f58fbc807f018c02d80e301ae031c010829f007e488402b806b095a08742b091e106b20d3c1af83c101da16740aa825f04ca199c32f846326ba01742a382f7052e1a4c367888304061d3a063c0c7053e015c256846b04c5031e14f8e39250a31c454a806a8043008406b805b01c601ac874855f053e00fc2eb861b052e0064034858b097216e42e1868b2606031c95a8637088e118c1318056801b30b457d8b79186a306c61583830019008602d80e300ae01ac0108395109618640b9402181c6015c06b805b00c60a7c2568dd90042046c0668263234e17aa066c05700d6087414f803f08c6446c12f835704561a5c202867f25a9008602b806b043a0a7c2b391f10cca197c29a84bb00421a5c1e0867f1cea03320b9cc3118ca1e4c63040d781ae018c09ec06504b504de6128b0518c604dc62740d781ae00f494040d780b6038c0cd813d01ae0a7c02b806b02e6002c0e7908b031242520b9c1730347002c0e781a3211904f602d80e303360a7c02b806b027a3eec0b98fb903d63ef40d1d0e91f060a5c07b888282e7087423680b110120d3c898413d832e07347dc81891f79045681781eb2065038e0ce805a81bb1a6438a407791d2368a035c8b11861018e0ca806080af104c618405590920182015c0f300c1000e0018741226d00a6014913704523f2402b91290c26015487080030e421cec398914305064512014c003087e00a489e86030006089c39082291f920b4c77f8427085644e4017866b00ee450c3e485e10d221f440108133098a1f0403186d5025a158c1c8914b24de13f431b81730c920c7a014c0030c2a342a001c2290056438489b806b0426000c17f830521d244a2001c2291f9244dc035913d039e00ac8708055000601dc3e187c90d121f449048232800708a47e4913700d644f40e7802b21c201540018029005e402c89c808509da037409e84c516ca)))) (q (q (ReplayFast.packedGroup 6 0x2667c88f750bc6028a047c0371fce3fb42f18605084205cc2f18e4904fa46b445981a500220fec1158461032900de13e81cf1fce39240e68feb006e3fbc87a8fc3013205cc230808521be02447e8808f09da06942a384f510263f1204cc5ed021e0fe40098011108e16c411c4037839a3fac724827d006e024427c80850c1e3fc404484090022069a042c17308c204a201bc1cd1fd6392413e868f006e05cc23090df1fa2023c27681a50a8e13d40428fc4811f072c2d484ef1f8900de39b8e4904fa22747e687d9098a00dc7e18847034a0222042c7230109022606686e6810b1a3c09b40818eae151a016d0df005901d6300800880b306d410940558eae13543b54019803202f2025c1750f9d002e0a291a300163f5a021c1c9006100fe0d2885909ee012a019c0510142126c6f8400f8066003c01cc04300be4a32013c5870235003e019815302aa018c276803900d643a401f800f219a44448b68027061a20348e2402780b246e43f18811210249fc95f826b004e4702007c03f006600e403590e9150a055411b8153012a018c0e484ed00aa003c89690e500b20394182812f0fc6204482e927f257e09ac8a680278bfa078a007c1c900c602540aa8153006608dc01c806b150a43a402f8089007a00fc02a802705b20204587807503c22c1c60c8a91184e03e417c8545001e0c141839005223e026c04e860f0d2230244278c4a801f06848799017024a026404d800f0ffe06ca040c23721d2015406d82d90d2e01e60cf803480ab42a485b830518362be45bb8c2106ea155c0f08169184e1f9c06d87f30182307a01fc05f006600e4044803d00d643a4542815302aa02540f58055222600fc0c4825500f23b4476990ab217618dc1828741168901e601c8155006601ac02a9113046e07242668075101a1d3a03acc2f18420ccc62a403f83d6065c0358237007e11fc03c90d7032e133416c8081203201d48c14081817231146108aff013a0c148034055a22600e40f58197006601ac8748155046e054c8e391711ec23d8c86891150312095426686370e9e473c394830d1ac500e6019815302aa018c276842f010610b401f8055010200e486790d3089e40f409e81d50141020602a842d007e018c840813d03aa03440504055885e054c0aa84ed00aa0204047911901ca02d48bc830500b21d0404240b5885e0154031808f211a10b421791d5027a0474818805101aa468a040c08121a9015602a808f89da02063a1822f025501f605a80bb011e08ca02ac4ed02a600cc2178083085a00fc01c815521ae4364227805521662a1c43287d100f901560aa84ed02a600cc2178083085a00fc01c90d721b2020486d844f2156058402f85ef00a902062e9873b02c5015686c85d507fe13b419090bb060a016402a807d8e8204aa02ac889110e1bac07f89ed03dd00e62668103007204cc44486eb118a07c42e485dd0baa44948ac91a9059e0742019c07d010e0154125820702aa08dc0b9806b02a6025403181c92226203420490df0e9e16f42d98081029a160423984b30426444c3a7849500da014406f81f9006602a416b8d6a8067063c12081430f2600ca0a1cc9501362cfa06fc20b053e037c3e987d50fe61fa40a18be3172632ac57841438182499c6fa40818966203410991130e9e02f202ac08700fa02040a9880d081201540a14257834a0652125c03f040e021c475824a84ab14f412542418e8240a2103c207010e12b2103c087040d08f616b8c2482c747d4095404b82e6058c912403f834a08f405080510392012c6c4804b007e07243268095167e07ee064886b10e21fcc3f881fa82030284028849b1b11012e01f804b012a014408080a101860e841ba8b631be21e646f9403f80a2093412080630392193404a825517922bd45eb8bdf007e11c212ac04b00c6072409680b381662f12126c1a50479092e0d2880d0551090603181c9034a08943ba80a68097018c0e481a5044a036c053824100a2036c0d28225039202540258b711b560e841ba8df716c608f46f2404b8482069411281c91b4a069411280510482092c0ca8173075e0dd402580a0849709040d28225012a2daa120c05103920254120824b0f1e2cfc1d781a5070606546c4817316c60282125c24100a2036c0d28095032a05cc1258377074202845b68b631be9092e0e480db1b4d090606d81a5044a018c0e480a6847f07246d24237897208da103c153034a081c0ca423d82e6065211cc1a509a9018640c8060840b08140304237a3e20182115c22b00c108ce8f6806084631394030420d841a01820d3c1a700c10136026806084530a7403042278e360182080c10100c104160828060811b023403042258b5e0182077c0ef00c103ee07d806081ef03dc030422388ae018210fc75f00c1084e298806084131ed403042038c320182100c71d00c107de909806083eb4b1c03041eda5aa01820f4c7e100c1077630f8060825b04b403041db9c3e01820eaceb100c106e67618060834b162c03041a38b1a01820cec58f00c1066e2548060832b168403041898b3e01820c0c59d00c105e62b2806082eb158c03041738ac201820a2c1cf03d63f4a0a1c5b307f504ee09d80bc814f029c5e240098c720024318413b87820a8208dc1e907c503a607482a51a2503ce0dc8050818b073c0e68fd48117) (q (ReplayFast.packedGroup 6 0x239402b801f0d0e032c2d386db09de415403480f10819015e028801f0052015c0e08d1080af069400f802924ce1fe4932882303460d8401880bd00ae19e47c48585062e1b7405085811971007e02881a3012a2db400f81a31b4d007e047808b033a06940d1802906c215d40c187f511b21fa406580310a6a11c41ba80a10156345470e87530aba2d54956809701ea02d4167826d18ca233c6b7810b003e06a205ace1d006a0e346328553037607141238c7704cd023e04581a300520d842ba81830fea1fa4047858102b5022e0ce8095034600a41b0857503061fcc42987f50fd21a1c06582b904f241ec008805100821f947da818108e2031c83b80a10796077c06981670e823454062808b16aa01240cf88ce805301440d18029016a37d205cc087034a14dc295819b02961bcc19240b5812a068c0148da716da0e841ba910316c61fd43fc87f301421fa49328853016a01c465e809b1956009c0458e00816b068c04a8b6d043a160470e92ad16aa025c05a80b91136319205cc21d0346069404a8b6d1b4e0dd4018803518ca233c03382af011635bc0d78675077102d604a81a316da160470e8b55012e4ab405e8da706ea0a7c6329219119e022c061408f812a068c5a18d8b00a214ac2c083df01723602014c02900a1022e0cd86a28053069404a80310052015c5ab8d890f1e37cc0cf80350dd2357c045934f046a379c17080a08117069401883af02b9011e312804680af068c61e4029812a068c29580b5005202f402b858107be193405081fb16d21e4c59f405780520ebc79287f50fd21fe493280cf012a15d40458057006602843d683e280af066c06f8c3080530ebc79287f50fd21fe493280cf0fe6214c3eb808f00ae0af40d28537022e3c14050819b040a00a40d281a301ba30c408b80d5198103760cf869681ab045c04a803505b20434582408f875e3c943fa87e90ff2499406781a5012a00c40ce85750a56023c0cf85810c9e363c1ef865d006a02843128b13046a011c3bb892f167d033e0d280950062068c2ba82190916147c21e80a103b2030c06a40b5875e3c943fc92650fea1fa40d280950062068c2ba80b50432122c28f843d0142076406780d5817a2da42c092ed1971033e06180b5875e3c943fa87e90ff249943fd88e5019e1ddc33a81810346021c06a80bd01be368c06e8741012a067405a91cd1fc2376401980d30b0207fa06ec1a5012a2cfc33a80d51b4606740d1852b0e32064c30786810e2a03748c48c950b82361c3b581851956053c3368dd91c0607a46c840df8f26031206ac1a5034618bc923860f02a22084146831d0671031604a81a3017a2da41ba84710142160406240cf8302069404a8031034615d40d78b130ef21b6c36e80a1248e02f45b48da30b020dd4062c6a3197232ac6fe40c3834a03aa051cec9024e1fe43fb85a324ca4964293816f09e219d436d821281031b5c261808080e301c4028408f83461a5a009c375002502160d18516810718dc5c84071997a0a9c6d3406f9bea1e4c6c4403781862d02017cbf3178a1e4c5fb402183360932009c3831b49000e01080508003021401b801303921c8430a808f00a2028404a80a300e200bc2e780c51e2a17d400082211eee42d48b488a711564ad43758b0d0fa2000c12481b700de020c09540a398622c140518c4e818b07240288095002602846188b05189e0dd43b4806316f9023e8748d3b08cd02160088013010a00cc7ea4085812a004c0508011006e1c842128fd30b9e00047e080851eee17dc2fc8fdb1f9e43a43828466810b38d445388ab161a1f44095812309960f747ec92b5000607cc0db8083960a148462740378026004425680c48027004401b8083018a11b400981cf019d004e0088083006e0314235801308da18540478e371f5a021406a870f0e99035600182630476301a047c1cf0107020c0cf821f01bd020e00886150336025415681730e9e095c01cc28d0e0e2e4201bc615028a066c0a34011806e021c06a8495222600e407c80110106023c20340f9a502444c06a8495001e054c33b8467065208f206ac0372226055407c842d01a903e6214803681ab46848d59195020e430203fc1f700c201fa01fc0d50232069401f40e583fa2cfa06fc1c90d2d01d6076807504250026302800881ab069411b83f3007f00fc09c40d1833610cc0be40cd854a3452044c17501121f3a05cc64d03f502d639487412111028e2ad809d035611c204cc115039a065c8184091834a03f2047c00f028d02261a781f4806700cc026c21b014100ce24a803303920404031812d012a02840288bd916ae37d446e8470806702840e4821b020237cc0198d5f009a07740c3404d843600ee0848df28067014404a821b16ae11c43f387f31be61e64019806317b23b243c7821501b637d201bc05f001e101a00bc6bf0461002e15c82790015004e00983d90076004c30282fd0225004e00980370132023c026808921be462c0b9827d03be477423080850122005c2d481cb09de449200bc5ff04fa13b40d2854709ea44941868017101e40e444a93110dca436487a91e2811301340098037013209f48d688b300222f9411584610055013601b91d90c0a0bf48474013806e0264047827d0026077c25691d68027211c0d28089034e004c00884090b6216cc1fa84d50099) (ReplayFast.packedGroup 6 0x600f81c703ba072400284ed002a000c15d80210002441c27791b5104241e200ac021003e071c0ee81c9000a13b400d8175033e06f435f86bd0d6600c410981b900b21bec02580230cba005c15c801503a63d2a018c01b0d661afc0de801f038e0014276808f0e9d006e031801f010e00c400f81c70e9e2d1c323877d0df6032c0e48041003a48c405081dd0eb200142768211041e0ae4128824f03761d1c08580d1081a006c358836d1caa01cc7504041845a0012018c00509da119c00f8087039202fc065869f003e071c0ee87750422083c14f82b9036206ec48d803505c6016c7429084804300142768131051a084a00fc00509da03aa00ec00509da01a4075400780c6029a002c021039200c406d801d033e089c04a80051b22018c007800702ae048401a8da7167e2f141299324800f0254010804100d200740e48031044e067c3ab81750089001604a801d0082160401081c90062089c0cf8049003e033c0028035162a4d3c3f387f32206018c003401f812a0124010804100d200742c081c90062089c0cf80db00c601ac00f40458696053c08a80910a7a04240c68045009e06444598092803f1be401a80770eaa007c578806709cd007e03d8be31726007c5da407ba206009c3fa809b0fd24d3c658407796da32f45fb809b004d019e88191fd00cd012600e80410b02008403481c90062089c0cf80db006a2d5c6fa8de7195a1d5400f806b1abd010603b809500820124010801d023a12b40e48031044e067c06d803516ae37d46f38cad0eaa007c62780d71abd01de0248041012a031c010801d023a12b424a81c90062089c0cf80db006a018c0508071074601dc0678007004a2c5203bc755021e03fc5f18af11726007c5be80d7176901c65b6807102350126010801d033e072401a80a11b12012464a80570c9a025459f837b0191012601081c9006200740248051812a2cfa024c19f006a028404f81c9044e364406d8da702da1f9c3f9926700c62f12020c021039200c400e811d095a0ffc07d401d8042072401880db012a039403180a7001e01dc0b98069016201ac24a801d1b1236946d380c10fea1fe43f4926516aa4ab404b805101ea055c34b8049008205ba024c481055e00d4267934f007e01ea00ec021039200c406d818b00420724018807700d201ac06d812502e602c424a800f00c6029c04a80e522061fd43f987e910a602343c78049003a32ec067809b01e1007606d81c90d2e05cc058801d243600d2024c021039200c406d809501ca003c03b806900d6049403180a7220602343c787f924ca05cc05884951a2601240b7401d81b60724034806b024a0254072869702e60cbc033934f053e02ac6ff81bf03ce12e4479865f0206217400e8e9a811b1fcc42987f511b21fa40e4801301b638745aa855d255a035404b80f5197a02d40ab82cf00ce233c14f84cf007d01de0508021039200c406d8063014e0254072801300f20e84012818a804307240938021012a00da010c127042a008409480768043008403bc063016500860108e191b4637c405e88731ad64c843fa87f30fd2214c0078b5501aa025c65c8c61011a0a7c03b8b5b0275023605e808d00ea21cc6b580671a7a120490c81bb051d049e0e4803100c637c46d18bf3074204a42c08021015232e4013809b024d04a66d18df122061fd43f480a101c2049e04a8b68818b02740708ac7018904966b6878f1add02ae055878f01d1048e459814681af18bc69d40c981ae21e40644081819e045a00bc0170101006600b801880a3050c028411f83f6014208ec0170449046e341805080a7014c0284027804e014208cc1af00a100360068050822b005c0e14113802e04e2087c7ad00a103260648050821b0664028410b802e08a2054c0a900a1001e00380508213005c08f4107888a0142082c01711f1040e00b88b882030f8c02840ff88ea014207ec14100a103e63b4805081e319ec02840e188e2014206fcb1300a10376655805081af2a9402840d59d560142069ccc100a1026e04d8050819f0a9c028409f813e014204ec09d00a1033600b8b00818b038402840c3802e151a05cc2a500a102c600b819480f301440508bc5006636240588da7075e2d8c40b8079002502c621e80db03ba00c47378d4a81570334028404781f6363c02b865d008d023e00b8609033e05d43c287db168e07dc322840d00360202045d0e70115015600b8173037a04b4047846b08c20152047c08f020a439a047c105011746b400b800b0782035a034c0170419015e0ba83de809f05cc2414029810e04fa00fc39d02ed005e0e4819d0346007c017801f034a0254018819d0346029c0cf805117ee2f1457880350eaa0e8c0ac8375005202842c08b93000e026c00b87ed0fd247cc40d88551982019c5be82d1176a0d34170821717c62e9c0f280b903ad005e0ce801f0346029c01480a10b022e4c0cf8035012a2bc40288535269e04345f180f5002d00a60ce801f03462fdc3aa80a7033e00d40d2809515e22f145ec8051006215d404e847100521fb45f1886f01620b92014c159096e05240b6401f834a015c00f804f0052189c31784048053068c014815e809f015c0148181034a02540d1874f0ea2057c14681511fe22e4419280870cee006c0278156803f069401881a300520d840ce8ee70ff6))) (q (ReplayFast.packedGroup 5 0x41437186d300850016002809516ad00260018110800f0e5c1ca8b14800b072400280691b1200043a0800d074232b405080cf107d001600681650022002425680071b3611940008003095a05cc0b5806f000a06f40418088800f0024008800d000e026c65640078002000c256801500de001c002401780aa080200ac0010006003c00a806f000a1cf404480551f6201fc02e40158006000403a806e801300440068165002a002423f8d9b00fa00f409140098176014c0018009013100560588173035a1f62008c00d0002004405884ad08d6001432d866100de02bc045401182e605d4337400d839236240e483a106ea003407087e910aa00043a0806f000a0f2c11180b9078233e2006c0a10b020724002c03b00071c84000c1c9012a000400180bd006e003403180b3000a028400880f9004a19d40428522802302540008003006e0dd41c18da8800b05cc00284950161001600680030002018c0598095000a15fc01b80bd00d2028c6b5808503b61c2433a811901b221d443d87e90ffa440c848817f1b52339409080d5079a079464b82c90c7500360008df080070004031800317e5001e02a82010115000e0008df1000600342c080570c9a001a006c00d000202a40028583012a00cc2c98da307420402006c0010152000c6d18cb90742026c0348026800f047c0504003812a2da4000c0630002007404a81c900f22cfa000c00d000237d4006800300c62f62001c00d000e00440cf8035003a000c05884ad000a1ba40238d5e80230044006801d006600142768081195a027c03180f117b1004600e80a0801b00740508095000e067c01a8371003a000c05884ad000200cc0028063001a004402380570c9a03242738b6d0dd22bc2008c1c909da01c40878081022e1d5407f8af10a422f8a006c063000e067c01a83710002007401981c9000a13b417285410c9a01c40878081019203fc5784007803a00040e480a101c6003404a80e501c21f9c3f99103000d00360e48001001a0254072400d803a02840e48001013a08fc5aa87e70fe6369c9338006800705d400081c9035a039c00e80a1006615240bc80e5000a12dc071857f001a02b41ec80030c5e1a5a006c43d013a05642d6810d0eaa1d4c4388dab0fe20382001c189000a13b40a3874f00be2e42000c01f038e00040f6867d12b2025400081ed0486000c0e4801f000207b41408325057a03bc09a801d061e0284031829f01ee0774019801100da00340628b048023001427680388007000c00081ed0cfa00a400f4003800207b407b80ef003e071c0ee81c900061d4412186c5000a13b400880388003000400f81c70ea1) (q (ReplayFast.packedGroup 4 0x1540048b9317c6022c07e800f0015001e00181c9000d004e0e4800500060474059401180020044015801480230004002806303c22f8a006c003000a02ca003c02f000b000c0008007000a00341d08375004a028488187f310a60724034801100261d0405e8799079632ec14f80e9078200b2009c001001a001c00283a106ea009405080690022160400987931979004e0018007000a00341d08375004a02842c08069002205cc05891030fea1fa40e48075001201540458cb1001e4d3c005c00b048a00d2008c3a1000e001404d80cf004d003600881c900d2001c00280a1023e00343268675002e00941b7804b0025005e1cd83af019a369a008c0010392004400ac1d900850046001800102d6001410c858700d6352c99087f924ca00442568173002a364408984b9007e03b40488065091610ec061873d1d4d00560008003000a0044256800700d6352c99087f50fd205ec19880dd006a3254618921b019605c42c080188023000401581e11b21003600380050b0e03e406f833d10f61ff479240098006160400b4007839201440008741000a0e8488187930fe6214c069800d09ce02540048b6d000e0822006c0010e820e8400291030fe6214c06987f910461e4c04a800916da2c54003858100ae080c02680a10cba198c0798b23067e) (ReplayFast.packedGroup 2 0xc600140e48bc5000a000404a8af08003000400280070012000c1ba8bd90142038406487ed0c9a1f5c02b8061011207dc0258b93006a06e408380fd0c122e9c05b8be28013072400640038006066c0094003800a000c00081c9000e004405280750b02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40207 : (runProg 6 (evenMask 217) (s40207,get4 s40207 0) p40207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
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
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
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
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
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
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h7 h20 h44 h56 h64 h72 h76 h80 h92 h99 h103 h108 h120
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s40207 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,Z6912,(R u1 Z3 1)⟩,⟨Z1027,(R (R Z4538 u56 56) u120 120),Z1027,Z1027⟩,⟨(R u99 Z1800 99),(R Z5317 u20 20),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2602 113),(R (R Z5849 u56 56) u120 120),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3716,(R (R Z7118 u7 7) u92 92),(R u76 Z181 76)⟩,⟨Z1181,(R (R Z4784 u20 20) u72 72),Z1181,Z1181⟩,⟨Z1974,(R (R Z5439 u56 56) u120 120),Z1974,Z1974⟩,⟨(R (R Z2834 u103 103) u120 120),Z6090,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4019 u72 72) u103 103),(R Z7332 u92 92),(R Z482 u12 12)⟩,⟨Z1362,(R Z5082 u20 20),Z1362,Z1362⟩,⟨(R u44 Z2243 44),Z5572,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3033,Z6356,Z3033,Z3033⟩⟩,⟨⟨(R Z747 u16 16),(R Z4310 u20 20),Z7606,(R Z747 u16 16)⟩,⟨(R u29 Z1509 29),(R Z5207 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2394 45),Z5724,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3259 u128 128),Z6564,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3538,Z6977,(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),Z4602,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,(R Z5356 u20 20),Z1837,Z1837⟩,⟨(R (R Z2653 u20 20) u56 56),Z5956,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨Z267,Z3773,(R Z7165 u7 7),Z267⟩,⟨Z1203,(R Z4812 u72 72),Z1203,Z1203⟩,⟨Z2039,Z5474,Z2039,Z2039⟩,⟨Z2953,(R Z6130 u7 7),Z2953,Z2953⟩⟩,⟨⟨Z512,Z4146,Z7371,Z512⟩,⟨Z1406,Z5110,Z1406,Z1406⟩,⟨(R u45 Z2300 45),Z5603,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3052,Z6418,Z3052,Z3052⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4363,Z7644,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),Z5228,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5746,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u64 Z3287 64),Z6683,(R u64 Z3287 64),(R u64 Z3287 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3582,(R Z7045 u7 7),(R u65 Z64 65)⟩,⟨Z1118,Z4654,Z1118,Z1118⟩,⟨(R u109 Z1905 109),(R (R (R Z5378 u20 20) u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),Z5998,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z340,Z3843,Z7230,Z340⟩,⟨(R u29 Z1255 29),(R (R (R Z4864 u56 56) u72 72) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z5508,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2985,Z6187,Z2985,Z2985⟩⟩,⟨⟨(R u76 Z546 76),Z4198,Z7508,(R u76 Z546 76)⟩,⟨(R u29 Z1470 29),Z5145,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),(R (R Z5649 u56 56) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z6456,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨Z923,Z4419,(R Z7693 u92 92),Z923⟩,⟨(R u93 Z1594 93),Z5262,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),(R (R Z5785 u56 56) u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3341,Z6752,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,(R Z7089 u7 7),(R u65 Z125 65)⟩,⟨Z1143,(R (R Z4715 u56 56) u120 120),Z1143,Z1143⟩,⟨Z1951,(R (R (R Z5412 u20 20) u56 56) u120 120),Z1951,Z1951⟩,⟨Z2777,Z6052,Z2777,Z2777⟩⟩,⟨⟨(R Z379 u16 16),Z3880,Z7308,(R Z379 u16 16)⟩,⟨Z1328,Z5058,Z1328,Z1328⟩,⟨(R Z2183 u108 108),Z5537,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3008,Z6238,Z3008,Z3008⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4250,Z7570,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z5179 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),(R (R Z5689 u56 56) u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3169 64),(R Z6510 u92 92),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z960 u20 20),Z4487,Z7810,(R Z960 u20 20)⟩,⟨Z1734,Z5292,Z1734,Z1734⟩,⟨(R u113 Z2550 113),(R (R Z5813 u56 56) u120 120),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3427,(R Z6837 u92 92),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3496,Z6927,(R u1 Z9 1)⟩,⟨(R Z1036 u92 92),Z4547,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),(R Z5324 u20 20),(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R u113 Z2612 113),(R (R Z5857 u56 56) u120 120),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3726,(R (R Z7126 u7 7) u92 92),(R Z190 u72 72)⟩,⟨Z1187,(R (R Z4790 u20 20) u72 72),Z1187,Z1187⟩,⟨(R Z1998 u35 35),(R (R Z5450 u56 56) u120 120),(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6102 u7 7),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u76 Z488 76),(R (R (R Z4035 u56 56) u72 72) u120 120),Z7338,(R u76 Z488 76)⟩,⟨Z1370,(R Z5087 u20 20),Z1370,Z1370⟩,⟨(R u44 Z2248 44),(R (R Z5577 u56 56) u120 120),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3038,Z6372,Z3038,Z3038⟩⟩,⟨⟨(R u80 Z759 80),Z4322,Z7610,(R u80 Z759 80)⟩,⟨(R u93 Z1529 93),Z5212,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2398 45),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3263,Z6614,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R Z6986 u92 92),(R u1 Z36 1)⟩,⟨Z1095,Z4615,Z1095,Z1095⟩,⟨(R u99 Z1848 99),(R Z5362 u20 20),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2668,Z5964,Z2668,Z2668⟩⟩,⟨⟨Z282,Z3795,Z7178,Z282⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z4818 u72 72) u103 103),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2067,Z5479,Z2067,Z2067⟩,⟨Z2965,(R Z6148 u7 7),Z2965,Z2965⟩⟩,⟨⟨(R Z533 u12 12),(R Z4158 u103 103),Z7489,(R Z533 u12 12)⟩,⟨(R Z1410 u92 92),(R (R Z5123 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2312 45),(R (R Z5621 u56 56) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z6432,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4374,Z7650,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1566 29),Z5232,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2494 49),Z5750,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3319,Z6704,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,(R Z7056 u7 7),(R u65 Z68 65)⟩,⟨Z1124,Z4667,Z1124,Z1124⟩,⟨Z1924,(R (R (R Z5386 u20 20) u56 56) u120 120),Z1924,Z1924⟩,⟨(R u113 Z2726 113),Z6012,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3853,Z7235,(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),(R (R (R (R Z4879 u56 56) u72 72) u103 103) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2140 44),Z5519,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2989,Z6194,Z2989,Z2989⟩⟩,⟨⟨Z554,Z4214,(R Z7517 u92 92),Z554⟩,⟨(R u29 Z1476 29),Z5152,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2329,Z5658,Z2329,Z2329⟩,⟨(R (R Z3100 u92 92) u128 128),Z6472,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z927,(R (R Z4454 u56 56) u120 120),(R Z7707 u92 92),Z927⟩,⟨(R u64 Z1624 64),Z5267,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2522,(R Z5793 u103 103),Z2522,Z2522⟩,⟨Z3355,Z6794,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3641,(R Z7099 u7 7),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1147,Z4723,Z1147,Z1147⟩,⟨Z1961,(R Z5416 u20 20),Z1961,Z1961⟩,⟨(R Z2781 u120 120),(R Z6060 u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3888,Z7314,(R u65 Z440 65)⟩,⟨Z1341,Z5064,Z1341,Z1341⟩,⟨Z2187,Z5541,Z2187,Z2187⟩,⟨Z3018,Z6248,Z3018,Z3018⟩⟩,⟨⟨(R Z694 u16 16),(R Z4262 u20 20),Z7575,(R Z694 u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z5187 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2361 109),Z5699,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3204,(R Z6524 u92 92),Z3204,Z3204⟩⟩,⟨⟨Z970,(R (R Z4499 u56 56) u120 120),Z7846,Z970⟩,⟨Z1749,(R (R Z5299 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u113 Z2554 113),(R Z5823 u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3452,Z6857,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,Z6954,(R u65 Z19 65)⟩,⟨(R Z1040 u92 92),Z4570,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u44 Z1829 44),(R (R (R Z5336 u20 20) u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2616 113),(R (R Z5864 u56 56) u120 120),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3733,(R Z7133 u7 7),(R u65 Z232 65)⟩,⟨Z1194,(R (R Z4796 u20 20) u72 72),Z1194,Z1194⟩,⟨(R (R Z2002 u7 7) u35 35),Z5458,(R (R Z2002 u7 7) u35 35),(R (R Z2002 u7 7) u35 35)⟩,⟨(R u113 Z2921 113),(R Z6118 u7 7),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4046 u72 72),(R Z7343 u92 92),(R u76 Z496 76)⟩,⟨Z1383,(R Z5094 u103 103),Z1383,Z1383⟩,⟨(R u44 Z2256 44),(R (R Z5581 u56 56) u120 120),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3044,Z6390,Z3044,Z3044⟩⟩,⟨⟨(R u80 Z807 80),(R Z4339 u103 103),Z7630,(R u80 Z807 80)⟩,⟨(R u93 Z1533 93),Z5217,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2420 109),(R (R Z5734 u56 56) u120 120),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3270 64),Z6656,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3563,Z6995,(R u1 Z40 1)⟩,⟨Z1105,(R Z4623 u103 103),Z1105,Z1105⟩,⟨Z1856,(R (R (R Z5369 u20 20) u56 56) u120 120),Z1856,Z1856⟩,⟨(R Z2675 u120 120),Z5980,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z292,Z3811,Z7207,Z292⟩,⟨Z1229,(R Z4825 u72 72),Z1229,Z1229⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z5490 u56 56) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2972,(R Z6156 u7 7),Z2972,Z2972⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4174 u56 56) u120 120),Z7495,(R Z537 u12 12)⟩,⟨Z1417,Z5133,Z1417,Z1417⟩,⟨(R u109 Z2316 109),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u44 Z3062 44),Z6440,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z883,Z4394,Z7664,Z883⟩,⟨(R u93 Z1580 93),Z5252,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),(R Z5766 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3325,Z6725,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z87,Z3613,(R Z7062 u7 7),Z87⟩,⟨Z1133,(R (R Z4679 u56 56) u120 120),Z1133,Z1133⟩,⟨Z1937,(R (R Z5394 u20 20) u103 103),Z1937,Z1937⟩,⟨Z2743,Z6020,Z2743,Z2743⟩⟩,⟨⟨Z365,Z3861,(R Z7242 u92 92),Z365⟩,⟨Z1309,(R (R (R Z4890 u56 56) u72 72) u120 120),Z1309,Z1309⟩,⟨Z2156,Z5527,Z2156,Z2156⟩,⟨Z2994,Z6210,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z593 76),Z4230,Z7541,(R u76 Z593 76)⟩,⟨(R u93 Z1485 93),(R Z5157 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),Z5666,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),Z6482,(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z933,Z4462,(R Z7725 u92 92),Z933⟩,⟨(R (R Z1654 u92 92) u128 128),(R Z5277 u103 103),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u49 Z2526 49),Z5800,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3375,Z6813,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3679,(R Z7105 u7 7),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1169 u7 7),Z4731,(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨Z1965,Z5421,Z1965,Z1965⟩,⟨Z2785,Z6071,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z3986 u20 20) u72 72),(R Z7321 u92 92),(R u65 Z452 65)⟩,⟨Z1353,(R (R Z5069 u56 56) u120 120),Z1353,Z1353⟩,⟨(R Z2215 u35 35),Z5549,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3023,Z6264,Z3023,Z3023⟩⟩,⟨⟨(R u80 Z710 80),(R Z4278 u20 20),(R Z7582 u92 92),(R u80 Z710 80)⟩,⟨(R u29 Z1501 29),Z5192,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2365 109),Z5705,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3208 u128 128),Z6546,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z986,Z4510,Z986,Z986⟩,⟨Z1755,Z5306,Z1755,Z1755⟩,⟨(R u113 Z2558 113),(R (R (R Z5832 u56 56) u103 103) u120 120),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3458,Z6876,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3530,Z6963,(R u65 Z24 65)⟩,⟨(R u29 Z1056 29),Z4587,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u44 Z1833 44),(R Z5349 u20 20),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2649 u56 56),(R (R Z5869 u56 56) u120 120),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z249,Z3756,(R Z7148 u7 7),Z249⟩,⟨Z1198,(R Z4804 u72 72),Z1198,Z1198⟩,⟨Z2032,Z5463,Z2032,Z2032⟩,⟨(R u113 Z2934 113),(R Z6124 u7 7),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4130,Z7356,(R u76 Z500 76)⟩,⟨Z1401,Z5101,Z1401,Z1401⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5593,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3048,(R Z6406 u92 92),Z3048,Z3048⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z4355 u56 56) u120 120),(R Z7638 u92 92),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1552,Z5221,Z1552,Z1552⟩,⟨(R u64 (R u44 Z2441 44) 64),(R (R Z5739 u56 56) u120 120),(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,⟨(R u64 Z3277 64),Z6676,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R Z7040 u7 7),(R u1 Z44 1)⟩,⟨Z1112,(R Z4639 u103 103),Z1112,Z1112⟩,⟨(R Z1870 u108 108),(R Z5373 u20 20),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2679 u120 120),(R Z5986 u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R Z296 u72 72),Z3818,Z7219,(R Z296 u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R (R Z4845 u56 56) u72 72) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u109 Z2110 109),(R (R Z5503 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2978,Z6178,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z542 76),Z4186,Z7502,(R u76 Z542 76)⟩,⟨(R (R Z1438 u12 12) u20 20),Z5141,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2320 109),(R (R Z5643 u56 56) u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3067,(R Z6450 u92 92),Z3067,Z3067⟩⟩,⟨⟨Z908,Z4410,Z7683,Z908⟩,⟨(R u93 Z1590 93),Z5258,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2510 113),(R (R Z5779 u56 56) u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3333,(R Z6738 u7 7),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3617,(R Z7066 u7 7),(R u1 Z102 1)⟩,⟨Z1138,Z4706,Z1138,Z1138⟩,⟨Z1946,(R (R (R Z5404 u20 20) u56 56) u120 120),Z1946,Z1946⟩,⟨(R Z2757 u56 56),Z6035,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z374 u7 7) u16 16),Z3874,Z7278,(R (R Z374 u7 7) u16 16)⟩,⟨Z1321,(R (R (R Z4898 u56 56) u72 72) u120 120),Z1321,Z1321⟩,⟨Z2179,Z5533,Z2179,Z2179⟩,⟨Z2998,Z6220,Z2998,Z2998⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4239 u56 56) u120 120),Z7552,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),(R Z5171 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2337 45),(R (R Z5676 u56 56) u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6494 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z954,Z4478,Z7754,Z954⟩,⟨Z1712,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2530 49),Z5808,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3399,Z6826,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3684,(R Z7112 u7 7),(R (R Z166 u12 12) u20 20)⟩,⟨Z1177,(R Z4775 u72 72),Z1177,Z1177⟩,⟨Z1969,(R (R Z5427 u56 56) u120 120),Z1969,Z1969⟩,⟨Z2807,Z6082,Z2807,Z2807⟩⟩,⟨⟨Z466,(R Z4002 u72 72),Z7327,Z466⟩,⟨(R Z1357 u92 92),(R Z5076 u20 20),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u99 Z2232 99),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3029,Z6284,Z3029,Z3029⟩⟩,⟨⟨Z722,(R (R (R Z4297 u20 20) u56 56) u120 120),Z7591,Z722⟩,⟨(R u29 Z1505 29),(R Z5197 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2384 45),(R Z5717 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3237,Z6556,Z3237,Z3237⟩⟩,⟨⟨Z1019,(R Z4523 u103 103),Z1019,Z1019⟩,⟨(R Z1761 u97 97),Z5311,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2579 49),(R (R Z5839 u56 56) u120 120),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3464,Z6903,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,Z6920,(R u1 Z5 1)⟩,⟨Z1028,(R (R Z4539 u56 56) u120 120),Z1028,Z1028⟩,⟨(R u99 Z1811 99),(R Z5318 u20 20),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u113 Z2603 113),Z5851,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3719,(R (R Z7120 u7 7) u92 92),(R u76 Z182 76)⟩,⟨Z1182,(R (R Z4785 u20 20) u72 72),Z1182,Z1182⟩,⟨Z1975,Z5440,Z1975,Z1975⟩,⟨(R Z2835 u120 120),Z6092,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4030 u72 72),Z7333,(R Z483 u12 12)⟩,⟨Z1367,(R Z5083 u20 20),Z1367,Z1367⟩,⟨(R u44 Z2244 44),(R (R Z5573 u56 56) u120 120),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3034,(R Z6358 u92 92),Z3034,Z3034⟩⟩,⟨⟨(R (R Z748 u7 7) u16 16),Z4314,Z7607,(R (R Z748 u7 7) u16 16)⟩,⟨(R u29 Z1510 29),Z5208,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2395 45),(R Z5725 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3260 u128 128),Z6606,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,Z6979,(R u65 Z31 65)⟩,⟨(R u93 Z1082 93),(R (R Z4606 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1838 44),(R Z5358 u20 20),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2654 u20 20) u56 56),(R Z5958 u7 7),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨Z270,Z3774,(R Z7168 u7 7),Z270⟩,⟨Z1204,(R Z4814 u72 72),Z1204,Z1204⟩,⟨Z2043,Z5476,Z2043,Z2043⟩,⟨Z2959,(R Z6132 u7 7),Z2959,Z2959⟩⟩,⟨⟨Z524,Z4147,Z7373,Z524⟩,⟨(R Z1407 u92 92),(R (R Z5111 u56 56) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2302 45),(R (R Z5604 u56 56) u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3054,Z6420,Z3054,Z3054⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4366,Z7646,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1557 29),Z5229,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),(R (R Z5747 u56 56) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 (R Z3289 u56 56) 64),Z6684,(R u64 (R Z3289 u56 56) 64),(R u64 (R Z3289 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3583,(R Z7047 u7 7),(R u65 Z65 65)⟩,⟨Z1119,(R (R Z4658 u56 56) u120 120),Z1119,Z1119⟩,⟨(R u109 Z1906 109),(R Z5379 u20 20),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),Z6000,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z343,Z3847,Z7232,Z343⟩,⟨(R u93 Z1281 93),(R Z4865 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2133 u97 97),Z5511,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2986,Z6188,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z547 76),Z4202,Z7509,(R u76 Z547 76)⟩,⟨(R u29 Z1473 29),Z5147,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),Z5650,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u44 Z3072 44),Z6462,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z924,Z4422,(R Z7694 u92 92),Z924⟩,⟨(R u93 Z1595 93),Z5263,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2517 113),Z5786,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3351,Z6759,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R Z7095 u7 7),(R u65 Z126 65)⟩,⟨Z1144,(R (R Z4718 u56 56) u120 120),Z1144,Z1144⟩,⟨Z1953,(R (R (R Z5413 u20 20) u56 56) u120 120),Z1953,Z1953⟩,⟨Z2778,Z6054,Z2778,Z2778⟩⟩,⟨⟨Z406,Z3881,(R Z7309 u92 92),Z406⟩,⟨Z1329,Z5059,Z1329,Z1329⟩,⟨(R Z2184 u108 108),(R (R Z5538 u56 56) u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3009,Z6242,Z3009,Z3009⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4251,Z7572,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),(R (R Z5183 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2358 109),Z5690,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3183,(R Z6512 u92 92),Z3183,Z3183⟩⟩,⟨⟨Z962,Z4491,Z7834,Z962⟩,⟨Z1735,(R (R Z5294 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2551 113),Z5814,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3428,Z6840,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3498,Z6947,(R u1 Z10 1)⟩,⟨(R Z1037 u92 92),Z4550,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z5329 u20 20),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R (R Z5858 u56 56) u120 120),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3729,(R Z7129 u7 7),(R u65 Z221 65)⟩,⟨Z1190,(R (R (R Z4791 u20 20) u72 72) u103 103),Z1190,Z1190⟩,⟨(R (R Z1999 u7 7) u35 35),Z5451,(R (R Z1999 u7 7) u35 35),(R (R Z1999 u7 7) u35 35)⟩,⟨(R Z2839 u103 103),(R Z6106 u7 7),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4038 u72 72),Z7339,(R u76 Z489 76)⟩,⟨Z1374,Z5090,Z1374,Z1374⟩,⟨(R u44 Z2250 44),Z5578,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3041,Z6378,Z3041,Z3041⟩⟩,⟨⟨Z776,Z4326,Z7618,Z776⟩,⟨(R u93 Z1530 93),Z5213,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),(R Z5731 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3265 64),Z6616,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,(R Z6987 u92 92),(R u1 Z37 1)⟩,⟨Z1096,Z4618,Z1096,Z1096⟩,⟨(R u99 Z1850 99),(R Z5364 u20 20),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2669,Z5968,Z2669,Z2669⟩⟩,⟨⟨Z283,Z3797,Z7182,Z283⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z4819 u72 72),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5480,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2967,(R Z6150 u7 7),Z2967,Z2967⟩⟩,⟨⟨(R Z534 u12 12),(R Z4159 u103 103),(R Z7490 u92 92),(R Z534 u12 12)⟩,⟨(R Z1411 u92 92),Z5124,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2313 109),Z5622,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3059 64),Z6434,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4378,Z7661,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),Z5233,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2496 49),Z5752,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3320,(R Z6713 u7 7),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,(R (R Z7057 u7 7) u92 92),(R u65 Z69 65)⟩,⟨Z1125,Z4670,Z1125,Z1125⟩,⟨Z1931,(R Z5387 u20 20),Z1931,Z1931⟩,⟨Z2731,Z6014,Z2731,Z2731⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3854,Z7236,(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),(R (R Z4882 u72 72) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2150 44),Z5522,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2990,Z6196,Z2990,Z2990⟩⟩,⟨⟨Z557,Z4218,Z7523,Z557⟩,⟨(R u29 Z1477 29),(R (R Z5153 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),(R (R Z5659 u56 56) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),Z6474,(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z930,(R (R Z4455 u56 56) u120 120),(R Z7709 u92 92),Z930⟩,⟨(R Z1627 u16 16),Z5270,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2523 49),(R Z5795 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3357,Z6798,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3671,(R Z7101 u7 7),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1148,Z4726,Z1148,Z1148⟩,⟨Z1962,(R Z5417 u20 20),Z1962,Z1962⟩,⟨(R Z2782 u120 120),Z6062,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3889,Z7315,(R u65 Z441 65)⟩,⟨Z1342,(R Z5065 u103 103),Z1342,Z1342⟩,⟨(R Z2188 u108 108),Z5544,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3019,(R Z6252 u92 92),Z3019,Z3019⟩⟩,⟨⟨(R Z695 u16 16),(R Z4266 u20 20),Z7576,(R Z695 u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z5188 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2362 109),(R (R Z5702 u56 56) u120 120),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3205 u128 128),(R Z6528 u92 92),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z971,Z4502,Z7849,Z971⟩,⟨Z1750,Z5300,Z1750,Z1750⟩,⟨(R u113 Z2555 113),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3454,Z6858,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,Z6956,(R u65 Z20 65)⟩,⟨(R Z1041 u92 92),(R (R Z4573 u56 56) u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1830,(R Z5337 u20 20),Z1830,Z1830⟩,⟨(R u113 (R u99 Z2617 99) 113),(R (R Z5865 u56 56) u120 120),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3735,(R Z7135 u7 7),(R u65 Z233 65)⟩,⟨Z1195,(R (R Z4798 u20 20) u72 72),Z1195,Z1195⟩,⟨(R (R Z2003 u7 7) u35 35),Z5459,(R (R Z2003 u7 7) u35 35),(R (R Z2003 u7 7) u35 35)⟩,⟨(R u113 Z2927 113),(R Z6120 u7 7),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4047 u72 72),(R Z7345 u92 92),(R u76 Z497 76)⟩,⟨Z1384,Z5097,Z1384,Z1384⟩,⟨(R u44 Z2259 44),(R (R Z5582 u56 56) u120 120),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3045,Z6402,Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4342,(R Z7633 u92 92),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1534 93),(R (R Z5218 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2421 109),Z5735,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3271 64),Z6660,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,Z7010,(R u1 Z41 1)⟩,⟨Z1107,(R Z4627 u103 103),Z1107,Z1107⟩,⟨Z1857,(R Z5370 u20 20),Z1857,Z1857⟩,⟨(R Z2676 u120 120),Z5982,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z293,Z3813,Z7209,Z293⟩,⟨Z1232,(R (R (R Z4834 u56 56) u72 72) u120 120),Z1232,Z1232⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5495 u56 56) u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2973,(R Z6160 u7 7),Z2973,Z2973⟩⟩,⟨⟨Z538,(R (R Z4175 u56 56) u120 120),Z7496,Z538⟩,⟨Z1420,(R (R Z5134 u56 56) u120 120),Z1420,Z1420⟩,⟨(R u109 Z2317 109),(R Z5629 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z6442,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨(R Z904 u20 20),Z4402,Z7665,(R Z904 u20 20)⟩,⟨(R u93 Z1581 93),Z5253,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),(R Z5767 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3326,(R Z6735 u7 7),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3614,(R Z7063 u7 7),Z88⟩,⟨Z1134,Z4683,Z1134,Z1134⟩,⟨Z1940,(R (R (R Z5399 u20 20) u56 56) u120 120),Z1940,Z1940⟩,⟨Z2754,Z6024,Z2754,Z2754⟩⟩,⟨⟨Z366,Z3866,(R Z7243 u92 92),Z366⟩,⟨Z1310,(R Z4891 u72 72),Z1310,Z1310⟩,⟨Z2161,(R (R Z5528 u56 56) u120 120),Z2161,Z2161⟩,⟨Z2995,Z6212,Z2995,Z2995⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4231,Z7542,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1486 93),(R (R Z5161 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),(R (R Z5668 u56 56) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6484,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z934,Z4466,(R Z7730 u92 92),Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5281 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),Z5801,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3392,Z6819,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3680,(R (R Z7107 u7 7) u92 92),(R Z163 u12 12)⟩,⟨(R Z1172 u7 7),(R (R (R Z4764 u56 56) u72 72) u120 120),(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z1966,Z5422,Z1966,Z1966⟩,⟨(R Z2786 u120 120),Z6072,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z455,(R Z3990 u72 72),Z7322,Z455⟩,⟨(R Z1354 u92 92),Z5071,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u99 Z2229 99),Z5554,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3024,Z6272,Z3024,Z3024⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4282 u20 20) u103 103),(R Z7584 u92 92),(R u80 Z711 80)⟩,⟨(R u29 Z1502 29),(R Z5193 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2381,Z5706,Z2381,Z2381⟩,⟨Z3209,Z6548,Z3209,Z3209⟩⟩,⟨⟨Z988,Z4518,Z988,Z988⟩,⟨Z1756,(R (R Z5307 u56 56) u120 120),Z1756,Z1756⟩,⟨Z2575,(R (R (R Z5833 u56 56) u103 103) u120 120),Z2575,Z2575⟩,⟨Z3460,(R Z6889 u7 7),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,Z6966,(R u65 Z25 65)⟩,⟨(R u29 Z1057 29),(R Z4590 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1834,(R Z5352 u20 20),Z1834,Z1834⟩,⟨(R (R Z2650 u20 20) u56 56),(R (R Z5870 u56 56) u120 120),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨Z261,Z3763,(R Z7149 u7 7),Z261⟩,⟨Z1199,(R (R (R Z4809 u56 56) u72 72) u120 120),Z1199,Z1199⟩,⟨Z2034,Z5464,Z2034,Z2034⟩,⟨(R u113 Z2939 113),(R (R Z6126 u7 7) u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z501 76),Z4134,Z7358,(R u76 Z501 76)⟩,⟨Z1402,Z5104,Z1402,Z1402⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R Z5594 u56 56) u120 120),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3049,(R Z6408 u92 92),Z3049,Z3049⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4358,(R Z7639 u92 92),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1553,Z5224,Z1553,Z1553⟩,⟨(R u64 (R u44 Z2452 44) 64),Z5740,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨(R u64 Z3280 64),Z6680,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R Z7041 u7 7),(R u1 Z45 1)⟩,⟨Z1114,(R Z4643 u103 103),Z1114,Z1114⟩,⟨Z1871,(R (R Z5374 u20 20) u103 103),Z1871,Z1871⟩,⟨(R Z2680 u120 120),(R Z5988 u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R Z297 u72 72),Z3821,Z7221,(R Z297 u72 72)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R (R Z4855 u56 56) u72 72) u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u109 Z2115 109),(R (R Z5504 u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2979,Z6182,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z543 76),Z4187,Z7504,(R u76 Z543 76)⟩,⟨(R (R Z1439 u12 12) u20 20),Z5142,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2321 109),Z5644,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u44 Z3068 44),(R Z6451 u92 92),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z920,Z4414,Z7685,Z920⟩,⟨(R u93 Z1591 93),Z5259,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2511 113),Z5780,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3335,(R Z6740 u7 7),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R Z7083 u7 7),(R u65 Z115 65)⟩,⟨Z1139,(R (R Z4710 u56 56) u120 120),Z1139,Z1139⟩,⟨Z1947,(R (R (R Z5408 u20 20) u56 56) u120 120),Z1947,Z1947⟩,⟨Z2768,Z6036,Z2768,Z2768⟩⟩,⟨⟨(R (R Z375 u7 7) u16 16),Z3875,Z7280,(R (R Z375 u7 7) u16 16)⟩,⟨Z1322,(R (R (R Z4899 u56 56) u72 72) u120 120),Z1322,Z1322⟩,⟨Z2180,(R Z5534 u103 103),Z2180,Z2180⟩,⟨Z2999,Z6222,Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4242,Z7559,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),Z5173,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2338 45),(R Z5680 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6496 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4482 u103 103),Z7761,(R Z957 u20 20)⟩,⟨Z1723,(R Z5289 u103 103),Z1723,Z1723⟩,⟨(R u49 Z2531 49),Z5810,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3413,Z6827,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3688,(R Z7114 u7 7),(R (R Z167 u12 12) u20 20)⟩,⟨Z1178,(R (R (R Z4780 u56 56) u72 72) u120 120),Z1178,Z1178⟩,⟨Z1971,Z5429,Z1971,Z1971⟩,⟨(R Z2809 u56 56),Z6084,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z476,(R Z4006 u72 72),Z7328,Z476⟩,⟨Z1358,(R Z5077 u20 20),Z1358,Z1358⟩,⟨(R u99 Z2233 99),Z5566,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3030,Z6288,Z3030,Z3030⟩⟩,⟨⟨Z724,(R (R (R Z4298 u20 20) u56 56) u120 120),Z7592,Z724⟩,⟨(R u29 Z1506 29),(R (R Z5200 u20 20) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),Z5718,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3254,Z6558,Z3254,Z3254⟩⟩,⟨⟨Z1021,Z4526,Z1021,Z1021⟩,⟨(R Z1762 u97 97),(R Z5313 u20 20),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2586 49),(R (R Z5843 u56 56) u120 120),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3465,Z6905,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3493,Z6922,(R u1 Z6 1)⟩,⟨Z1031,Z4543,Z1031,Z1031⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),(R Z5320 u20 20),(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R (R Z5853 u56 56) u120 120),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z183,Z3722,(R (R Z7122 u7 7) u92 92),Z183⟩,⟨Z1184,(R (R Z4788 u20 20) u72 72),Z1184,Z1184⟩,⟨Z1976,Z5442,Z1976,Z1976⟩,⟨(R (R Z2836 u103 103) u120 120),Z6094,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4031 u72 72),Z7335,(R Z485 u12 12)⟩,⟨Z1368,(R (R (R Z5084 u20 20) u56 56) u120 120),Z1368,Z1368⟩,⟨(R u44 Z2245 44),Z5574,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3035,Z6362,Z3035,Z3035⟩⟩,⟨⟨(R u80 Z755 80),Z4318,Z7608,(R u80 Z755 80)⟩,⟨(R u93 Z1527 93),Z5209,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2396 45),(R Z5726 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3261 u128 128),Z6608,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3542,(R Z6982 u92 92),(R (R u65 Z34 65) u97 97)⟩,⟨(R u93 Z1083 93),(R (R Z4607 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u99 Z1845 99),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2662,(R Z5960 u7 7),Z2662,Z2662⟩⟩,⟨⟨Z272,Z3793,Z7175,Z272⟩,⟨Z1209,(R Z4816 u72 72),Z1209,Z1209⟩,⟨Z2045,(R (R Z5477 u56 56) u120 120),Z2045,Z2045⟩,⟨Z2962,(R Z6138 u7 7),Z2962,Z2962⟩⟩,⟨⟨Z529,Z4154,Z7383,Z529⟩,⟨(R Z1408 u92 92),Z5113,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2303 45),(R (R Z5613 u56 56) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u44 Z3055 44),Z6426,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4367,Z7647,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1564 29),Z5230,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2492 49),(R (R Z5748 u56 56) u120 120),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3317,Z6692,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3585,(R Z7054 u7 7),(R u65 Z66 65)⟩,⟨Z1121,(R (R Z4659 u56 56) u120 120),Z1121,Z1121⟩,⟨(R u109 Z1917 109),(R Z5383 u20 20),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2719 113),Z6006,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3848,Z7233,(R Z347 u72 72)⟩,⟨(R u93 Z1286 93),(R (R (R Z4872 u56 56) u72 72) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,Z5516,Z2136,Z2136⟩,⟨Z2987,(R Z6190 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z548 76),Z4206,Z7510,(R u76 Z548 76)⟩,⟨(R u29 Z1474 29),(R Z5149 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),Z5651,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3080,Z6464,Z3080,Z3080⟩⟩,⟨⟨Z925,Z4434,(R Z7695 u92 92),Z925⟩,⟨Z1604,(R (R Z5264 u56 56) u120 120),Z1604,Z1604⟩,⟨(R u113 Z2519 113),Z5787,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3352,Z6774,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3637,(R (R Z7096 u7 7) u92 92),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1145,(R (R Z4719 u56 56) u120 120),Z1145,Z1145⟩,⟨Z1954,(R (R (R Z5414 u20 20) u56 56) u120 120),Z1954,Z1954⟩,⟨Z2779,Z6055,Z2779,Z2779⟩⟩,⟨⟨(R u1 Z408 1),Z3885,Z7310,(R u1 Z408 1)⟩,⟨Z1330,Z5062,Z1330,Z1330⟩,⟨(R Z2185 u108 108),Z5539,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3012,Z6244,Z3012,Z3012⟩⟩,⟨⟨Z671,(R Z4254 u20 20),Z7573,Z671⟩,⟨(R u93 Z1495 93),Z5184,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),(R (R Z5694 u56 56) u120 120),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3201,(R Z6516 u92 92),Z3201,Z3201⟩⟩,⟨⟨Z967,Z4494,Z7835,Z967⟩,⟨Z1736,Z5295,Z1736,Z1736⟩,⟨(R u113 Z2552 113),Z5816,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3430,Z6842,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3500,(R Z6948 u92 92),(R u1 Z11 1)⟩,⟨Z1038,Z4551,Z1038,Z1038⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),(R Z5330 u20 20),(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R u113 Z2614 113),(R (R Z5859 u56 56) u120 120),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3730,(R Z7131 u7 7),(R u65 Z226 65)⟩,⟨Z1191,(R (R Z4792 u20 20) u72 72),Z1191,Z1191⟩,⟨(R (R Z2000 u7 7) u35 35),(R Z5456 u103 103),(R (R Z2000 u7 7) u35 35),(R (R Z2000 u7 7) u35 35)⟩,⟨Z2893,(R Z6108 u7 7),Z2893,Z2893⟩⟩,⟨⟨Z491,(R Z4042 u72 72),Z7340,Z491⟩,⟨Z1380,Z5092,Z1380,Z1380⟩,⟨(R u44 Z2253 44),Z5579,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3042,Z6382,Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4334,Z7621,(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1531 93),(R Z5214 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2411 109),Z5732,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3267 64),Z6620,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,(R Z6990 u92 92),(R u1 Z38 1)⟩,⟨Z1098,Z4619,Z1098,Z1098⟩,⟨(R u99 Z1851 99),(R (R Z5365 u20 20) u103 103),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2670,Z5974,Z2670,Z2670⟩⟩,⟨⟨Z290,Z3799,Z7202,Z290⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R (R Z4822 u56 56) u72 72) u120 120),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z5484 u56 56) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2969,(R Z6152 u7 7),Z2969,Z2969⟩⟩,⟨⟨(R Z535 u12 12),Z4162,Z7491,(R Z535 u12 12)⟩,⟨Z1412,Z5126,Z1412,Z1412⟩,⟨(R u109 Z2314 109),Z5624,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u44 Z3060 44),Z6436,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4379,Z7662,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1568 29),Z5242,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2497 49),(R (R Z5757 u56 56) u120 120),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3322,Z6719,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3594,(R Z7058 u7 7),(R u65 Z70 65)⟩,⟨Z1127,(R (R Z4677 u56 56) u120 120),Z1127,Z1127⟩,⟨Z1934,(R Z5389 u20 20),Z1934,Z1934⟩,⟨Z2734,Z6016,Z2734,Z2734⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3855,(R Z7238 u92 92),(R (R Z351 u72 72) u103 103)⟩,⟨Z1304,(R (R (R Z4885 u56 56) u72 72) u120 120),Z1304,Z1304⟩,⟨(R u44 Z2151 44),Z5525,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2991,Z6202,Z2991,Z2991⟩⟩,⟨⟨Z564,Z4226,Z7527,Z564⟩,⟨(R u29 Z1483 29),Z5155,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2331 45),Z5660,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3102 u92 92) u108 108),Z6476,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z931,Z4458,(R Z7710 u92 92),Z931⟩,⟨(R u80 Z1640 80),(R (R Z5273 u56 56) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2524 49),Z5797,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,Z6801,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3672,(R Z7102 u7 7),Z141⟩,⟨Z1149,Z4727,Z1149,Z1149⟩,⟨Z1963,Z5418,Z1963,Z1963⟩,⟨(R Z2783 u120 120),Z6064,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z3890,Z7316,(R u65 Z446 65)⟩,⟨Z1343,Z5067,Z1343,Z1343⟩,⟨Z2189,Z5545,Z2189,Z2189⟩,⟨Z3020,Z6254,Z3020,Z3020⟩⟩,⟨⟨Z696,(R Z4270 u20 20),(R Z7578 u92 92),Z696⟩,⟨(R u93 Z1499 93),(R (R Z5189 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2363 109),(R (R Z5703 u56 56) u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3206 u128 128),Z6538,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z979,Z4503,Z979,Z979⟩,⟨Z1751,(R (R Z5303 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u113 Z2556 113),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3455,Z6869,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,Z6959,(R u65 Z21 65)⟩,⟨Z1042,(R (R Z4575 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1831,(R Z5345 u20 20),Z1831,Z1831⟩,⟨Z2628,Z5867,Z2628,Z2628⟩⟩,⟨⟨Z244,Z3738,(R Z7146 u7 7),Z244⟩,⟨Z1196,(R Z4800 u72 72),Z1196,Z1196⟩,⟨Z2030,(R (R Z5460 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u113 Z2928 113),(R Z6122 u7 7),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z498 76),Z4122,(R Z7347 u92 92),(R u76 Z498 76)⟩,⟨Z1386,(R (R Z5098 u56 56) u120 120),Z1386,Z1386⟩,⟨(R u44 (R Z2264 u12 12) 44),(R (R Z5583 u56 56) u120 120),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3046,Z6403,Z3046,Z3046⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4350,(R Z7635 u92 92),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1535 93),Z5219,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2424 109),Z5737,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 Z3274 64),Z6664,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,Z7013,(R u1 Z42 1)⟩,⟨Z1108,(R (R (R Z4634 u56 56) u103 103) u120 120),Z1108,Z1108⟩,⟨Z1860,(R Z5371 u20 20),Z1860,Z1860⟩,⟨(R Z2677 u120 120),Z5983,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z294 u72 72),Z3814,Z7215,(R Z294 u72 72)⟩,⟨Z1238,(R Z4835 u72 72),Z1238,Z1238⟩,⟨Z2083,(R (R Z5499 u56 56) u120 120),Z2083,Z2083⟩,⟨Z2975,(R Z6164 u7 7),Z2975,Z2975⟩⟩,⟨⟨(R u76 Z539 76),Z4178,Z7497,(R u76 Z539 76)⟩,⟨Z1426,Z5138,Z1426,Z1426⟩,⟨(R u109 Z2318 109),(R (R Z5634 u56 56) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3065 64),Z6444,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4406 u56 56) u120 120),Z7676,(R Z906 u20 20)⟩,⟨(R u93 Z1582 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),(R (R Z5770 u56 56) u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3328,(R Z6736 u7 7),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,(R Z7064 u7 7),(R u1 Z90 1)⟩,⟨Z1135,(R (R Z4694 u56 56) u120 120),Z1135,Z1135⟩,⟨Z1943,(R Z5400 u20 20),Z1943,Z1943⟩,⟨(R Z2755 u56 56),(R Z6030 u7 7),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z369,Z3868,Z7251,Z369⟩,⟨Z1315,(R (R (R Z4894 u56 56) u72 72) u120 120),Z1315,Z1315⟩,⟨Z2170,Z5530,Z2170,Z2170⟩,⟨Z2996,Z6216,Z2996,Z2996⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4234,Z7543,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1487 93),Z5162,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2335 45),Z5669,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6486,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z936,Z4470,Z7742,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5282,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z5803 u56 56) u120 120),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3393,Z6821,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3682,(R Z7108 u7 7),(R Z164 u20 20)⟩,⟨(R Z1173 u7 7),(R Z4765 u72 72),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z1967,Z5424,Z1967,Z1967⟩,⟨Z2787,Z6078,Z2787,Z2787⟩⟩,⟨⟨Z459,(R Z3994 u72 72),Z7324,Z459⟩,⟨(R Z1355 u92 92),Z5072,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u99 Z2230 99),(R (R Z5555 u56 56) u120 120),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3026,Z6276,Z3026,Z3026⟩⟩,⟨⟨(R u80 Z712 80),(R Z4286 u20 20),(R Z7586 u92 92),(R u80 Z712 80)⟩,⟨(R u29 Z1503 29),(R Z5194 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,(R Z5709 u103 103),Z2382,Z2382⟩,⟨Z3211,Z6552,Z3211,Z3211⟩⟩,⟨⟨Z1016,Z4519,Z1016,Z1016⟩,⟨(R Z1759 u97 97),(R (R Z5308 u56 56) u120 120),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2576 49),(R (R (R Z5834 u56 56) u103 103) u120 120),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3462,(R (R Z6890 u7 7) u92 92),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3533,(R Z6971 u92 92),(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),(R Z4591 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1835 44),(R Z5353 u20 20),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z5871 u56 56) u120 120),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z262,Z3765,(R Z7150 u7 7),Z262⟩,⟨Z1200,(R Z4810 u72 72),Z1200,Z1200⟩,⟨Z2035,(R (R Z5469 u56 56) u120 120),Z2035,Z2035⟩,⟨Z2942,(R (R Z6127 u7 7) u92 92),Z2942,Z2942⟩⟩,⟨⟨Z504,Z4138,Z7359,Z504⟩,⟨Z1403,Z5108,Z1403,Z1403⟩,⟨(R u45 Z2297 45),(R Z5600 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3050,Z6410,Z3050,Z3050⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4359,(R Z7640 u92 92),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1554 29),Z5225,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2470 80),(R (R Z5743 u56 56) u120 120),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 Z3283 64),Z6681,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,(R (R Z7042 u7 7) u92 92),(R u65 Z62 65)⟩,⟨Z1116,(R Z4647 u103 103),Z1116,Z1116⟩,⟨(R u45 Z1873 45),(R Z5375 u20 20),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2682 49),Z5990,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z298,Z3823,Z7223,Z298⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z4861 u72 72),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u109 Z2116 109),(R (R Z5505 u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2983,Z6184,Z2983,Z2983⟩⟩,⟨⟨(R u76 Z544 76),(R Z4190 u20 20),Z7506,(R u76 Z544 76)⟩,⟨(R u29 Z1468 29),Z5143,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),(R (R Z5647 u56 56) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u44 Z3069 44) 64),(R Z6452 u92 92),(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨Z921,Z4415,(R Z7689 u92 92),Z921⟩,⟨(R u93 Z1592 93),(R Z5260 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2512 113),(R (R Z5783 u56 56) u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3337,(R Z6742 u7 7),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R Z7085 u7 7),(R u65 Z117 65)⟩,⟨Z1140,(R (R Z4711 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1948,(R Z5409 u20 20),Z1948,Z1948⟩,⟨Z2769,Z6046,Z2769,Z2769⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),Z3878,Z7285,(R (R Z377 u7 7) u16 16)⟩,⟨Z1323,(R (R (R Z4900 u56 56) u72 72) u120 120),Z1323,Z1323⟩,⟨Z2181,Z5535,Z2181,Z2181⟩,⟨Z3005,Z6226,Z3005,Z3005⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4246,(R Z7567 u92 92),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),(R (R Z5174 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2339 45),(R Z5682 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6502 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z958 u20 20),(R Z4483 u103 103),Z7803,(R Z958 u20 20)⟩,⟨Z1730,(R Z5290 u103 103),Z1730,Z1730⟩,⟨(R u49 Z2532 49),(R (R Z5811 u56 56) u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3417,(R Z6834 u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3710,(R Z7115 u7 7),(R u76 Z175 76)⟩,⟨Z1179,(R Z4782 u72 72),Z1179,Z1179⟩,⟨Z1972,Z5430,Z1972,Z1972⟩,⟨Z2828,Z6086,Z2828,Z2828⟩⟩,⟨⟨Z478,(R Z4007 u72 72),Z7329,Z478⟩,⟨(R Z1359 u92 92),(R (R Z5080 u20 20) u103 103),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u99 Z2235 99),Z5567,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3031,Z6350,Z3031,Z3031⟩⟩,⟨⟨(R (R Z745 u7 7) u16 16),(R Z4302 u20 20),Z7593,(R (R Z745 u7 7) u16 16)⟩,⟨(R u29 Z1507 29),(R (R (R Z5204 u20 20) u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),Z5719,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3255,Z6560,Z3255,Z3255⟩⟩,⟨⟨Z1022,Z4527,Z1022,Z1022⟩,⟨(R Z1763 u97 97),(R Z5314 u20 20),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2588 49),(R (R Z5847 u56 56) u120 120),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3467,Z6909,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,Z6924,(R u1 Z8 1)⟩,⟨Z1034,Z4546,Z1034,Z1034⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R (R Z5323 u20 20) u56 56) u120 120),(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R u113 Z2605 113),Z5856,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3725,(R (R Z7125 u7 7) u92 92),(R u76 Z187 76)⟩,⟨Z1186,(R (R Z4789 u20 20) u72 72),Z1186,Z1186⟩,⟨Z1980,Z5445,Z1980,Z1980⟩,⟨(R (R Z2837 u103 103) u120 120),Z6096,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u76 Z486 76),(R (R (R Z4034 u56 56) u72 72) u120 120),Z7337,(R u76 Z486 76)⟩,⟨Z1369,(R Z5085 u20 20),Z1369,Z1369⟩,⟨(R u44 Z2247 44),Z5575,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3037,Z6370,Z3037,Z3037⟩⟩,⟨⟨(R u80 Z758 80),Z4319,Z7609,(R u80 Z758 80)⟩,⟨(R u93 Z1528 93),Z5211,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2397 45),(R Z5727 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3262 u128 128),Z6612,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3543,(R Z6984 u92 92),Z35⟩,⟨Z1091,Z4611,Z1091,Z1091⟩,⟨(R u99 Z1847 99),(R Z5360 u20 20),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2663,Z5962,Z2663,Z2663⟩⟩,⟨⟨Z281,Z3794,Z7176,Z281⟩,⟨Z1215,(R Z4817 u72 72),Z1215,Z1215⟩,⟨Z2048,Z5478,Z2048,Z2048⟩,⟨Z2964,(R Z6146 u7 7),Z2964,Z2964⟩⟩,⟨⟨Z531,Z4155,Z7390,Z531⟩,⟨(R Z1409 u92 92),Z5122,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2306 45),Z5620,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3056,Z6428,Z3056,Z3056⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4370,Z7648,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1565 29),(R (R Z5231 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2493 49),(R (R Z5749 u56 56) u120 120),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3318,Z6696,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3586,(R Z7055 u7 7),(R u65 Z67 65)⟩,⟨Z1122,Z4663,Z1122,Z1122⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z5385 u20 20),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2720 113),Z6008,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3850,Z7234,(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1287 93),(R Z4873 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2138 44),(R (R Z5517 u56 56) u120 120),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2988,(R Z6192 u92 92),Z2988,Z2988⟩⟩,⟨⟨Z551,Z4210,(R Z7514 u92 92),Z551⟩,⟨(R u29 Z1475 29),Z5151,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2328 109),Z5652,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6470,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z926,Z4450,(R Z7706 u92 92),Z926⟩,⟨Z1606,Z5266,Z1606,Z1606⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3353,Z6776,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,(R Z7097 u7 7),(R u65 Z128 65)⟩,⟨Z1146,Z4722,Z1146,Z1146⟩,⟨Z1957,(R Z5415 u20 20),Z1957,Z1957⟩,⟨Z2780,(R Z6058 u92 92),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z434 65),Z3887,Z7312,(R u65 Z434 65)⟩,⟨Z1332,Z5063,Z1332,Z1332⟩,⟨(R Z2186 u108 108),Z5540,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3015,Z6246,Z3015,Z3015⟩⟩,⟨⟨(R Z692 u16 16),(R Z4258 u20 20),Z7574,(R Z692 u16 16)⟩,⟨(R u93 Z1496 93),Z5186,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),(R (R Z5698 u56 56) u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3202,(R Z6520 u92 92),Z3202,Z3202⟩⟩,⟨⟨Z969,(R (R Z4498 u56 56) u120 120),Z7844,Z969⟩,⟨Z1737,Z5297,Z1737,Z1737⟩,⟨(R u113 Z2553 113),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3451,Z6843,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,Z6951,(R u1 Z18 1)⟩,⟨(R Z1039 u92 92),Z4554,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1818,(R Z5335 u20 20),Z1818,Z1818⟩,⟨(R u113 (R u99 Z2615 99) 113),(R (R Z5863 u56 56) u120 120),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3732,(R Z7132 u7 7),(R u65 Z227 65)⟩,⟨Z1193,(R (R (R (R Z4795 u20 20) u56 56) u72 72) u120 120),Z1193,Z1193⟩,⟨(R Z2001 u7 7),Z5457,(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨(R u49 Z2895 49),(R Z6114 u7 7),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z495,(R Z4043 u72 72),Z7341,Z495⟩,⟨Z1381,Z5093,Z1381,Z1381⟩,⟨(R u44 Z2254 44),Z5580,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3043,Z6386,Z3043,Z3043⟩⟩,⟨⟨(R u80 Z806 80),(R Z4338 u103 103),Z7625,(R u80 Z806 80)⟩,⟨(R u93 Z1532 93),Z5215,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2412 109),Z5733,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3268 64),Z6624,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3550,Z6993,(R u1 Z39 1)⟩,⟨Z1101,(R Z4622 u103 103),Z1101,Z1101⟩,⟨(R u99 Z1854 99),(R Z5366 u20 20),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2674,Z5978,Z2674,Z2674⟩⟩,⟨⟨Z291,Z3800,Z7203,Z291⟩,⟨Z1228,(R Z4824 u72 72),Z1228,Z1228⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5489,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2970,(R Z6154 u7 7),Z2970,Z2970⟩⟩,⟨⟨(R Z536 u12 12),Z4170,Z7493,(R Z536 u12 12)⟩,⟨Z1414,Z5129,Z1414,Z1414⟩,⟨(R u109 Z2315 109),(R Z5627 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3061,Z6438,Z3061,Z3061⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4386,Z7663,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1569 29),(R (R Z5243 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2502 49),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3324,Z6723,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,(R Z7060 u7 7),(R u65 Z71 65)⟩,⟨Z1132,(R (R Z4678 u56 56) u120 120),Z1132,Z1132⟩,⟨Z1936,(R (R (R (R Z5393 u20 20) u56 56) u103 103) u120 120),Z1936,Z1936⟩,⟨Z2742,Z6018,Z2742,Z2742⟩⟩,⟨⟨(R Z352 u103 103),Z3857,(R Z7240 u92 92),(R Z352 u103 103)⟩,⟨Z1307,(R Z4886 u72 72),Z1307,Z1307⟩,⟨(R u44 Z2152 44),Z5526,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2993,Z6204,Z2993,Z2993⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4227,Z7540,(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1484 93),Z5156,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),Z5662,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),Z6478,(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z932,Z4459,(R Z7721 u92 92),Z932⟩,⟨(R u80 Z1646 80),Z5276,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2525 49),(R (R Z5798 u56 56) u120 120),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3373,Z6806,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z148,Z3675,(R Z7103 u7 7),Z148⟩,⟨Z1155,Z4730,Z1155,Z1155⟩,⟨Z1964,Z5420,Z1964,Z1964⟩,⟨(R Z2784 u120 120),Z6070,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3982 u72 72),Z7320,(R u65 Z447 65)⟩,⟨Z1352,Z5068,Z1352,Z1352⟩,⟨(R u44 Z2199 44),(R (R Z5547 u56 56) u120 120),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3022,Z6256,Z3022,Z3022⟩⟩,⟨⟨(R u80 Z708 80),(R Z4274 u20 20),(R Z7580 u92 92),(R u80 Z708 80)⟩,⟨Z1500,Z5191,Z1500,Z1500⟩,⟨(R u109 Z2364 109),(R (R Z5704 u56 56) u120 120),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3207 u128 128),Z6540,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z985,Z4506,Z985,Z985⟩,⟨Z1753,Z5305,Z1753,Z1753⟩,⟨(R u113 Z2557 113),(R Z5829 u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3456,Z6875,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,Z6961,(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),Z4583,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1832 44),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2642,Z5868,Z2642,Z2642⟩⟩,⟨⟨Z247,Z3741,(R Z7147 u7 7),Z247⟩,⟨Z1197,(R Z4803 u72 72),Z1197,Z1197⟩,⟨Z2031,Z5461,Z2031,Z2031⟩,⟨(R u113 Z2933 113),(R Z6123 u7 7),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4126 u20 20),Z7354,(R u76 Z499 76)⟩,⟨Z1400,Z5099,Z1400,Z1400⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5586,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3047,Z6404,Z3047,Z3047⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4354 u56 56) u120 120),(R Z7637 u92 92),(R u80 Z813 80)⟩,⟨(R u93 Z1536 93),Z5220,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2435,Z5738,Z2435,Z2435⟩,⟨(R u64 Z3276 64),Z6668,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3570,Z7029,(R u1 Z43 1)⟩,⟨Z1111,(R (R (R Z4635 u56 56) u103 103) u120 120),Z1111,Z1111⟩,⟨Z1863,(R Z5372 u20 20),Z1863,Z1863⟩,⟨Z2678,Z5984,Z2678,Z2678⟩⟩,⟨⟨(R Z295 u72 72),Z3816,Z7217,(R Z295 u72 72)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z4840 u72 72),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u45 Z2084 45),Z5502,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2976,Z6170,Z2976,Z2976⟩⟩,⟨⟨(R u76 Z541 76),Z4183,(R Z7501 u92 92),(R u76 Z541 76)⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5140 u103 103),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2319 109),(R (R Z5639 u56 56) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u44 Z3066 44),(R Z6449 u92 92),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4407 u56 56) u120 120),Z7680,(R Z907 u20 20)⟩,⟨(R u93 Z1583 93),Z5257,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2508 113),(R (R Z5775 u56 56) u120 120),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3331,(R (R Z6737 u7 7) u92 92),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,(R Z7065 u7 7),(R u1 Z91 1)⟩,⟨Z1137,Z4702,Z1137,Z1137⟩,⟨Z1945,(R Z5401 u20 20),Z1945,Z1945⟩,⟨(R Z2756 u56 56),Z6034,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z372,Z3873,Z7266,Z372⟩,⟨Z1316,(R Z4895 u72 72),Z1316,Z1316⟩,⟨Z2171,Z5532,Z2171,Z2171⟩,⟨Z2997,Z6218,Z2997,Z2997⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z4238 u56 56) u120 120),Z7544,(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1488 93),(R (R (R Z5168 u56 56) u103 103) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2336 45),Z5675,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6488,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z953,Z4471,Z7743,Z953⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5284,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z5807 u56 56) u120 120),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3395,Z6823,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3683,(R Z7110 u7 7),(R (R Z165 u12 12) u20 20)⟩,⟨Z1175,(R Z4774 u72 72),Z1175,Z1175⟩,⟨Z1968,Z5426,Z1968,Z1968⟩,⟨Z2805,Z6080,Z2805,Z2805⟩⟩,⟨⟨Z465,(R Z3998 u72 72),Z7326,Z465⟩,⟨(R Z1356 u92 92),(R Z5073 u20 20),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2231,Z5558,Z2231,Z2231⟩,⟨Z3028,Z6280,Z3028,Z3028⟩⟩,⟨⟨Z714,(R Z4294 u20 20),Z7589,Z714⟩,⟨(R u29 Z1504 29),(R Z5196 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),(R (R Z5713 u56 56) u120 120),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3216 64),Z6554,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z1018,(R Z4522 u103 103),Z1018,Z1018⟩,⟨(R Z1760 u97 97),(R (R Z5309 u56 56) u120 120),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2577 49),(R Z5837 u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3463,(R Z6893 u7 7),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3536,Z6974,(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),Z4594,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1836 44),(R (R Z5355 u20 20) u103 103),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2652 u20 20),Z5954,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z263,Z3767,(R Z7161 u7 7),Z263⟩,⟨Z1201,(R Z4811 u72 72),Z1201,Z1201⟩,⟨Z2037,(R Z5473 u103 103),Z2037,Z2037⟩,⟨Z2946,(R (R Z6128 u7 7) u92 92),Z2946,Z2946⟩⟩,⟨⟨Z510,Z4142,Z7360,Z510⟩,⟨Z1404,Z5109,Z1404,Z1404⟩,⟨(R u45 Z2299 45),Z5602,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3051,Z6412,Z3051,Z3051⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4362,(R Z7641 u92 92),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1555 29),(R Z5227 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2476 80),Z5744,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 (R Z3286 u56 56) 64),Z6682,(R u64 (R Z3286 u56 56) 64),(R u64 (R Z3286 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3581,(R Z7043 u7 7),(R u65 Z63 65)⟩,⟨Z1117,Z4651,Z1117,Z1117⟩,⟨(R u45 Z1885 45),(R Z5376 u20 20),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2708 113),Z5992,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3830,(R Z7227 u92 92),(R Z299 u72 72)⟩,⟨Z1254,(R Z4863 u72 72),Z1254,Z1254⟩,⟨(R u109 Z2121 109),Z5507,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2984,Z6186,Z2984,Z2984⟩⟩,⟨⟨(R u76 Z545 76),Z4194,Z7507,(R u76 Z545 76)⟩,⟨(R u29 Z1469 29),(R (R Z5144 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2323 109),(R (R Z5648 u56 56) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3070 64),Z6454,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z922,Z4418,(R Z7692 u92 92),Z922⟩,⟨(R u93 Z1593 93),Z5261,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),(R (R Z5784 u56 56) u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3339,(R Z6743 u7 7),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3632,(R Z7087 u7 7),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1142,(R (R Z4714 u56 56) u120 120),Z1142,Z1142⟩,⟨Z1950,(R Z5411 u20 20),Z1950,Z1950⟩,⟨Z2770,Z6050,Z2770,Z2770⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),Z3879,Z7307,(R (R Z378 u7 7) u16 16)⟩,⟨Z1327,(R Z5057 u20 20),Z1327,Z1327⟩,⟨Z2182,Z5536,Z2182,Z2182⟩,⟨Z3006,Z6228,Z3006,Z3006⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4247,Z7568,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1492 93),Z5175,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3158,(R Z6504 u92 92),Z3158,Z3158⟩⟩,⟨⟨(R Z959 u20 20),Z4486,Z7805,(R Z959 u20 20)⟩,⟨Z1733,(R Z5291 u103 103),Z1733,Z1733⟩,⟨(R u113 Z2549 113),(R (R Z5812 u56 56) u120 120),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3422,(R Z6836 u92 92),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3715,(R Z7116 u7 7),(R u76 Z176 76)⟩,⟨Z1180,(R Z4783 u72 72),Z1180,Z1180⟩,⟨Z1973,Z5434,Z1973,Z1973⟩,⟨Z2831,Z6088,Z2831,Z2831⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4018 u72 72) u103 103),Z7330,(R Z481 u12 12)⟩,⟨Z1360,(R Z5081 u20 20),Z1360,Z1360⟩,⟨(R Z2238 u108 108),(R (R Z5568 u56 56) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3032,Z6354,Z3032,Z3032⟩⟩,⟨⟨(R (R Z746 u7 7) u16 16),(R Z4306 u20 20),Z7595,(R (R Z746 u7 7) u16 16)⟩,⟨(R u29 Z1508 29),(R Z5205 u20 20),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2393 45),(R (R Z5721 u56 56) u120 120),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3258 u128 128),Z6562,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1025,Z4531,Z1025,Z1025⟩,⟨(R u99 Z1799 99),(R Z5316 u20 20),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u49 Z2590 49),(R (R Z5848 u56 56) u120 120),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3488,Z6911,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40207 ok40207)
