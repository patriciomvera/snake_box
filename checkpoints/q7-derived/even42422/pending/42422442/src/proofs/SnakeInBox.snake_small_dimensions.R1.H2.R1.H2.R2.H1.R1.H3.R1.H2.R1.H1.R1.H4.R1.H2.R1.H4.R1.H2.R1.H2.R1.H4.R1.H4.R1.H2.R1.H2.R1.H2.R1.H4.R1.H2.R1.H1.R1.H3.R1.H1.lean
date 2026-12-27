import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s37784 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443580633) (lf 96766418878476) (lf 57349)) (node (lf 48929945329673) (lf 963877532842246168) (lf 48929945329673) (lf 48929945329673)) (node (lf 93091568025196665124454420) (lf 123154966773776) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65426915254295) (lf 123157382692916) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 40134926016521) (lf 3326231) (lf 6493992586751244533782) (lf 40134926016521)) (node (lf 99517413531813) (lf 878296496611885096) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548459) (lf 7379409283991684235292) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 1098963530357309448) (lf 1810525) (lf 1810525))) (node (node (lf 25840603766799) (lf 3178821) (lf 130857722298476) (lf 25840603766799)) (node (lf 3020251147) (lf 12215148598) (lf 3020251147) (lf 3020251147)) (node (lf 97926681115943860034904130) (lf 7379472335485979164702) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 1269830) (lf 1892515) (lf 1892515))) (node (node (lf 15944596496403) (lf 3342703) (lf 15944596496403) (lf 15944596496403)) (node (lf 105015240155279) (lf 6641530507245635469328) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928820162573) (lf 123156577386536) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 1062977065811017832) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 1335435) (lf 8658018399) (lf 9445669791436188024844) (lf 1335435)) (node (lf 237595) (lf 819744752848519196) (lf 237595) (lf 237595)) (node (lf 30239992635415) (lf 8264852997332330070040) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106603593) (lf 123157516910646) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 110510650499205) (lf 3490079) (lf 114360350015526) (lf 110510650499205)) (node (lf 88859811120685952352403462) (lf 864785690951942188) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953559221) (lf 7895981168451274506268) (lf 12953559221) (lf 12953559221)) (node (lf 778327) (lf 1071941932861472780) (lf 778327) (lf 778327))) (node (node (lf 10671480971) (lf 3490125) (lf 9445777891021384646692) (lf 10671480971)) (node (lf 59927477723173) (lf 109964249628744) (lf 59927477723173) (lf 59927477723173)) (node (lf 12027736550504384708614) (lf 8264961087021922041886) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564517) (lf 972867689868099620) (lf 7852564517) (lf 7852564517))) (node (node (lf 117110136283283) (lf 3359103) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450033) (lf 86871082516496) (lf 1450033) (lf 1450033)) (node (lf 130856783577230) (lf 7822284272944942678060) (lf 130856783577230) (lf 130856783577230)) (node (lf 16040943791) (lf 666607516339306504) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 9463472261) (lf 3227907) (lf 9076590795872761413646) (lf 9463472261)) (node (lf 990895282651873428) (lf 963877533110681628) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 105015642742935) (lf 8264925054926368129048) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622509721) (lf 13422395464) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 2885787659) (lf 3391789) (lf 13153910852) (lf 2885787659)) (node (lf 57727112241189) (lf 900827139535339566) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228309023) (lf 7822239228152575868956) (lf 4228309023) (lf 4228309023)) (node (lf 12987084341976316444752) (lf 1098963530759962638) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 44533509398541) (lf 3277145) (lf 8707800048277673082928) (lf 44533509398541)) (node (lf 103915728511117) (lf 963886874261880899) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933166948361) (lf 116558836432926) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 1107976778201088038) (lf 7047274567) (lf 7047274567))) (node (node (lf 17044108140563) (lf 810727101253836816) (lf 17044108140563) (lf 17044108140563)) (node (lf 106114751783081) (lf 7895981161854204739600) (lf 106114751783081) (lf 106114751783081)) (node (lf 16309199059) (lf 7822239238048180518958) (lf 16309199059) (lf 16309199059)) (node (lf 1675403389523623988) (lf 6493992579054663139336) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 1543626759) (lf 3326217) (lf 6494001592850987663380) (lf 1543626759)) (node (lf 8191210140077751713934) (lf 900806791725080606) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1482905) (lf 8265006119719660945432) (lf 1482905) (lf 1482905)) (node (lf 778323) (lf 123159664394326) (lf 778323) (lf 778323))) (node (node (lf 81000833945388945089052676) (lf 3359031) (lf 127557308317776) (lf 81000833945388945089052676)) (node (lf 11342766217) (lf 954862082686738484) (lf 11342766217) (lf 11342766217)) (node (lf 11806492703664705601584) (lf 1008892084881031196) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 942181) (lf 738675561106538518) (lf 942181) (lf 942181))) (node (node (lf 114910844559497) (lf 3309923) (lf 8781623070961850581072) (lf 114910844559497)) (node (lf 26941189316623) (lf 15033983072) (lf 26941189316623) (lf 26941189316623)) (node (lf 972891882211803272) (lf 98967321215016) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1621353597059760200) (lf 1044942876092203076) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 118209782161559) (lf 783715955561054232) (lf 118209782161559) (lf 118209782161559)) (node (lf 7717937171) (lf 8264961079325340647440) (lf 7717937171) (lf 7717937171)) (node (lf 117112149942421) (lf 117659421818926) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880279) (lf 936823494653034504) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 155659) (lf 2105577) (lf 127552744914956) (lf 155659)) (node (lf 84122774184073) (lf 10201096216) (lf 84122774184073) (lf 84122774184073)) (node (lf 99517816152213) (lf 7084252369413516525592) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 8265006136212335362102) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 79791760605864921497911300) (lf 3490073) (lf 96768029491236) (lf 79791760605864921497911300)) (node (lf 125906229502117) (lf 900827139132686376) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564827) (lf 86871887822876) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 698139315498287116) (lf 6241820749) (lf 6241820749))) (node (node (lf 9961448974183116652550) (lf 3293509) (lf 135255903092846) (lf 9961448974183116652550)) (node (lf 15772000427) (lf 105558217089088) (lf 15772000427) (lf 15772000427)) (node (lf 117111478853765) (lf 94568603549726) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 15570526312) (lf 1990851) (lf 1990851))) (node (node (lf 46731190542357) (lf 3228021) (lf 46731190542357) (lf 46731190542357)) (node (lf 131403384971431) (lf 702640711807500304) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827885064449117683724) (lf 95669054717996) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1639370194860933164) (lf 1071986464089030764) (lf 1639370194860933164) (lf 1639370194860933164)))) (node (node (node (lf 7158066364012550996100) (lf 1720445433782452286) (lf 82472901722126) (lf 7158066364012550996100)) (node (lf 1269907) (lf 864776894858919964) (lf 1269907) (lf 1269907)) (node (lf 11437512784544503578662) (lf 7822176175558769311768) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106505241) (lf 954868679756578880) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 92919001391241) (lf 3227941) (lf 135251071254566) (lf 92919001391241)) (node (lf 127004935774343) (lf 107213927055404) (lf 127004935774343) (lf 127004935774343)) (node (lf 12685058221) (lf 6715398554930970476572) (lf 12685058221) (lf 12685058221)) (node (lf 1843423) (lf 698140415144149006) (lf 1843423) (lf 1843423))) (node (node (lf 11745222791) (lf 3375445) (lf 8560081975002093977638) (lf 11745222791)) (node (lf 90673421184014633310388236) (lf 963880284506996808) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259987013) (lf 7822284265248361283614) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 1098968479434702884) (lf 15638241477) (lf 15638241477))) (node (node (lf 117108257235077) (lf 3506559) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737416622121) (lf 7084306408210998558736) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535388905489) (lf 900814488574951468) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852679219) (lf 90169080578056) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 91269397528596) (lf 10000375941)) (node (lf 34636696838159) (lf 10469531676) (lf 34636696838159) (lf 34636696838159)) (node (lf 12282405033) (lf 7822230218754297856024) (lf 12282405033) (lf 12282405033)) (node (lf 15101272277) (lf 8265105225299742343240) (lf 15101272277) (lf 15101272277))) (node (node (lf 11476787339) (lf 3359023) (lf 130855037943876) (lf 11476787339)) (node (lf 26940786647049) (lf 1008901984982138926) (lf 26940786647049) (lf 26940786647049)) (node (lf 516127) (lf 864776895462899740) (lf 516127) (lf 516127)) (node (lf 123709890961617) (lf 738675560972320788) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 10035389090457605750796) (lf 3473755) (lf 1044942872669372484) (lf 10035389090457605750796)) (node (lf 130304812884133) (lf 1008922877850550356) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874249) (lf 6420241649148895789096) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 936845489918836784) (lf 7449927719) (lf 7449927719))) (node (node (lf 47830836387863) (lf 900827137522073616) (lf 47830836387863) (lf 47830836387863)) (node (lf 97318390276241) (lf 783705505100316688) (lf 97318390276241) (lf 97318390276241)) (node (lf 1744981) (lf 7822284274044454305838) (lf 1744981) (lf 1744981)) (node (lf 16443662517) (lf 7674593206973476683784) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4765048839) (lf 3162383) (lf 7969786154746709934100) (lf 4765048839)) (node (lf 352291) (lf 107212987531294) (lf 352291) (lf 352291)) (node (lf 1384601) (lf 109961363914776) (lf 1384601) (lf 1384601)) (node (lf 12765570287955020955674) (lf 698140414741495816) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 95118293049483) (lf 3359035) (lf 135253889826896) (lf 95118293049483)) (node (lf 97318121808009) (lf 1008905279020490804) (lf 97318121808009) (lf 97318121808009)) (node (lf 12953559217) (lf 116558702215196) (lf 12953559217) (lf 12953559217)) (node (lf 942187) (lf 85222218055702) (lf 942187) (lf 942187))) (node (node (lf 936845489248256140) (lf 3260777) (lf 9445795929609149972560) (lf 936845489248256140)) (node (lf 61026049810471) (lf 6346364587667236257808) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663051) (lf 105564391079976) (lf 1663051) (lf 1663051)) (node (lf 1621353597059530792) (lf 1107993270875504708) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 118208171532423) (lf 819738699561877528) (lf 118208171532423) (lf 118208171532423)) (node (lf 16308936883) (lf 7822284257551779889168) (lf 16308936883) (lf 16308936883)) (node (lf 121510330671253) (lf 864790089602433076) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 7969930263337716285448) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1204357) (lf 17248985325) (lf 140746884644876) (lf 1204357)) (node (lf 119307280507017) (lf 878288799225069596) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685058197) (lf 7895909108658213191704) (lf 12685058197) (lf 12685058197)) (node (lf 1108007568621101266) (lf 954863182198439990) (lf 1108007568621101266) (lf 1108007568621101266))) (node (node (lf 84122371432583) (lf 3440925) (lf 127554355527716) (lf 84122371432583)) (node (lf 8412490009117514285188) (lf 11275624488) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 855787295240175770) (lf 7822176177757792567324) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1843421) (lf 747682759690207244) (lf 1843421) (lf 1843421))) (node (node (lf 9731956875) (lf 3227975) (lf 140753998184566) (lf 9731956875)) (node (lf 1417261) (lf 954870336271843392) (lf 1417261) (lf 1417261)) (node (lf 954873085387358340) (lf 7084360459103108497438) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315726437) (lf 16375832692) (lf 7315726437) (lf 7315726437))) (node (node (lf 46732801187861) (lf 3211639) (lf 46732801187861) (lf 46732801187861)) (node (lf 131403384938639) (lf 6346391609265000529936) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730827) (lf 810742496027377708) (lf 16040730827) (lf 16040730827)) (node (lf 1639370194458083372) (lf 6493884492663606050824) (lf 1639370194458083372) (lf 1639370194458083372)))) (node (node (node (lf 2483101701) (lf 2105569) (lf 9530032142) (lf 2483101701)) (node (lf 10478164980977407000588) (lf 900827138327379996) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 93696104730988573316399126) (lf 6715389545532692463640) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287234073) (lf 7896161332227578953792) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 6198790635083801870468) (lf 3162407) (lf 114361021104176) (lf 6198790635083801870468)) (node (lf 6715398561535624495238) (lf 1008900885470511148) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1548461) (lf 8264925057125391384604) (lf 1548461) (lf 1548461)) (node (lf 1826975) (lf 792718756098211854) (lf 1826975) (lf 1826975))) (node (node (lf 9346855575561) (lf 3490133) (lf 8707800042780114944038) (lf 9346855575561)) (node (lf 97318390292645) (lf 116553870311491) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453641) (lf 900806791993557022) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 882796796832153638) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136283269) (lf 1335363) (lf 117110136283269) (lf 117110136283269)) (node (lf 26941055115281) (lf 8264898028930557345808) (lf 26941055115281) (lf 26941055115281)) (node (lf 15101206729) (lf 1008900880974053420) (lf 15101206729) (lf 15101206729)) (node (lf 16577880243) (lf 9127378952) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 114359142055956) (lf 13221666949)) (node (lf 10551960982613777399822) (lf 810737553727979550) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581239) (lf 7822239225953552613400) (lf 1581239) (lf 1581239)) (node (lf 14564368537) (lf 1008922871206674508) (lf 14564368537) (lf 14564368537))) (node (node (lf 42333143932939) (lf 3244337) (lf 13959299142) (lf 42333143932939)) (node (lf 10920688686960707141640) (lf 819754099167117364) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 12819292335) (lf 105563585773596) (lf 12819292335) (lf 12819292335)) (node (lf 9445746397716005191888) (lf 85222083837972) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 97316511015053) (lf 3375457) (lf 8781587035567761784900) (lf 97316511015053)) (node (lf 8707655931444491223180) (lf 14228676692) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455598217) (lf 7822194198753371848744) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 1071953478740197424) (lf 16040927463) (lf 16040927463))) (node (node (lf 84023517546404981246148614) (lf 10939924496) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 797232803100295312) (lf 95667175669776) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 64327403610133) (lf 109962840309806) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443416757) (lf 792708305905909768) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 10134610055) (lf 3457297) (lf 96767089967126) (lf 10134610055)) (node (lf 1400995) (lf 963857187447791646) (lf 1400995) (lf 1400995)) (node (lf 499755) (lf 10201169944) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 792718755695558664) (lf 1810587) (lf 1810587))) (node (node (lf 95118293049477) (lf 3350935) (lf 130856380121176) (lf 95118293049477)) (node (lf 128104447385737) (lf 864791194952532022) (lf 128104447385737) (lf 128104447385737)) (node (lf 581699) (lf 6420223629252828135454) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 1098963531296833558) (lf 1892581) (lf 1892581))) (node (node (lf 3422724115) (lf 3195245) (lf 3422724115) (lf 3422724115)) (node (lf 91276186993368266130636814) (lf 7084234350616960499728) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1663115) (lf 109962437656616) (lf 1663115) (lf 1663115)) (node (lf 15638241481) (lf 129752774836294) (lf 15638241481) (lf 15638241481))) (node (node (lf 7896026205551489900690) (lf 900809545872900120) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1482805) (lf 7822320286348798918672) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406036) (lf 105565196386356) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17249001705) (lf 78074720927756) (lf 17249001705) (lf 17249001705))))) (node (node (node (node (lf 1204359) (lf 140753864720572) (lf 936825693676290060) (lf 1204359)) (node (lf 14563877013) (lf 783715955829489692) (lf 14563877013) (lf 14563877013)) (node (lf 103915996881045) (lf 6715326495137909162008) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568621101206) (lf 8265096208204882935862) (lf 1108007568621101206) (lf 1108007568621101206))) (node (node (lf 110511187370119) (lf 3359007) (lf 135250937036836) (lf 110511187370119)) (node (lf 30239724216359) (lf 810742501865848876) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362575901) (lf 6641602571436743295004) (lf 4362575901) (lf 4362575901)) (node (lf 1810589) (lf 936833944040112140) (lf 1810589) (lf 1810589))) (node (node (lf 96217938927759) (lf 3375437) (lf 7969786163542802956324) (lf 96217938927759)) (node (lf 26941055082509) (lf 12886237248) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027736550504451858498) (lf 98966650126366) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7852630117) (lf 747687708499165220) (lf 7852630117) (lf 7852630117))) (node (node (lf 86321931657363) (lf 3449251) (lf 86321931657363) (lf 86321931657363)) (node (lf 8781442908838841073806) (lf 7084261372214724771856) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130856783577290) (lf 819749695282135084) (lf 130856783577290) (lf 130856783577290)) (node (lf 1957999) (lf 7674485120582419595272) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4630618117) (lf 3162371) (lf 135249460641806) (lf 4630618117)) (node (lf 103914386137229) (lf 954848888547205148) (lf 103914386137229) (lf 103914386137229)) (node (lf 12282290327) (lf 7895981166252251250712) (lf 12282290327) (lf 12282290327)) (node (lf 119311441764553) (lf 117660629778496) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 7379454317793767399558) (lf 3326247) (lf 130853695766576) (lf 7379454317793767399558)) (node (lf 8486322024707295297670) (lf 13087637548) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362592303) (lf 8264952078723155656732) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738600517712) (lf 972862741193359374) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 44531361898505) (lf 3424599) (lf 8560172052492199690288) (lf 44531361898505)) (node (lf 130303739125901) (lf 1335372) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933703852101) (lf 1008893184392658974) (lf 48933703852101) (lf 48933703852101)) (node (lf 9003074085041038983332) (lf 1044926383417786406) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7822230218758660702340) (lf 878287698908119056) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11215841098488869093392) (lf 7084324422609508073488) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123159329702032) (lf 117659287601196) (lf 123159329702032) (lf 123159329702032)) (node (lf 1675403390463279156) (lf 130851011411976) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 1006706695) (lf 3211529) (lf 130851816718356) (lf 1006706695)) (node (lf 855771350710796430) (lf 819741998096760862) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953493657) (lf 7379562404179991855128) (lf 12953493657) (lf 12953493657)) (node (lf 8265118743802991411352) (lf 15033172044) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 24740957888517) (lf 3424565) (lf 16375513158) (lf 24740957888517)) (node (lf 128104447402149) (lf 900818892459933748) (lf 128104447402149) (lf 128104447402149)) (node (lf 1581121) (lf 8265042150715703230492) (lf 1581121) (lf 1581121)) (node (lf 1153045214564909264) (lf 1071941933398343700) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 114910844559503) (lf 3490145) (lf 1062963868517138502) (lf 114910844559503)) (node (lf 1433647) (lf 14362894422) (lf 1433647) (lf 1433647)) (node (lf 119311039013001) (lf 7379481348182792060968) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781927) (lf 107762541969476) (lf 16577781927) (lf 16577781927))) (node (node (lf 87421443301511) (lf 702645109250031640) (lf 87421443301511) (lf 87421443301511)) (node (lf 1466419) (lf 8264952072126085890064) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 7896161322331974303790) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 882780298453483528) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1122313) (lf 3195157) (lf 130851950936086) (lf 1122313)) (node (lf 55528894308389) (lf 10940039198) (lf 55528894308389) (lf 55528894308389)) (node (lf 417835) (lf 8265105198911463276568) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 972862740790706184) (lf 1728715) (lf 1728715))) (node (node (lf 774704907479523466) (lf 3473729) (lf 130857453863016) (lf 774704907479523466)) (node (lf 15637749897) (lf 954863187500105782) (lf 15637749897) (lf 15637749897)) (node (lf 1663171) (lf 92369580261406) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 11812429872) (lf 1876131) (lf 1876131))) (node (node (lf 12013723795) (lf 3162479) (lf 12013723795) (lf 12013723795)) (node (lf 131403519221931) (lf 83572547584016) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928551710789) (lf 8265096200508301541416) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 1044949473161969744) (lf 16040960235) (lf 16040960235))) (node (node (lf 1253401) (lf 954852741401444376) (lf 1253401) (lf 1253401)) (node (lf 64324987297813) (lf 954842291477512208) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 954862082686812212) (lf 1761367) (lf 1761367)) (node (lf 2023641) (lf 6051198665889813790732) (lf 2023641) (lf 2023641)))))) (node (node (node (node (node (lf 90117) (lf 2007273) (lf 9395814412) (lf 90117)) (node (lf 1261021641035644936) (lf 1008895936929988632) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11363716799950764670996) (lf 6346382606463792283672) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 65426780905495) (lf 864791189114060854) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 40134926082057) (lf 3375385) (lf 6494001593950499291158) (lf 40134926082057)) (node (lf 95119098552453) (lf 783718705078321192) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548443) (lf 711654508132024348) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 1107970729612066824) (lf 6510321749) (lf 6510321749))) (node (node (lf 25840603750411) (lf 3195205) (lf 135255768875116) (lf 25840603750411)) (node (lf 7181017131) (lf 13087719478) (lf 7181017131) (lf 7181017131)) (node (lf 97926681079912863791333380) (lf 774706002426953758) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 13959913552) (lf 1990891) (lf 1990891))) (node (node (lf 29139004465171) (lf 3482023) (lf 29139004465171) (lf 29139004465171)) (node (lf 131404458762415) (lf 6715317483540607893520) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928551661581) (lf 7084333445201925619756) (lf 59928551661581) (lf 59928551661581)) (node (lf 1071986469458493610) (lf 1071984265065775208) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 1597579) (lf 7986864191) (lf 81373390077966) (lf 1597579)) (node (lf 253979) (lf 819740898585133084) (lf 253979) (lf 253979)) (node (lf 65424633258007) (lf 86871619387416) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106603545) (lf 7822320312737077985344) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 92919001325701) (lf 3522847) (lf 118758396592166) (lf 92919001325701)) (node (lf 100617059377319) (lf 900814494413422636) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953559213) (lf 8264916049926136627228) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 1098963530625744908) (lf 6376054815) (lf 6376054815))) (node (node (lf 11745222795) (lf 3539277) (lf 7231916401692590342182) (lf 11745222795)) (node (lf 59926403915789) (lf 954873083104755784) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 100066161770526) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 1044925283906158628) (lf 6778560549) (lf 6778560549))) (node (node (lf 86321931657349) (lf 3383707) (lf 86321931657349) (lf 86321931657349)) (node (lf 26941189365801) (lf 6346436645261274316816) (lf 26941189365801) (lf 26941189365801)) (node (lf 130856783528078) (lf 7896071249239915102252) (lf 130856783528078) (lf 130856783528078)) (node (lf 16040911023) (lf 7674512142180183867400) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 10000343173) (lf 3260675) (lf 82473304375316) (lf 10000343173)) (node (lf 990895282651873420) (lf 1008895937198424092) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 135801968320663) (lf 95667712540696) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384969) (lf 7896161336625625464904) (lf 14564384969) (lf 14564384969))) (node (node (lf 9597722763) (lf 3440941) (lf 114362363281476) (lf 9597722763)) (node (lf 26940786663433) (lf 95668450983982) (lf 26940786663433) (lf 26940786663433)) (node (lf 516151) (lf 8264961085922410414108) (lf 516151) (lf 516151)) (node (lf 123710025179345) (lf 698140415546802196) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 44533509398537) (lf 3359067) (lf 8781587024572645507120) (lf 44533509398537)) (node (lf 130304812916909) (lf 963886881576763476) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729259970569) (lf 8265105202209998159902) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 1153012774474874918) (lf 7047274535) (lf 7047274535))) (node (node (lf 30238247673875) (lf 810737552788455440) (lf 30238247673875) (lf 30238247673875)) (node (lf 97318524493969) (lf 94567664025616) (lf 97318524493969) (lf 97318524493969)) (node (lf 14295916691) (lf 8264961095818015064110) (lf 14295916691) (lf 14295916691)) (node (lf 2007283) (lf 7969732104954111623176) (lf 2007283) (lf 2007283)))) (node (node (node (lf 2617368583) (lf 3195149) (lf 7231871355800711905300) (lf 2617368583)) (node (lf 1335331) (lf 900827138461597726) (lf 1335331) (lf 1335331)) (node (lf 12953395353) (lf 105563317338136) (lf 12953395353) (lf 12953395353)) (node (lf 778315) (lf 698134917183275016) (lf 778315) (lf 778315))) (node (node (lf 81000834017446539126980612) (lf 3408183) (lf 129756331606096) (lf 81000834017446539126980612)) (node (lf 15637749927) (lf 963869282075697204) (lf 15637749927) (lf 15637749927)) (node (lf 1441222253865320496) (lf 10469605404) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 827459) (lf 747682760361295894) (lf 827459) (lf 827459))) (node (node (lf 792713258540826760) (lf 3178857) (lf 9076770976141740277840) (lf 792713258540826760)) (node (lf 61026184060967) (lf 5756068777307456864272) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044949476249731208) (lf 7896026211044618059816) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1621353597059760168) (lf 1062957274601717828) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 100615985488019) (lf 810737553325326360) (lf 100615985488019) (lf 100615985488019)) (node (lf 92487031301390908245950482) (lf 100065222246416) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704738771141) (lf 123156980039726) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880247) (lf 972852292208869384) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105561) (lf 129751768203276) (lf 77978150488493595035746308)) (node (lf 10268893333) (lf 13087473688) (lf 10268893333) (lf 10268893333)) (node (lf 134702322573477) (lf 7379400274593406222360) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038389123694614) (lf 105565330604086) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 79791760605869319544422404) (lf 3522841) (lf 11006427172) (lf 79791760605869319544422404)) (node (lf 125905692565637) (lf 92369916100648) (lf 125905692565637) (lf 125905692565637)) (node (lf 1466539) (lf 6346436651858344083484) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 698140415009931276) (lf 6241820701) (lf 6241820701))) (node (node (lf 9961448981879765196806) (lf 3342661) (lf 140753461313646) (lf 9961448981879765196806)) (node (lf 11745452171) (lf 107215269232704) (lf 11745452171) (lf 11745452171)) (node (lf 125907571875973) (lf 7084333437505344225310) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990819) (lf 15838961772) (lf 1990819) (lf 1990819))) (node (node (lf 46732801155093) (lf 3277173) (lf 46732801155093) (lf 46732801155093)) (node (lf 131403384971407) (lf 7822122127965194256400) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947084) (lf 6715425585324827770924) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429720636300764741676) (lf 1099008061853302892) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 1089541) (lf 1720439936224313406) (lf 6493929531958414721038) (lf 1089541)) (node (lf 1269899) (lf 878307490923020316) (lf 1269899) (lf 1269899)) (node (lf 11437512784544503578646) (lf 7895963151853741735960) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287332425) (lf 963875879145537600) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 110511187435657) (lf 3260709) (lf 140748629475366) (lf 110511187435657)) (node (lf 100617059360903) (lf 954857689941966892) (lf 100617059360903) (lf 100617059360903)) (node (lf 12685058205) (lf 7084333436405832597532) (lf 12685058205) (lf 12685058205)) (node (lf 15101321375) (lf 10403037198) (lf 15101321375) (lf 15101321375))) (node (node (lf 11745353871) (lf 3391829) (lf 9002803832771928522790) (lf 11745353871)) (node (lf 90673421238059478307651596) (lf 13422362691) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 40136939708425) (lf 7896071241543333707806) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 1107975678689460260) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516339626117) (lf 3539327) (lf 99516339626117) (lf 99516339626117)) (node (lf 26941189333009) (lf 7379454313390888255504) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750395921) (lf 109962706092076) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986896947) (lf 91268592222216) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 11074117765) (lf 3326211) (lf 96766955749396) (lf 11074117765)) (node (lf 10551816850382935736334) (lf 13087506460) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1499317) (lf 98966247473176) (lf 1499317) (lf 1499317)) (node (lf 123709622493337) (lf 117661166649416) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 7453250302387237781643) (lf 3457327) (lf 134153572876356) (lf 7453250302387237781643)) (node (lf 57727649128485) (lf 11677319203) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953575607) (lf 7822284264148849655836) (lf 12953575607) (lf 12953575607)) (node (lf 141302345474265) (lf 747682760227078164) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 10035389090457605750792) (lf 3490139) (lf 7969930296323065118788) (lf 10035389090457605750792)) (node (lf 130303739076749) (lf 14227767331) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745161) (lf 7084324435803647606824) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798663) (lf 972874286937866288) (lf 7986798663) (lf 7986798663))) (node (node (lf 47832447000599) (lf 107212048007184) (lf 47832447000599) (lf 47832447000599)) (node (lf 106114751766673) (lf 7822203192758487072784) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972369429) (lf 7896071250339426730030) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007269) (lf 7969741112153366380552) (lf 2007269) (lf 2007269)))) (node (node (node (lf 9597689991) (lf 3211535) (lf 7969930269934786052116) (lf 9597689991)) (node (lf 417827) (lf 954852741804097566) (lf 417827) (lf 417827)) (node (lf 864791196094234776) (lf 954846689524023320) (lf 864791196094234776) (lf 864791196094234776)) (node (lf 1827037) (lf 10402988040) (lf 1827037) (lf 1827037))) (node (node (lf 86321394720901) (lf 3391803) (lf 140751448047696) (lf 86321394720901)) (node (lf 128104984289445) (lf 12080930868) (lf 128104984289445) (lf 128104984289445)) (node (lf 17248559281) (lf 8265105201110486532124) (lf 17248559281) (lf 17248559281)) (node (lf 876611) (lf 936833944711200790) (lf 876611) (lf 876611))) (node (node (lf 936845489248256136) (lf 3309929) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 61026049810447) (lf 6420151563962208682000) (lf 61026049810447) (lf 61026049810447)) (node (lf 7181279307) (lf 900812289551695912) (lf 7181279307) (lf 7181279307)) (node (lf 1621353596925313064) (lf 114359611818054) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 118209782210711) (lf 864780748853870616) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388627) (lf 8265006115321614434320) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 7822284277342989189172) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249001717) (lf 8560226073697495678984) (lf 17249001717) (lf 17249001717))))) (node (node (node (node (lf 1335429) (lf 16443613373) (lf 6494001588452941152268) (lf 1335429)) (node (lf 14563877015) (lf 756694358065217564) (lf 14563877015) (lf 14563877015)) (node (lf 12148056213) (lf 8264843990133075312664) (lf 12148056213) (lf 12148056213)) (node (lf 999917878962176150) (lf 1008906378532192310) (lf 999917878962176150) (lf 999917878962176150))) (node (node (lf 92918464454791) (lf 3473693) (lf 129753378816036) (lf 92918464454791)) (node (lf 8412526037914533249156) (lf 13087604776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1548349) (lf 8264898035527627112476) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 792718755963994124) (lf 15101304989) (lf 15101304989))) (node (node (lf 87420906365063) (lf 3260743) (lf 6494001601647080685604) (lf 87420906365063)) (node (lf 26941055131685) (lf 963875879145463872) (lf 26941055131685) (lf 26941055131685)) (node (lf 1026930679425286276) (lf 7379508364282998194206) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852597349) (lf 16509747227) (lf 7852597349) (lf 7852597349))) (node (node (lf 83418980840616371656237074) (lf 3252619) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 131404458745999) (lf 6420178585559972954128) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027415695) (lf 7822230229749414133804) (lf 14027415695) (lf 14027415695)) (node (lf 15906726061) (lf 7674476113383164837896) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 4630585349) (lf 2105537) (lf 114358739402766) (lf 4630585349)) (node (lf 10478164998020038606868) (lf 85767007789084) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12282388647) (lf 7084324427007554584600) (lf 12282388647) (lf 12282388647)) (node (lf 12691760790363645214744) (lf 8265096213702441074752) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 7379382255801213173892) (lf 3211559) (lf 118759067680816) (lf 7379382255801213173892)) (node (lf 8486322024707362447522) (lf 1008913530458210348) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1548445) (lf 95667980976156) (lf 1548445) (lf 1548445)) (node (lf 1843297) (lf 882790748645785614) (lf 1843297) (lf 1843297))) (node (node (lf 26939175854093) (lf 3539285) (lf 8560262118987189125158) (lf 26939175854093)) (node (lf 97318390292621) (lf 116561319460940) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333745223) (lf 7896107270340352737310) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 91269867552806) (lf 16443547845) (lf 16443547845))) (node (node (lf 6641530511650192507012) (lf 734170311808974864) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416605713) (lf 92368640737296) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027399313) (lf 11543347244) (lf 14027399313) (lf 14027399313)) (node (lf 16309182643) (lf 114358336749576) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 118757188632596) (lf 13221798021)) (node (lf 86441664369572064459407374) (lf 810734798842003486) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12282306713) (lf 7896026202248525037592) (lf 12282306713) (lf 12282306713)) (node (lf 15101272265) (lf 14227767372) (lf 15101272265) (lf 15101272265))) (node (node (lf 24740957921293) (lf 3309873) (lf 14496235590) (lf 24740957921293)) (node (lf 10920940892388331929636) (lf 878301994975412276) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12819292319) (lf 900805692481929244) (lf 12819292319) (lf 12819292319)) (node (lf 1013431976714764496) (lf 972862741596012564) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 114908697059469) (lf 3408225) (lf 9445669822222513602628) (lf 114908697059469)) (node (lf 8707709976289488486540) (lf 1008923977362178134) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107668906181) (lf 8264916056523206393896) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 1098975076504469552) (lf 15638257831) (lf 15638257831))) (node (node (lf 87421443301523) (lf 9664225296) (lf 87421443301523) (lf 87421443301523)) (node (lf 864788446912544912) (lf 6715425569931664982032) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 64327135043605) (lf 954858784151928878) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547861) (lf 7674638242969750470664) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11208351879) (lf 3490065) (lf 10066903062) (lf 11208351879)) (node (lf 1466531) (lf 963877533244899358) (lf 1466531) (lf 1466531)) (node (lf 499739) (lf 7896161310237346398232) (lf 499739) (lf 499739)) (node (lf 1827027) (lf 882790748243132424) (lf 1827027) (lf 1827027))) (node (node (lf 6346382602072256233604) (lf 3375425) (lf 134154915053656) (lf 6346382602072256233604)) (node (lf 11879653513) (lf 864791188510081078) (lf 11879653513) (lf 11879653513)) (node (lf 614467) (lf 7084306415907579953182) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 1107970730551590934) (lf 1925349) (lf 1925349))) (node (node (lf 10134659219) (lf 3244397) (lf 10134659219) (lf 10134659219)) (node (lf 91277957943850287122169870) (lf 7379382255796850196496) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15772246155) (lf 1008898681950797864) (lf 15772246155) (lf 15772246155)) (node (lf 15638012073) (lf 130852286480454) (lf 15638012073) (lf 15638012073))) (node (node (lf 7896026202252887867526) (lf 900803493190197272) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 29140480991253) (lf 7896107262643771342864) (lf 29140480991253) (lf 29140480991253)) (node (lf 9002984002601856041108) (lf 900818886621462580) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249001689) (lf 6493893502061884063756) (lf 17249001689) (lf 17249001689))))) (node (node (node (node (lf 1335431) (lf 140753327849660) (lf 8560226075896518934540) (lf 1335431)) (node (lf 14563877001) (lf 878297595318222876) (lf 14563877001) (lf 14563877001)) (node (lf 134702322458773) (lf 7084261376612771282968) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951382) (lf 116560447045686) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 110512261111943) (lf 3408159) (lf 140748495257636) (lf 110512261111943)) (node (lf 88858040197222780681601030) (lf 819749701120606252) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4094074925) (lf 6715389547731715719196) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 972862741059141644) (lf 6510338135) (lf 6510338135))) (node (node (lf 10671497359) (lf 3391821) (lf 8560081973902582349860) (lf 10671497359)) (node (lf 59926672416805) (lf 12885450816) (lf 59926672416805) (lf 59926672416805)) (node (lf 12027664485213765386246) (lf 7084369466302363254814) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315693637) (lf 792723704772952100) (lf 7315693637) (lf 7315693637))) (node (node (lf 117108257235091) (lf 3187075) (lf 117108257235091) (lf 117108257235091)) (node (lf 8781505959783715651726) (lf 7379409277394614468624) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122059750981774) (lf 7822239236948668891180) (lf 122059750981774) (lf 122059750981774)) (node (lf 7449960495) (lf 81372987424776) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 140747018862606) (lf 2483200005)) (node (lf 121506572181645) (lf 954870333855924252) (lf 121506572181645) (lf 121506572181645)) (node (lf 16577388711) (lf 94568200896536) (lf 16577388711) (lf 16577388711)) (node (lf 14564384981) (lf 123158187999296) (lf 14564384981) (lf 14564384981))) (node (node (lf 7379454317793767399556) (lf 3375401) (lf 134152230699056) (lf 7379454317793767399556)) (node (lf 1384489) (lf 810743601377476654) (lf 1384489) (lf 1384489)) (node (lf 4362592287) (lf 98966515908636) (lf 4362592287) (lf 4362592287)) (node (lf 12987084341976450695256) (lf 1044920335231418382) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 44533509398543) (lf 3490135) (lf 9445615768031868780592) (lf 44533509398543)) (node (lf 103915728511141) (lf 622659) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874309) (lf 10603823134) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 1062940781927301158) (lf 1892455) (lf 1892455))) (node (node (lf 7822230220957683957892) (lf 878288798419763216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318524526761) (lf 7379472327789397770256) (lf 97318524526761) (lf 97318524526761)) (node (lf 1728595) (lf 123156845821996) (lf 1728595) (lf 1728595)) (node (lf 1675403390463148084) (lf 134149546344456) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 1543577607) (lf 3227913) (lf 134150351650836) (lf 1543577607)) (node (lf 999886538786652302) (lf 864780749256523806) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1581237) (lf 864774696439644184) (lf 1581237) (lf 1581237)) (node (lf 778333) (lf 8265105231896812109908) (lf 778333) (lf 778333))) (node (node (lf 42333143932933) (lf 3473717) (lf 16509747270) (lf 42333143932933)) (node (lf 11879653543) (lf 98966985867316) (lf 11879653543) (lf 11879653543)) (node (lf 1441187619047702576) (lf 109961632350236) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1153045214430691536) (lf 1098963531162615828) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 97316510998665) (lf 3514795) (lf 1044953867785797702) (lf 97316510998665)) (node (lf 26941189349415) (lf 15033172003) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107132035209) (lf 7895990182247599030312) (lf 128107132035209) (lf 128107132035209)) (node (lf 1108016365787996326) (lf 936856485035114564) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 100615985504407) (lf 878287699444989976) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691421747) (lf 98965710602256) (lf 3691421747) (lf 3691421747)) (node (lf 102762974708232082422267924) (lf 8265096203806836424750) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986896951) (lf 7674728314962298044424) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 40133852209157) (lf 3277077) (lf 134150485868566) (lf 40133852209157)) (node (lf 88255274378863047984037892) (lf 10603749406) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11584834534455200006170) (lf 117657945423896) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1728667) (lf 1044920334828765192) (lf 1728667) (lf 1728667))) (node (node (lf 774704907278172292) (lf 3506497) (lf 134155988795496) (lf 774704907278172292)) (node (lf 8560081976655523119240) (lf 954863182198366262) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1728707) (lf 6641602572536254922782) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 13153894427) (lf 1925351) (lf 1925351))) (node (node (lf 14161207443) (lf 3244399) (lf 14161207443) (lf 14161207443)) (node (lf 105015240155303) (lf 5829873768000938803216) (lf 105015240155303) (lf 105015240155303)) (node (lf 42336231399437) (lf 116559507521576) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 1062963871671484496) (lf 15906726091) (lf 15906726091))) (node (node (lf 13745439023113) (lf 954846689523949592) (lf 13745439023113) (lf 13745439023113)) (node (lf 11363464594523139899412) (lf 9664299024) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 65426915254355) (lf 12080218164) (lf 65426915254355) (lf 65426915254355)) (node (lf 17248985321) (lf 6493920523659648335884) (lf 17248985321) (lf 17248985321)))))) (node (node (node (node (node (lf 155653) (lf 2007257) (lf 114358605185036) (lf 155653)) (node (lf 1261056275853262868) (lf 10200834072) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12148170917) (lf 6420169582758764707864) (lf 12148170917) (lf 12148170917)) (node (lf 103367511432038939215151174) (lf 7822284278442500816950) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 79790579942186610048679940) (lf 3408153) (lf 7969786155846221561878) (lf 79790579942186610048679940)) (node (lf 99517145063557) (lf 864783498371137576) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564851) (lf 7822131141761518780444) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 1153006725885853704) (lf 6510321741) (lf 6510321741))) (node (node (lf 25840603750407) (lf 3227973) (lf 140753327095916) (lf 25840603750407)) (node (lf 11745468587) (lf 900827140743299136) (lf 11745468587) (lf 11745468587)) (node (lf 97926681115941660810297348) (lf 7822194193255813709854) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 14496235547) (lf 1925315) (lf 1925315))) (node (node (lf 46731190509587) (lf 3178869) (lf 46731190509587) (lf 46731190509587)) (node (lf 131403519221903) (lf 7084252365015470014480) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114947140) (lf 783720898263105580) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 1099005862830047336) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1335443) (lf 1720445434319454270) (lf 6124985643284297842702) (lf 1335443)) (node (lf 1286299) (lf 878301993364799516) (lf 1286299) (lf 1286299)) (node (lf 65424633159703) (lf 6641584554839210524696) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348809) (lf 8265042170506912530496) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 110511187370117) (lf 3178789) (lf 127554489745446) (lf 110511187370117)) (node (lf 96218610196615) (lf 900827139401121836) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953559197) (lf 94568469331996) (lf 12953559197) (lf 12953559197)) (node (lf 778271) (lf 1107970729880502284) (lf 778271) (lf 778271))) (node (node (lf 96217938911367) (lf 3178833) (lf 7674638259462424887334) (lf 96217938911367)) (node (lf 90671650296583557193433100) (lf 954873077803057219) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535120453701) (lf 7379562407478526738462) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 1062939682415673380) (lf 15906709733) (lf 15906709733))) (node (node (lf 99516339658901) (lf 3408255) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416622125) (lf 6420223621556246741008) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 8265006130714777223212) (lf 1712209) (lf 1712209)) (node (lf 131407344877742) (lf 8559955857719852957704) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 6493929535256949604372) (lf 11074084997)) (node (lf 8117414155484147122316) (lf 1008892084880957468) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9076653868811560468630) (lf 7379508360984463310872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441666201) (lf 8265096218100487585864) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 11476770955) (lf 3457325) (lf 118760409858116) (lf 11476770955)) (node (lf 57727649128487) (lf 107214061273134) (lf 57727649128487) (lf 57727649128487)) (node (lf 4228243487) (lf 100066027552796) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490649) (lf 9932333076) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 10035244958226898321416) (lf 3391835) (lf 936856480001867844) (lf 10035244958226898321416)) (node (lf 130304007577741) (lf 1008922875703066708) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333810761) (lf 117658348077086) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986864231) (lf 882802294390292528) (lf 7986864231) (lf 7986864231))) (node (node (lf 17044108140551) (lf 878307490117713936) (lf 17044108140551) (lf 17044108140551)) (node (lf 106114751783057) (lf 7084333429808762830864) (lf 106114751783057) (lf 106114751783057)) (node (lf 16309215443) (lf 100067235512366) (lf 16309215443) (lf 16309215443)) (node (lf 16443662517) (lf 9445471630853560107016) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4764852231) (lf 3244301) (lf 7969741118750436147220) (lf 4764852231)) (node (lf 303139) (lf 89620801486878) (lf 303139) (lf 303139)) (node (lf 1581225) (lf 900803493458673688) (lf 1581225) (lf 1581225)) (node (lf 680011) (lf 698136016694919176) (lf 680011) (lf 680011))) (node (node (lf 86321394720907) (lf 3424567) (lf 130855843250256) (lf 86321394720907)) (node (lf 128104447402121) (lf 963877534721294388) (lf 128104447402121) (lf 128104447402121)) (node (lf 1441222253865304112) (lf 7896161312436369653788) (lf 1441222253865304112) (lf 1441222253865304112)) (node (lf 843843) (lf 792718756635082774) (lf 843843) (lf 843843))) (node (node (lf 936828446616682632) (lf 3211625) (lf 8707908152260916215888) (lf 936828446616682632)) (node (lf 61026184060943) (lf 5829855753602429288464) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044953874296242312) (lf 100066832859176) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13282128667113555558440) (lf 1071964473856475204) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 118208171532435) (lf 810731500307120152) (lf 118208171532435) (lf 118208171532435)) (node (lf 12282405043) (lf 7379562399781945344016) (lf 12282405043) (lf 12282405043)) (node (lf 119311307415701) (lf 7084369478396991160372) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781975) (lf 1044909887320539144) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1106053) (lf 1908953) (lf 130851279847436) (lf 1106053)) (node (lf 119307280507029) (lf 734173611149213724) (lf 119307280507029) (lf 119307280507029)) (node (lf 134702322573461) (lf 702645109854011416) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748119) (lf 7896107283534492270646) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 79791760605869320014209030) (lf 3375389) (lf 114360215797796) (lf 79791760605869320014209030)) (node (lf 6641602578041397330052) (lf 107213658619944) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1466523) (lf 6641584557038233780252) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 10403020812) (lf 6241755165) (lf 6241755165))) (node (node (lf 87420906365067) (lf 3162439) (lf 135256305746036) (lf 87420906365067)) (node (lf 15772016811) (lf 954868679756480547) (lf 15772016811) (lf 15772016811)) (node (lf 125908377182341) (lf 95668115193886) (lf 125908377182341) (lf 125908377182341)) (node (lf 8929278100447367282850) (lf 15972810779) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 29139004465157) (lf 3309941) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015105872015) (lf 85771570872336) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939107644646129676) (lf 7084360466799689891884) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1639370194860736556) (lf 5239505895649074839560) (lf 1639370194860736556) (lf 1639370194860736556)))) (node (node (node (lf 872488965) (lf 2105473) (lf 91268994875406) (lf 872488965)) (node (lf 1286173) (lf 900809546141335580) (lf 1286173) (lf 1286173)) (node (lf 11437512780695877238806) (lf 8264898033328603856920) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287332377) (lf 1008911876090331200) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 110512261177481) (lf 3309861) (lf 107763951239216) (lf 110512261177481)) (node (lf 127005875364007) (lf 963864884028997667) (lf 127005875364007) (lf 127005875364007)) (node (lf 1548469) (lf 783712102170083356) (lf 1548469) (lf 1548469)) (node (lf 1827031) (lf 738675560569667598) (lf 1827031) (lf 1827031))) (node (node (lf 6420178585566483398790) (lf 3424597) (lf 9076590809066900946982) (lf 6420178585566483398790)) (node (lf 90673421238057828838834188) (lf 13423370312) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933703852103) (lf 8265006123018195828766) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443613413) (lf 1153011674963247140) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108525670533) (lf 107214463729699) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737416622097) (lf 756683907336044560) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750363153) (lf 954857684640301100) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577896691) (lf 96766150443016) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 107762072190996) (lf 13221601413)) (node (lf 10551960965571011592206) (lf 774708756708950046) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953510057) (lf 7084369463003828371480) (lf 12953510057) (lf 12953510057)) (node (lf 14564368585) (lf 123158724870216) (lf 14564368585) (lf 14564368585))) (node (node (lf 1155085) (lf 3178801) (lf 135253084520516) (lf 1155085)) (node (lf 57727112224777) (lf 11678277678) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575599) (lf 7896071240443822080028) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474257) (lf 792718756500865044) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 10035389090457605734408) (lf 3539291) (lf 8560226106682844512324) (lf 10035389090457605734408)) (node (lf 6936768500368374268044) (lf 14228414548) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311039013061) (lf 7379472340983537303592) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986798631) (lf 1044931880975925296) (lf 7986798631) (lf 7986798631))) (node (node (lf 30238650327059) (lf 954852740864573456) (lf 30238650327059) (lf 30238650327059)) (node (lf 106114751733905) (lf 7895990169053459496976) (lf 106114751733905) (lf 106114751733905)) (node (lf 64327403610181) (lf 8265006131814288850990) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007253) (lf 9445480638052814864392) (lf 2007253) (lf 2007253)))) (node (node (node (lf 10134560903) (lf 3244303) (lf 90170020102166) (lf 10134560903)) (node (lf 1351843) (lf 954849988058832926) (lf 1351843) (lf 1351843)) (node (lf 516157) (lf 963853888912982040) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 738675560167014408) (lf 1810643) (lf 1810643))) (node (node (lf 95117487743109) (lf 3473723) (lf 127557845188696) (lf 95117487743109)) (node (lf 11342749833) (lf 12080144436) (lf 11342749833) (lf 11342749833)) (node (lf 1153027620231151792) (lf 117658213859356) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 942147) (lf 972862741730230294) (lf 942147) (lf 942147))) (node (node (lf 936845489248239752) (lf 3342697) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 61027123585063) (lf 6641512492847125954576) (lf 61027123585063) (lf 61027123585063)) (node (lf 5167996939) (lf 7822320299542938452008) (lf 5167996939) (lf 5167996939)) (node (lf 15638257865) (lf 118757658394694) (lf 15638257865) (lf 15638257865))) (node (node (lf 6715326495144419672198) (lf 864774695835664408) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16308953267) (lf 105562780467216) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406084) (lf 7896071253637961613364) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896681) (lf 8560262102494514708488) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 1597573) (lf 140753864851676) (lf 7674593209172499939340) (lf 1597573)) (node (lf 10268876937) (lf 774708756574732316) (lf 10268876937) (lf 10268876937)) (node (lf 16443154597) (lf 85772107743256) (lf 16443154597) (lf 16443154597)) (node (lf 9076798002144061571222) (lf 12214435894) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 110510650499207) (lf 3490077) (lf 130852890460196) (lf 110510650499207)) (node (lf 8412526040113556504708) (lf 783720904101576748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362575925) (lf 92369446043676) (lf 4362575925) (lf 4362575925)) (node (lf 1810645) (lf 882790748511567884) (lf 1810645) (lf 1810645))) (node (node (lf 96216999387271) (lf 3293511) (lf 7969741127546529169444) (lf 96216999387271)) (node (lf 24741897609229) (lf 963877535526600768) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670170696942895236) (lf 810734799445983262) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 16510050422) (lf 7047258181) (lf 7047258181))) (node (node (lf 83418980840614172431630340) (lf 3277175) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7010555477762724118670) (lf 6641539514444890226704) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040845521) (lf 98967589650476) (lf 16040845521) (lf 16040845521)) (node (lf 15906676909) (lf 78074452492296) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1409392645) (lf 17248821441) (lf 118756785979406) (lf 1409392645)) (node (lf 10478164998020038606860) (lf 107212853313564) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12282388631) (lf 774702703892070424) (lf 12282388631) (lf 12282388631)) (node (lf 12691792317210304249880) (lf 116561118134336) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 7379454313395251101828) (lf 3227943) (lf 127555160834096) (lf 7379454313395251101828)) (node (lf 8486285992611741450374) (lf 11544059948) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1564735) (lf 7379508363183486566428) (lf 1564735) (lf 1564735)) (node (lf 70925010280529) (lf 85221681184782) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 44531361898509) (lf 3359063) (lf 9445777892120896274470) (lf 44531361898509)) (node (lf 130304007577771) (lf 117653516156995) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933166964745) (lf 109961766567966) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547813) (lf 936839992360697894) (lf 16443547813) (lf 16443547813))) (node (node (lf 7822122132367603810436) (lf 734172510832263184) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416572945) (lf 6420241635954756255760) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101206673) (lf 7896161321232462676012) (lf 15101206673) (lf 15101206673)) (node (lf 1108019665060905138) (lf 118756383326216) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 127553281785876) (lf 7231862348606289805445)) (node (lf 105014031999119) (lf 878300893987373086) (lf 105014031999119) (lf 105014031999119)) (node (lf 1499305) (lf 8264961083723387158552) (lf 1499305) (lf 1499305)) (node (lf 15101272217) (lf 1008923970718318668) (lf 15101272217) (lf 15101272217))) (node (node (lf 42333143965709) (lf 3277107) (lf 15570108486) (lf 42333143965709)) (node (lf 11342766245) (lf 864790088797028387) (lf 11342766245) (lf 11342766245)) (node (lf 12819226783) (lf 7822320292945868685340) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942040) (lf 1044920335634071572) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 97316511015049) (lf 3440993) (lf 8560262135479863541828) (lf 97316511015049)) (node (lf 8707709974640019669132) (lf 14362632278) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502109321) (lf 94569274638376) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577847527) (lf 1107982275759226928) (lf 16577847527) (lf 16577847527))) (node (node (lf 100615582834835) (lf 13087408144) (lf 100615582834835) (lf 100615582834835)) (node (lf 864788446912512144) (lf 7084360451406527102992) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 102762974726248130400632900) (lf 963865983540887598) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547829) (lf 7969786148149640167432) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 11208417415) (lf 3522833) (lf 114359276273686) (lf 11208417415)) (node (lf 1351717) (lf 1008895937332641822) (lf 1351717) (lf 1351717)) (node (lf 516147) (lf 8265096191712208519192) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 85221278531592) (lf 1827019) (lf 1827019))) (node (node (lf 702640716170477700) (lf 3408193) (lf 135254426697816) (lf 702640716170477700)) (node (lf 15637815465) (lf 900819985864613942) (lf 15637815465) (lf 15637815465)) (node (lf 680003) (lf 7379454321087469649950) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 11007123492) (lf 1990885) (lf 1990885))) (node (node (lf 12013707411) (lf 3309933) (lf 12013707411) (lf 12013707411)) (node (lf 97318524510375) (lf 684626313297985552) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388921925) (lf 11274911784) (lf 44535388921925) (lf 44535388921925)) (node (lf 1049465172316979368) (lf 134150821412934) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7896026205551489900678) (lf 900827138058944536) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 64324987412517) (lf 8265042144118633463824) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 7822320306140008218676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105591) (lf 7674485122781442850828) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1597575) (lf 134156258083004) (lf 8707800028486463782924) (lf 1597575)) (node (lf 972861642219094152) (lf 810737553593761820) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9002857884217955877012) (lf 711652309108768792) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 8265105215404137693238) (lf 1777753) (lf 1777753))) (node (node (lf 84122371432581) (lf 3440927) (lf 96768163708966) (lf 84122371432581)) (node (lf 88859811084653856798556166) (lf 864785690750451747) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4094074909) (lf 7084324429206577840156) (lf 4094074909) (lf 4094074909)) (node (lf 794719) (lf 1044920335097200652) (lf 794719) (lf 794719))) (node (node (lf 11745239183) (lf 3440973) (lf 9076590807967389319204) (lf 11745239183)) (node (lf 59926672416781) (lf 13087801408) (lf 59926672416781) (lf 59926672416781)) (node (lf 12027736542807803314182) (lf 7379517371482252951582) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693605) (lf 882795697320525860) (lf 7315693605) (lf 7315693605))) (node (node (lf 99516339626131) (lf 3219847) (lf 99516339626131) (lf 99516339626131)) (node (lf 8781505959783715618958) (lf 711647911062257680) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130855844003982) (lf 100067101294636) (lf 130855844003982) (lf 130855844003982)) (node (lf 7449927727) (lf 6493920521460625080328) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 4630683653) (lf 3195139) (lf 6494001589552452780046) (lf 4630683653)) (node (lf 846763051944411276) (lf 963856087935901724) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16577388695) (lf 783709903146827800) (lf 16577388695) (lf 16577388695)) (node (lf 119311441764505) (lf 954873077803089992) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 1138699) (lf 3457321) (lf 135251742343216) (lf 1138699)) (node (lf 26940786663461) (lf 819750800632234030) (lf 26940786663461) (lf 26940786663461)) (node (lf 532543) (lf 7084369465202851627036) (lf 532543) (lf 532543)) (node (lf 12987084341976450695248) (lf 1062934733740933134) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 26939175837705) (lf 3539287) (lf 1044931877553094704) (lf 26939175837705)) (node (lf 97318390243469) (lf 1597516) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120437257) (lf 7896161313535881281566) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 1071947981182058534) (lf 7449944167) (lf 7449944167))) (node (node (lf 7822230220957885309060) (lf 774708755769425936) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751783085) (lf 774698305845559312) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 98967723868206) (lf 5839167571) (lf 5839167571)) (node (lf 13724904574675183108148) (lf 135249057988616) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2617319431) (lf 3260681) (lf 135249863294996) (lf 2617319431)) (node (lf 999903581552459926) (lf 864777994370547742) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12148088985) (lf 7822284261949826400280) (lf 12148088985) (lf 12148088985)) (node (lf 761939) (lf 117661971955796) (lf 761939) (lf 761939))) (node (node (lf 42334217805837) (lf 3506485) (lf 17180917830) (lf 42334217805837)) (node (lf 97318121824393) (lf 98961147322420) (lf 97318121824393) (lf 97318121824393)) (node (lf 11806492703664705601584) (lf 954848888547278876) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 843877) (lf 1107970730417373204) (lf 843877) (lf 843877))) (node (node (lf 114908697043081) (lf 3539297) (lf 1062968266563715142) (lf 114908697043081)) (node (lf 26941189349391) (lf 15033720928) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107668906121) (lf 8264925063722461151272) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 972885277557686299) (lf 1908841) (lf 1908841))) (node (node (lf 118208171548823) (lf 711652308504789016) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557187603) (lf 7084369458605781860368) (lf 3557187603) (lf 3557187603)) (node (lf 102762974726246480931749908) (lf 116559910174766) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986667575) (lf 7969876220142187741192) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 22541666230281) (lf 3162391) (lf 135249997512726) (lf 22541666230281)) (node (lf 88255274414891845003001860) (lf 13087522846) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564861) (lf 123155503644696) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 1062934733338279944) (lf 1663131) (lf 1663131))) (node (node (lf 774704907479523460) (lf 3522881) (lf 135255500439656) (lf 774704907479523460)) (node (lf 1400875) (lf 1008906383028650038) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 6715389548831227346974) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 13154607172) (lf 1990887) (lf 1990887))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318524477583) (lf 6198808649475800924176) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928820162629) (lf 8265105207707556298792) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 1044953871208480856) (lf 15906726059) (lf 15906726059))) (node (node (lf 48929945346069) (lf 954870333587488792) (lf 48929945346069) (lf 48929945346069)) (node (lf 11363716799950764785700) (lf 116557896908816) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 65426915254343) (lf 116560312827956) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248985305) (lf 7674512144379207122956) (lf 17248985305) (lf 17248985305)))))) (node (node (node (node (node (lf 90119) (lf 17248887001) (lf 118756651761676) (lf 90119)) (node (lf 1261056275853246472) (lf 10939990040) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12148170901) (lf 6715317487938654404632) (lf 12148170901) (lf 12148170901)) (node (lf 103366625961301253300994070) (lf 7896071254737473241142) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 79791760533807327459983364) (lf 3424537) (lf 91270471270436) (lf 79791760533807327459983364)) (node (lf 99517413499013) (lf 900812295390167080) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564843) (lf 8264852999531353325596) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 698136016963354636) (lf 6510321693) (lf 6510321693))) (node (node (lf 9961376916589078724614) (lf 3260741) (lf 134156391448686) (lf 9961376916589078724614)) (node (lf 11611234443) (lf 105564055633984) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115943859833552900) (lf 7895981169550786134046) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 14496784472) (lf 1925283) (lf 1925283))) (node (node (lf 29139004497941) (lf 3195253) (lf 29139004497941) (lf 29139004497941)) (node (lf 96218744414351) (lf 7379400270195359711248) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344237589254090412032012) (lf 8264925065921484406828) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1639370194860933196) (lf 1108013062084804712) (lf 1639370194860933196) (lf 1639370194860933196)))) (node (node (node (lf 1597587) (lf 1720445434319323198) (lf 8781316789903305113614) (lf 1597587)) (node (lf 1302683) (lf 864780749122306076) (lf 1302683) (lf 1302683)) (node (lf 11437260579116744491030) (lf 7379454317788934766616) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332287348761) (lf 109964048269376) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 110512261111941) (lf 3195173) (lf 130853024677926) (lf 110512261111941)) (node (lf 127005338443943) (lf 94568939356204) (lf 127005338443943) (lf 127005338443943)) (node (lf 1581245) (lf 6641611578635998052380) (lf 1581245) (lf 1581245)) (node (lf 15101321431) (lf 698139315632504846) (lf 15101321431) (lf 15101321431))) (node (node (lf 10671480967) (lf 3211601) (lf 7969786164642314584102) (lf 10671480967)) (node (lf 90673421238059478307651620) (lf 954873085252239432) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933166964805) (lf 864777994974527518) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 1071946881670430756) (lf 16443580645) (lf 16443580645))) (node (node (lf 117108525703317) (lf 3441023) (lf 117108525703317) (lf 117108525703317)) (node (lf 26941189365777) (lf 6715371526736136437776) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750395977) (lf 105564659515436) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986913395) (lf 6493929528659879837704) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 13221568645) (lf 3293443) (lf 90169885884436) (lf 13221568645)) (node (lf 1302559) (lf 10940022812) (lf 1302559) (lf 1302559)) (node (lf 12953510069) (lf 810731500911099928) (lf 12953510069) (lf 12953510069)) (node (lf 14564384921) (lf 116561655005256) (lf 14564384921) (lf 14564384921))) (node (node (lf 13624254603) (lf 3506477) (lf 127556503011396) (lf 13624254603)) (node (lf 57727112241161) (lf 954858789453594670) (lf 57727112241161) (lf 57727112241161)) (node (lf 516143) (lf 7379562406379015110684) (lf 516143) (lf 516143)) (node (lf 141302345490641) (lf 10403086356) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 10035389073414974177288) (lf 3440987) (lf 972885277557702724) (lf 10035389073414974177288)) (node (lf 103915460010125) (lf 1008922871206674499) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933703852041) (lf 123155906297886) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927751) (lf 96767425691696) (lf 7449927751) (lf 7449927751))) (node (node (lf 30238650343447) (lf 900809545336029200) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751766697) (lf 7379481334988652527632) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430134419) (lf 864786791067549742) (lf 14430134419) (lf 14430134419)) (node (lf 16443662549) (lf 6494001586253917896712) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4764917767) (lf 3293453) (lf 9002758786880050085908) (lf 4764917767)) (node (lf 319523) (lf 86866519416862) (lf 319523) (lf 319523)) (node (lf 1581209) (lf 7822320290746845429784) (lf 1581209) (lf 1581209)) (node (lf 614427) (lf 698139315229851656) (lf 614427) (lf 614427))) (node (node (lf 95117487743115) (lf 3506487) (lf 134154378182736) (lf 95117487743115)) (node (lf 11879653541) (lf 1008905283517022260) (lf 11879653541) (lf 11879653541)) (node (lf 12953575601) (lf 8265096193911231774748) (lf 12953575601) (lf 12953575601)) (node (lf 843811) (lf 882790749182656534) (lf 843811) (lf 843811))) (node (node (lf 7674638247921714299016) (lf 3228009) (lf 8781713142954398154832) (lf 7674638247921714299016)) (node (lf 25841409253391) (lf 6198790635077291409424) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044953874766045320) (lf 8265006128515753967656) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 13282128667113555558440) (lf 1098986071620747332) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 100615985488007) (lf 878300893584719896) (lf 100615985488007) (lf 100615985488007)) (node (lf 12148170899) (lf 864770298393133072) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771093) (lf 100067638165556) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577781943) (lf 1098953083654291464) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1138821) (lf 1153056760913527000) (lf 135249326424076) (lf 1138821)) (node (lf 10268893321) (lf 711654507528044572) (lf 10268893321) (lf 10268893321)) (node (lf 12685058213) (lf 7822122132363240767512) (lf 12685058213) (lf 12685058213)) (node (lf 122610110881943) (lf 109963377180726) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 79791760605869320014209028) (lf 3391773) (lf 118758262374436) (lf 79791760605869320014209028)) (node (lf 8412526040113757855906) (lf 963877533915988008) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1400987) (lf 7379454319987958022172) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 738675560435449868) (lf 15101305045) (lf 15101305045))) (node (node (lf 96216999387275) (lf 3211591) (lf 140753863966836) (lf 96216999387275)) (node (lf 8633859947400709554314) (lf 954868679756505152) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1026937276696404162) (lf 6715425577628246376478) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1876069) (lf 15973179502) (lf 1876069) (lf 1876069))) (node (node (lf 46731190509573) (lf 3342709) (lf 46731190509573) (lf 46731190509573)) (node (lf 131404458746023) (lf 6198817656675055681552) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114897932) (lf 7379508371979579588652) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429720636300764741676) (lf 76974940848136) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 1409359877) (lf 8657838145) (lf 96766553096206) (lf 1409359877)) (node (lf 10478020865789331144716) (lf 900805692213452828) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11437512784544503480342) (lf 92369177608216) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 48933972287513) (lf 12885524544) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 110512261243017) (lf 3326245) (lf 11811733552) (lf 110512261243017)) (node (lf 127005338427527) (lf 963877534184423468) (lf 127005338427527) (lf 127005338427527)) (node (lf 12684992669) (lf 7895990175650529263644) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 747682759824424974) (lf 14967038111) (lf 14967038111))) (node (node (lf 1187857) (lf 3473749) (lf 7969930279830390702118) (lf 1187857)) (node (lf 90673421238059478307602444) (lf 116559171977292) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874311) (lf 105563719991326) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 792724804284579878) (lf 15906676933) (lf 15906676933))) (node (node (lf 117110136348821) (lf 98966985793588) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416605737) (lf 7895963147455695224848) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513254010118275088) (lf 963864884029259820) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16443662515) (lf 107761266884616) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 9932685332) (lf 11074183301)) (node (lf 10551960982613777399830) (lf 783715955963707422) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953510041) (lf 819738700165857304) (lf 12953510041) (lf 12953510041)) (node (lf 119311307448473) (lf 963886874261880908) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 24740957888523) (lf 3211569) (lf 140750642741316) (lf 24740957888523)) (node (lf 57727649128457) (lf 13087653934) (lf 57727649128457) (lf 57727649128457)) (node (lf 12953575583) (lf 8265006121918684200988) (lf 12953575583) (lf 12953575583)) (node (lf 141302345441489) (lf 882790749048438804) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 79724190736521) (lf 3318163) (lf 8707800059272789360708) (lf 79724190736521)) (node (lf 8707709976289488486564) (lf 14227767363) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035269) (lf 774711499985092648) (lf 128107132035269) (lf 128107132035269)) (node (lf 6912794663) (lf 1062946279485440048) (lf 6912794663) (lf 6912794663))) (node (node (lf 47832447049751) (lf 9663963152) (lf 47832447049751) (lf 47832447049751)) (node (lf 864788446912544936) (lf 8264925050528321617936) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 48933972254741) (lf 105564793733166) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007221) (lf 7231916385199915925512) (lf 2007221) (lf 2007221)))) (node (node (node (lf 11208302727) (lf 3326223) (lf 91269531746326) (lf 11208302727)) (node (lf 1368227) (lf 963857187447529502) (lf 1368227) (lf 1368227)) (node (lf 499763) (lf 1008889885857775640) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 747682759421771784) (lf 1810635) (lf 1810635))) (node (node (lf 95118293082253) (lf 3506491) (lf 129756868477016) (lf 95118293082253)) (node (lf 15637749925) (lf 13087703092) (lf 15637749925) (lf 15637749925)) (node (lf 565315) (lf 123155772080156) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 1044920335768289302) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1543675923) (lf 3178861) (lf 1543675923) (lf 1543675923)) (node (lf 61026049777679) (lf 6715299469142098378768) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925323) (lf 7896107275837910876200) (lf 1925323) (lf 1925323)) (node (lf 15638257833) (lf 127553751547974) (lf 15638257833) (lf 15638257833))) (node (node (lf 7895918115861830975622) (lf 878307490654584856) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8929043885775664726162) (lf 900799095412162576) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8117540287063797563540) (lf 8265006135112823734324) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023669) (lf 9445777875628221857800) (lf 2023669) (lf 2023669))))) (node (node (node (node (lf 1138823) (lf 140753864851644) (lf 7674638245168773726220) (lf 1138823)) (node (lf 119307280490633) (lf 878296495806578716) (lf 119307280490633) (lf 119307280490633)) (node (lf 16443154581) (lf 6641539518842936737816) (lf 16443154581) (lf 16443154581)) (node (lf 1108004270019068054) (lf 7896161326730020814902) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 92919001325703) (lf 3522845) (lf 134151425392676) (lf 92919001325703)) (node (lf 1368103) (lf 878297596391964716) (lf 1368103) (lf 1368103)) (node (lf 4362575917) (lf 6420241642551826022428) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 85221546967052) (lf 14832803997) (lf 14832803997))) (node (node (lf 9731956871) (lf 3342663) (lf 9445480653445977653284) (lf 9731956871)) (node (lf 59926403964965) (lf 1008911876090257472) (lf 59926403964965) (lf 59926403964965)) (node (lf 1026937276495052932) (lf 7822230222052832739358) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258149) (lf 17181139072) (lf 7047258149) (lf 7047258149))) (node (node (lf 83418980840616371656237060) (lf 3342711) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8781505959783715651750) (lf 6715326490739862650896) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730767) (lf 7084369473998944649260) (lf 16040730767) (lf 16040730767)) (node (lf 130307833233580) (lf 6493893499862860808200) (lf 130307833233580) (lf 130307833233580)))) (node (node (node (lf 2483134469) (lf 17248821441) (lf 130851414065166) (lf 2483134469)) (node (lf 85837127663780156267462668) (lf 954852741669879836) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292327) (lf 7822194189957278826520) (lf 12819292327) (lf 12819292327)) (node (lf 123709622509781) (lf 8265105220901695832128) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 7379454317793297612932) (lf 3309863) (lf 129754184122416) (lf 7379454317793297612932)) (node (lf 8486322021408760414342) (lf 11543273516) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362592311) (lf 810733699934355484) (lf 4362592311) (lf 4362592311)) (node (lf 106390194929471084095537232) (lf 936833944174329870) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 26939175854089) (lf 3408215) (lf 882802288686039088) (lf 26939175854089)) (node (lf 130303739125925) (lf 123151745384515) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259986953) (lf 954849988058906654) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 972868789379727398) (lf 15369543845) (lf 15369543845))) (node (node (lf 7822230220957885309074) (lf 702640711203520528) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11215908654132681343016) (lf 6641602564839673528336) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 123709085524113) (lf 116559775957036) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007157) (lf 127552476479496) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1105927) (lf 3178761) (lf 129752305074196) (lf 1105927)) (node (lf 122608365592727) (lf 819744752982736926) (lf 122608365592727) (lf 122608365592727)) (node (lf 1499289) (lf 100065759117336) (lf 1499289) (lf 1499289)) (node (lf 14564270233) (lf 14362001484) (lf 14564270233) (lf 14564270233))) (node (node (lf 42334217707533) (lf 3391797) (lf 15972810822) (lf 42334217707533)) (node (lf 92919941079177) (lf 864790095440904244) (lf 92919941079177) (lf 92919941079177)) (node (lf 864796144030826654) (lf 7896107269240841109532) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1153045214564942032) (lf 1062934734143586324) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 114908697059465) (lf 3473761) (lf 972891874627551302) (lf 114908697059465)) (node (lf 8707709976289488437388) (lf 14362001475) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595131529) (lf 7084333443002902364200) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 1153018272033013808) (lf 16040911015) (lf 16040911015))) (node (node (lf 118207768879251) (lf 734172511369134104) (lf 118207768879251) (lf 118207768879251)) (node (lf 864788446778294416) (lf 7822230214356251344912) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 102762089264516544363790356) (lf 11677564974) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443416757) (lf 8560081958509419560968) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 747680011046158471) (lf 3178773) (lf 118757322850326) (lf 747680011046158471)) (node (lf 29140078370853) (lf 1008893184392585246) (lf 29140078370853) (lf 29140078370853)) (node (lf 516123) (lf 116558433779736) (lf 516123) (lf 516123)) (node (lf 1826971) (lf 936833943771676680) (lf 1826971) (lf 1826971))) (node (node (lf 774698310208405636) (lf 3440961) (lf 140751984918616) (lf 774698310208405636)) (node (lf 128104984289417) (lf 100066497495094) (lf 128104984289417) (lf 128104984289417)) (node (lf 1614019) (lf 7895963155152276619294) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 11141341222) (lf 1876163) (lf 1876163))) (node (node (lf 14161191059) (lf 3342701) (lf 14161191059) (lf 14161191059)) (node (lf 97318524510351) (lf 7822104113566684741648) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388921869) (lf 7896161319033439420456) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449976939) (lf 972891879123910736) (lf 7449976939) (lf 7449976939))) (node (node (lf 7896026205551422750854) (lf 83567984533528) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 64325524299813) (lf 109960827043856) (lf 64325524299813) (lf 64325524299813)) (node (lf 9003002018649834291348) (lf 109963242962996) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023657) (lf 81373255860236) (lf 2023657) (lf 2023657))))) (node (node (node (node (lf 1204363) (lf 8658018415) (lf 8781587004781436207116) (lf 1204363)) (node (lf 1269787) (lf 810733699330375708) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 7822131139562495524888) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 117659958689846) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 92918464454789) (lf 3473695) (lf 11140644902) (lf 92918464454789)) (node (lf 88859811120682653817520134) (lf 864785697394393132) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4094009373) (lf 774704902915325980) (lf 4094009373) (lf 4094009373)) (node (lf 6510338079) (lf 1062934733606715404) (lf 6510338079) (lf 6510338079))) (node (node (lf 96217938911371) (lf 3457357) (lf 8560262117887677497380) (lf 96217938911371)) (node (lf 33538124849165) (lf 109956263641155) (lf 33538124849165) (lf 33538124849165)) (node (lf 98531217821732469624815622) (lf 7822239229252087496734) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 90170355925028) (lf 7852564549) (lf 7852564549))) (node (node (lf 117108525670547) (lf 3416479) (lf 117108525670547) (lf 117108525670547)) (node (lf 8781505959233624260750) (lf 7822131135164449013776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065159822) (lf 864785691555921964) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1648378493627318318) (lf 7231790284410349322248) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 7674638246268285353998) (lf 4630814725)) (node (lf 990878240020267148) (lf 963856087936163868) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 100617327796375) (lf 7895990173451506008088) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272279) (lf 1008916274136842312) (lf 15101272279) (lf 15101272279))) (node (node (lf 1006739467) (lf 3375405) (lf 140749300564016) (lf 1006739467)) (node (lf 22542605918217) (lf 864786796906020910) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228309039) (lf 819740899189112860) (lf 4228309039) (lf 4228309039)) (node (lf 12987084341976450662480) (lf 1071941932995690510) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 44531361882121) (lf 3211609) (lf 8560226095687728234544) (lf 44531361882121)) (node (lf 130304007577765) (lf 963886874261880867) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333745221) (lf 8265096195010743402526) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 1098969578946330662) (lf 7986815079) (lf 7986815079))) (node (node (lf 1237015) (lf 878296495001272336) (lf 1237015) (lf 1237015)) (node (lf 97318524526737) (lf 7822194185559232315408) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430150867) (lf 7084369475098456277038) (lf 14430150867) (lf 14430150867)) (node (lf 13724904574675183108148) (lf 140746616209416) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4764803079) (lf 3293449) (lf 140747421515796) (lf 4764803079)) (node (lf 999903581552459918) (lf 878307491057238046) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1482921) (lf 7896071238244798824472) (lf 1482921) (lf 1482921)) (node (lf 761931) (lf 123159530176596) (lf 761931) (lf 761931))) (node (node (lf 80999653353768227677749252) (lf 3522869) (lf 118761215164496) (lf 80999653353768227677749252)) (node (lf 128104984289447) (lf 954862087988478004) (lf 128104984289447) (lf 128104984289447)) (node (lf 1441222253865320508) (lf 963856087936237596) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 876645) (lf 10403102742) (lf 876645) (lf 876645))) (node (node (lf 114910844559501) (lf 3162467) (lf 8560262142076933308496) (lf 114910844559501)) (node (lf 61026184060971) (lf 15033172035) (lf 61026184060971) (lf 61026184060971)) (node (lf 1044953874766045380) (lf 7822230227550390878248) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 57731139051561) (lf 972885282054144068) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 118207768879239) (lf 774708756306296856) (lf 118207768879239) (lf 118207768879239)) (node (lf 7717953587) (lf 7822239221555506102288) (lf 7717953587) (lf 7717953587)) (node (lf 102762974726248130400518164) (lf 8265105211006091182126) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13798700558169410289718) (lf 8560172030501967134728) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 40133852274697) (lf 3277079) (lf 140747555733526) (lf 40133852274697)) (node (lf 88255274414894044026257412) (lf 774711505823563816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548467) (lf 7084261378811794538524) (lf 1548467) (lf 1548467)) (node (lf 999920077649821850) (lf 1071941932593037320) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 1171471) (lf 3547567) (lf 140753058660456) (lf 1171471)) (node (lf 3154485291) (lf 1008906378532118582) (lf 3154485291) (lf 3154485291)) (node (lf 46734412161093) (lf 7084324430306089467934) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 573467) (lf 1892547) (lf 1892547))) (node (node (lf 1220629) (lf 3309935) (lf 1220629) (lf 1220629)) (node (lf 131403519221927) (lf 6346382602065745772560) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388872717) (lf 117659019165736) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 1098997066737025112) (lf 16040943819) (lf 16040943819))) (node (node (lf 48929945346057) (lf 963853888912908312) (lf 48929945346057) (lf 48929945346057)) (node (lf 11363716799950764785684) (lf 117657408552976) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 48934106488855) (lf 117659824472116) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105589) (lf 90169349013516) (lf 2105589) (lf 2105589)))))))
set_option maxRecDepth 524288 in
private def p37784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x495296ed2cb010d023e3bc8796811b0234000808ea5b710ec15b51e78416479a967c4f7259d4b663a79236a5af21cc44d52d5861a12423c1c56f0f0548fe91f8902a5a700cc30c52cf80a24b3a968c2670e9e0a7a8f8c75323e14b3e2a98514a59b0d8414e52cb90c24b26478891724a94b1e278874b0bfa147a962c37f23d54b0e10d82f301714b06006801d0e66178c28a433386820ccc24852bfa37a243a95ec94f116d4aee38187a4a5730d1407b460f8e221d9a306c60f0c1a19fa95bc767256b489c4b15283868208e494152b386c60a7230cc4ef0e3e173428246178c2e19cc30c52b18b7e18523d6c7ad0e661c32957c5cf0a094ab639985e32461463e27b918ea5571d2c301851ea5534a2c02f92a792d6022c42fc94f10bd4a96108806d016d4a8e020814f24d522d645a886d932621b2950c011001a07b243fc97d10fd4a7e17c855d01714a762da9216a537088c34e84c9104e45ec12752998d5a184294bc1dd0d5e185294ac1a70d2e17c2949c6a90dad07d602080b1002e03da0f8c1f5003207c27ddcf9b1f760fe47d4529184da012c146528f89761a7c904528d82e606ca93cc65324f123164c188c4a5171d043b352898e6e0a52943c5e10cfd4a163bc87a4a507030c079425f890611f4355825ea5030484014527f8f32166293ec17303dd49ee37886f30f4949e641b86d899c3035c670496d91e225b293bc74300d249d63b392739076258a13dc265006e0c8c13d527182e606e2937c0c3025949b6356867ea4d7030c07b51a1844e468433f458f899a163a36dc66b0cde166212ec6b104b91b6636d866b0db149a62159267934e23964cc88e4a4cb13dc39985170d2e17ac2725263869e0d5c18380f4a38f13548e34243844a090a930c0c301e9497e115822501e949762e087b4930f26744c3525b84e20c1c014523780be48da92cc857107720ec486851ca4af006c38652558e9e1476278851ca4a70e0c3d2525189e201a428f524f8e4209fc926c7bf249722ac4c5c97d13154926241848f0699491e13787570e1949168c58856a4870b843ab806f0569490604488a7914e48fe4ce885892cf259c468c99311a148f63b2923b853a48e68c58962919b266c466523789e214740449235921a266c42b5233860a0e52496c999125948c627b8555008e1452917c4b909b948b624c84de8a0713bc281522b89e21462914c8a5244f266c4865225a44a489c85282bd2121489e16582c5210d489684490b505824272911c26504f5488603680b2a43f01ac2cd521d89de1c5429d8502a43721944545219866a124290bc6a90da5485638a853f0ecd484e18280c9025948463eb881881fb05cc0da40f981f2003c07e520f8b5605228c9c4d32325482690486baa41b088c26081c7049d1f4e3e987c70e19482e35e920989c2481e4ac895b11f54816113825c8b1f0c141de839a8b13162432f858ea4071a0c31586b6a4031a543e6881ca3ff18248fec84f113906f640c881b0f5a1cb438641b7836e00440de40bb84da011439a841505da0a4a05cc0bb001a02e28fdc06d017120fe0288510907b002c41f883ca3f31af48fbc82923eb26844a851f392aa221e4cc8886a3e309bc21c82e3056d21768e6885ca3df1cf43b4509f80b6017402f8059027a40c483990af213e015c1be826f05b610e415851ed8e2e09ea8f5c26f0ea60b7c15a51e987da12424a0c99b12c5211642289410c65479e0b981f2a3cb13dc13680530051478e2e48632931b47843b34879933a21e24bcc99b12f12126424898c9d7f3afc33f51e1a3b625928efc73700a6144a8eec94f1211476e4ce88a6a3b317e431948af8b9e319a426c04f083606e21bdc84d115d032e11580ca86eb0dec1ba8490a3af035406b8ca4a39b25f44a0485591461af442a895c9133473444c51d58f320e6a8e9c759056d0ae613782b8a3a305e40f651cf82e607b28bac69322e947364d18950a39706b40cf802884831a5c12051c98b2e43428e3c6b1044e04ac12f51c5894a13b28e1c90510cb264c43251c1894e13b28dcc225237146fe483887b92fa21ea4b9c99312e5237e42a88dea37b26744814935934624d249dc87312a523064cf88c09273256c49d484f909e24e28ddc93b12b6239a8d7c225235d46e62528242a36f24244a788ac927f240c4ce893ea36b23644cc8890a35f1a648d751b38ece46c6481899d12c946be2598242a35b0c141cb4445888a46ae245839ea35309c41398490a34f0c141a951a597ee0ecc6d5485190a221c40a4488f91ea21ce4cf888e90a7214c43951a3850212a41a651a182f609728cfc3ff11ea235e4cf88d6a33b13e427d867ea33716f430443e587ca466618284a90921465e25581a509c946561ed842aa327089c0ed825ca3230bd41ea518f8e6614528c6c8a52317266c4585189820240ba8c3c9ab09ba23f642a88fc92bf20ec4af86ee9197260c46548c9934623228c2c1730051460e113825ea30316fc2f8517f91e645f64d18898a2f726a4450c95b114126864d189a0a2f312a41a751779342268c4795175895e090a8b9c4b9093208841d284e101a623ec11a917190a62252120c225034e0902272c2250481138e272846d09c51b061108687093208ca35fc2230d3e12ec127465b8d82196c35f516f896e138a8b6c783091e19fa8b5c56f0b31) (ReplayFast.packedGroup 6 0x44760e581c91a39446688c860122394dd66138d6f039233d29b9c36105391dae3b58108a6e3011c3948512a6df0d84966536d894a13929b5c4cf04b14da62698258a6cf0f9c0be484185ca01bc05a476b90da21023b4c37f24851b763b586dd0ed14d96355825aa31f17ac8c7536392b616729b0cf1f0cfd11162688444a6bf1ac412d535d8afe140a985d30b0a054d6e3928774a6b34b4438a803d12ca46f4282535780c60d843a1829ca5a31c543b248b5841e02da085c29d116a042a95ed2bd25a14d462bf921ca697019498d52aba55649529a3c72f0a2548f60b9923ca67719cc33c859aa65716843c3532381ca00a298dd2550e9e0d8495552f98d56460a975c57f00721c548d9921ca59b042445a829ca56f19cc2f852ab922e22e414e52a986fe4a0e3ab82b4a49f21ec005523d83de07cc26986b12305204e3968812a3f307f497c51ed89ee47e24d1c075256d267e16d933a933b14dc954499b84ca493a4ccc7432479265e3a193469327154c4c949958082265a4c1c06b26a125f6299932292c30164995495b8ea24c6a4acc05d2599253e0a892828f5b13dc3d6494d80d24baa4a5c4f12555252613291ec84670884119424b8446092a128c22304a109fe132827e84fb099413e4235844208d211bc221046d08be110822e84630884118450189de1402283c4ef0a0d094e1118252849f088c127424d84460932150c26705410a6e133829a8a3f13c428f429d84ce0a72290c4f10a4123fe29f934a914723fc451489791fe225a445c8ff111521d647f887491db256c476493192b62562490c95b126123c64ad89209113256c444484b91e2212a437c8f110dd21864788860908f253c4234915929e2452433c94f10cd247e4c1891e917b260c45e4871930621c246cc99911b123ae4cf88ea9087267c421491b933e246a477c9a311dd23864d188e087c725f41f1494792fa2652431c99d10c520e64cd88388ddf25843774669929a19a24a2c9470cd1250e4a4866891df250c33448ed929619a2475c9450cd111ee477847a91ab23b423d484391d611ea1f1c8d507c5002e421800a9083210400548399072002a423c8470015212e425800aa5f7089497d52e780ca4b9a94fc21b253d4b4603492d0a43314d490c528984da4a22921c26f248509ee38e827aa4ab01a492a483f89ee20fa8bac22522e905f6114817c861f09c418742b584de0ad2159c26f056508f6112823c847f089411f4245844a091214ac26d05290a4e1368292851f09b4147429184da0a42158c26f0561144627b85108a2f13dc28b43ef84e60fba146c26d0519096e113825a84c3089c1304259844e0962289c4f70a25143e27b850e888701d422151f180ea47c21bbc27106ed47ae03991eaa3bf13dc8ef535580521bfc15a52b784de07c408c82b08a331d0427892b70a3147ee16e815523f54d4e0e98028932f0bcc0ad80b086af14fc4cb429f8e86099c8e9829e86a30d442408356927f186449f8634a6a30bcc0aa80b0a55f14fc957534f82aa4b0a9a6c0bf02114d2e01e92aea47b0b1491e49418cd619bc2cd48b18e8222c44a0928a912b1cbc97a43e589a20f921c7c17903e50e2644a847b12b623ba15bc2e100de09bc921875707120e3c15b534987e206e291dc9530d71243603782e125b522e647888b89163099c27888b1121a0a7c28f841f0bf207ca15bc2b7086710cc24851ef84ce47bc1b1923aa68f0b143b4523d84ce0d8c91e52a5808e155495253458ef245aa9a1c74124e5265e01e921523624aba440c7df132e22028e9d2390ecd110e137844323a54d0641e890ea67f19e430d533d84de10ec3ac82b2a67709bc15b82b508660dd296dc26f25b54ce64a9892b933e24aa957c4ef0e2a4aba996c88f09b54a1e278932c8bd317a4943450589de141299bc267053d0dde3be8376a66b04c404453338e821472998c02f0402022a997c12300514cb62ff851ea567099c959532b8e864b32994c0c70cfd4c9e38a873d0ec94c9609e8088a6471c4c94552db8eb24b6a4b6c86112da1d92990c96d10c14c7e91f808aa63b05bc0fe81d0a633085498c531b85ee1dd2004c009021147e6028851292e31a748fc45a1933a25c22cec59d0cea16824c9c0470e5248c432880b68f7b1c7c2e987bc90d3266c434497b932625ea978c31d0e36160c9784217842e4c6602180b6a62f1e7c45c88f113014b3e39485e5259d23a64d188e908f54c560b781fd0b9e00f40ca53138402174431952cd84ce0b0c9665311a5fa4b9a987d309010d4c36392808ea6171b7428e530990c223c448b851b89e2146a983c217008602ca964c06925924b422fbc209016d17ce2f9866d0bed4b2696488b8a60b21243de53038fd2185a980d2bf0c31145627b8514a5ff147497ec10910da244297dc697047d4b7e33c86750c21240e481899d00d24b7a466c8cd11614be601e85cf02de14140e8890110fb266c43e52f78cf2184297ac4f7009a144a208c411080e1242979c05f25974b2c04552f18eee1e2a977c417036d097612e926ea3d70df48f552ed8dfe1c0401452eb89e2109495592d1257b4af448a52e98e8e1e7a973c7470a390dde1bb833501920c3a972c69125394b8e02f851ca433017c963499791e2265a409c79710264862484c26f056d21264248908a5c348fc04352df921e)) (q (ReplayFast.packedGroup 6 0x1cc440e551f878213b2a8ec8c30805546e3e68818aa33129c4199498aa2f12cc40d551590621b52461c8d91185543646088d72a19544e2598240aa2303348d7550f82fe175aa86c32b08f20ffaa85c8312a131f3c40c55078e5a023aa79c57129e5541625e8826aa071a4ca7f55018d261954a7fc831296d53f608e8394a9f7521430454f9894620cca6754f581da53d2a7bc65525c953d60738028a9e7044406554f18ad223baa77c5750ba953b63978514a9d746ec21554e9896220c43488818a4cf10ac9338826a9cf1954a72c8312985538e34994b6a9c3239444e54df8eae0acaa6ec0730735535625794d4a9b7170c0be54d9857e44a2a6bc897126553563499480a9a71cc414954d18d2652e2a67d1af0d320d1440d549789460ef4a4b54cd8b7e184aa65c0ef235d10a614c8428a99316d436c54c78b6a4a4aa62c8370caa530e34894b6a9831a44a4d54bf8d4e190436a54bd80e600a2a5dc693106e52e632a94b78d521b52a5ac83729671aa42da86910dad52c641b881aa95f20dc27654ad900a2062a55c6ab232552a62539498a91b1354a4654a78992209ca52d17b04a1528e0c38232a9431074245834ea93f1e646e280ff0b1d52760d784e491db23b44d4549b8d4e18fc36a5499878a525e26684eca92b1a4c9b654938fba209aa48c8372915523e1fa88e88c6f1a9c31b5423a8461612a43d4870b0d08de24d868901ba064411b548b8c92522aa46c11925f1522e34786d48c6f18dc36a548982320e6aa43c91f1125521649c89a8a9071cd4147548181de090aa3fc5bf28fb17c4a3dc5ed28f301449a35477809e0a32a3ac72b051d51ce34991b8a8e31a4c121520f81ae04041d38251241e21c444f546f89a210cc1cf546d80ba14d43a7808b246a147a9fcc72327f118d62e78635239a00f448393e8a8d71caca34c04505214f0e02c8137010908360b9820d00924f0a8c2c0712309519e9fc813d248151960ba83eea8c701cc9da48d58e2e00c442c885723b6462c4a4827d2776126c17f88d4a8c300c409e92412889427e045909f011923563a1805d27764cdc1ed84bf06e6232c46a545f8e864ef298fd31f0c3138362e98e0ca8bb04bc91b545b8e6e153497a528380e64a0aa2cc7430ecd515e47488bf06555156017854127d150d639b9434a8a70b2439083f9010a229c13e42ef809e0bba9a4c723269151463579182a89f489c28d47af8f5e0fbaa26c0750872242220cc04f08320a34257928ca897013c39a841b0525512649b8604a88f013428854458e2e4fe2a21c73700a6145aa20c08926a3217c9a8543f8e8214dc018943d8e2e50c2a1dc02d246d1e063c0830ea8731c5c39e898d27f14cd60168059266950de1738415052550d60298514a86700b439e813f286325b404453c7a78e09f2a17c5e5107d50b639e9274a8571c8c9119429862249aaa13c7290a9e4bd2a12c05327c1463e028918ea847247c4a154218e424fe29f0c2d927c14ace3a492b285df0bbc395941f88260a4aa0ec7230a0550463a4802d026250429aec72326b950663a39418a837153c3ba5419805a04fc91b53c7a78e0652a0bc173240950569be8856a8271d2402e813928230dbca07c089248a0a72a06c15f07ad502e03a93e0a8130cec4cf86f105260a44202833106ea124421b82b086770cec207828ca80f0cc424851918702139c8c85405805a04c4a01c05925ce48d40434347881e0d1aa00c06f016d4ffe2978764a443084491053fd8afe35aa8d9d1b30a054fee031936ea7f300dc18c9222a6df02fc099936e928b24b44a253f78e6a0a4a4b3c3b912ce1b729fac66b0c294fce25491a6a7e30b141b08d58916b01b445a53ef85e2011403793e0a7db1cac14853eb858a4dcc91c9214a4db16fc93653e98b9e14129f3d37d11490d1e1a3828ca7cb17fc296851ea7c71c8c91191b70a094f863a9872b27bf242415a829307ca0a429eec73705254f6e5f98b7303922e6a9ecc7690b394f5e19e8290a7ab07f49e9d2870bfe21164228912a68305bc05f803526814f46036820f01614d062789341250d4f3e022828ca79b1c5c4c6524f807a13bc0b7924f2629148642589170a414f2e03782dd01614f263589204a78f21ec45553c5808e155c05a53c38bce06e29e0c03f0e2e1d944b291db24464efe18892a2a77b1c5c3b35349807e141413e85c926914eee3a182c705394ee642188e308554ede02e82c726614aae3a7806906c64aaa9dac3910eae0ae2941c39125054a1e0339286a7671e9c30c87df128e241a9d8c491275f0ce49cdc77d27354c2e01c857f26154eb635d88eb12a54c2e2d78927124a46f4913930aa5fb0194973836525f94eae1f6925ca7530c3438653a78ce619e42cf53a5a3621b729d1c6770cfa166a9d0d2bf25cd4e7e91389630ec14e762f58516a73703141875399a3621d829cbc4cf09d94e563e885eca3871c6c05f8039063a038c8e18502a43b15f490e41f5868a07d29c9c3f108d54e4627583d4a71f13ac1eb538d8d2220529c5c8730d814e262408242a70f1c4c3b053858e221d829c1c43503e54e0620b85eca6ff258c9bed22724a94dee29186dca6f31d0428e922712c64b423bfc67f0efe1e929bbd2550e2a489c4b1928a8f5b1de43d6535192d61b7288ec03926a1383638f85049a67447469981c71c19) (q (ReplayFast.packedGroup 6 0x4f416a8f3106c61d2402e83b9119a0a7254bc31d044a160c38d92f11b0a327c6c8897506c64774281850703223b2c73382d90a863b5250dc2bb0eee01147318a1705aa3a4250bc3630e92017498b829c9077120c247835304521224115883b152e09b413a91e52b46285c0148ebf14360c74acb8ea11d220e5c1b18ace9437123c11284891d3e3e247b18f711cfa0e5c79d8363158a037450d4e7d8e8e00e415d82d705b239f47c0813d0a563d3e02f8f2581124c849684ebf8906123c1a98ebe952f120c2478353152e3af475fc2290456569a75ecebd2b2a3a7a75ec319063a3c92757ceaf06ca0d8479e4eaf8cfa19dc338867b1d5e0d8c75f4a978906123c1a98f4f152e3a4a41dc483091e0d4c41d8f4f1d26285c54bcf1b064608a4115959d0b02160c7a48f4509ee00a413786f91e5e144c2a8854f1ce20bec15f8a7e942f3a4c7a78483091e0d4c1148225045609b48f295a300523d1415d85830e3600e47a38aa9146a034c4e58a171642140c056890b1ce22184acf4a178a5214ac7a682f11ce120ee241848f06a608a4244822b142e3af441d83952b4a56a48f295a3152e3a447438e951d2e018c98d85290a563a741788e62952f0c74ad68a96ab531224241848f06a6285c41d83951d7a08a411595ab063a56a454b802909ee56b6ace85831e620d8475955ab9d223a1c747836106362a5aad4c483091e0d4c75e831d1569569650b82290456569418e95a79572569aad1c2290456568aad2c2bb2b5120ee75e8483091e0d4c50b859710760aecad295a99d220af41628e8f27da3a72ad2c22904560c74ace959b0b02479479a82bd211920ee2cb82290456569418e959d2b36160427b91e51e6a3dac014908d0e9e01a437c827b0a262294291883aab4b165c114822b2b4a3a3c18d959d2b3613dcad3cab5005156962cb8229045609b48f280292b362cf2ad1c29104da1bdc01455a18976137aacec22904562a9c5548028ab37566c2c0857d1d29566e74c85831eb53dee7bd82bd059239ba7bdcf19058639b276bced705960b1478c4ed79e460af479c4ebd8906123c1a98a17045208ac79d8ed7005209b479282bd1d7a3d8c7b8874f1d3e09b4792831914fe089450a80370df22a9c28980d50a4626f491b80ad1cf93af6241848f06a63cec1368f25057a3a7c18c93f9114a2a9c8c5857f1ef63dc43a780691d793b5e241848f06a6285c79d8e9f09ee3d8c7b880390e9e01a476b8f2506321c8c15e8aa9244615fc4528f7b23163af69b985971d793b5e79d8f710e9e13dc7b180390dee0a4414a82bb1dae3e041788e7d027a14ac91b4ed785763cec7b880690e9e13dc7b185290e2a3b5cacd89150a39566e034874f0456089c45b896b26ae0a749ff8ebd06b23dec7c5c15702593b5e27b8f631ee214a415d8f3b00d200e473e813d082610540448ed71f1621648de8e0c942f08a4115826f005213dc37b959d1d3e3d8c7b88039142e3c9414882bb05ae0b6473e8f81027a150c552c741246d285e27b8f6300721bdc3ab822506322aa450b857f01aa3dec5528f812b360aec16487750ab639f2acdc4f71ec61c8c18c80391ee22a041728e7d0a56566a552c9bf1ee213dc7b18529059625245528a81115a02b442f8e7d2b3f017c044559dab3a565a4c6c98d1291567618d8ab8ab37017ca335599a3b625943b155978dee565c18e8ab8ab2f3a3c16a8290952f08a41158a97152a00a2acac31b1d1d4d66137822904564d6415d82cf1cc6011401486f705214d66115822923ca3a5439e826f26b200a437b8e97052214a416b92e31cc54d66115822923ca3a54022804f1cc63a242a193590ba63a8c39a82d52b21564e045805f1d2d484634a84ad242121162fe8845258d564620a828eab1f037411a558d8e5e1cb42f6558b8d5e1fa40f58614ab1312dc21384df11ca23daac3c27104de0e52ac2c6872945560e8d780492a9156060f281e90051555e34e82210d0e23aa20dc41b2aad1f263e487d50e1955fe1d8807d029955f626986af03d64812abdc4d303b60962abcc6af03ba096aabbc6af03ba4812abac4d303ce0962ab9c6872ac555c6343956312761aeaab7c6872ac624ec35e48758cb6052443a895caadb0ec4040814caad719e433a861488e30944197c8990d750ca61978471065155a64d0917d099254cc128879901fe168aab3c6ad267e168aab2c5bf0d5a18e494c861325371f640df929aaac7127c0698234aac31a5c41887cd2ab9557e06680ff02d155762598818aab716f431185d8aab31e14a8bc6992a2d552634c9548aaa3125c1d29550aaaf1cd414a51978d32465a2bac6650aea175a1cec6ad0b450e661ce84870731555635681d70c8e18520d2c4ab0349554e1d1955185fe0caaaa7c82d296d094e0df80ff04a555360d385eea53b195494e554b8d26465aaa4c4b309c9551e3ac82b2aa8b0e8c46155438f0a54eaaa0c5c702f954fe416953aaa7b195436a553b894e206aa58c691094e52c2a9cc27707f5190635386412a6f20d434886d4aa6b01cc158553389921a9441455318ae2032a0d2c1a5047954be3988290a5771bf495d529d8d264a72a96c31307f554ae21c8075239d475607f91d4aa5323a445f8326aa4f1a4ca63552580ea0ac2461c49b07b609dc1fd88c3065d548e398828e8c6f1a3c31b55218e6a) (ReplayFast.packedGroup 6 0x1b728b6c779248d3e2e1608f1a9f1308a411286710cf606d47c0d38103653d1638a87171e8a014c78d4f718e7e1d9a7b2c05f1e8d3d4e15d82cd283e3c6a79dc72f0a9a144a76cc5cd10893af67a58f4709ee3d1433b86710cf6200c3fb8f530bda3d5430885cd0bfa2d0a562c22904564bb24bcc4830ce2200440388188147028c77c4977882e20724b7c2cf1549028e0518f0a919f112c484483b817e04cc07140a38906123c1a9883b014639ac46780471dfa0c74562490d9e0214a478448cf8056398c023804500863a5475e8e8f119e3a74486896f2b3620047448e950ce219ec74d85ef0b9e36b24b7ce891d2a19c433d855b1d2e200474d85ef0a4e173c723490d9d123a3c74a84830ce2123433d8ea3083a17d44bb48cf8e360b2c4a491db12ca3a5c294928a8147028c74641818286165c74c40a3814620ec0158483091e0d4c09e890d12de233c0c0896d0b2e3aea4b6c05f0e220b3c29b87412861060602f84f1027a0c7401580bf12da25e47b0805300a23c8c76a8265059209ec45288a9115a20e4432885f01be06040424979827a14ac3c4496d8e220b3c29b874112da4cd2467c02b027a0c747b782cf12f2216445988cf07720d6476c80511da2165c75a935727863ccc0fd8757057210e47744ed9958a3d624bcc7110cfa08a433b86710cf608ac8de91db04f64d848f28f590b06150c281496f92de25e42c08f6a92f304f418e80790906123c1a989789a9f15247b7496f921a04f418e80791076120c247835312de25e60b68bbc92df017c09e85812b363de402982cf287e4232486c4830ce2200c40e48d38a0648fc04447898b06470a051c83b00260054241848f06a619f433b84890ce2123433d916d0f120e5c05182bb11a60b241678979121a3c9c4b78f8292f3123433d8e8f1d3a25be395875325b625e2486c6710cfa20ec33b867b22da123c2448789072e028c15d88d305920b3c486839b0056004c00a848306a604f44b78d4f0b063d626a7c31d023a2ef24b7c96f1ec21c6c97885830a562f064ba91dd0a0525be18e8753091a19ec8f892db12de1cac4bcc70d2b221ed24b7c6770cf6186c78e8ee11e56160c3018dae921b004c00a848d0cf6014c4b78f2291a7028c15d848f09121e241cb86710cee19f433d916d1076004c00a848d11a6243427e8e7d059639ec4b7c7530e524b6c38688030f6924364698e630f123c3c3bb83591db239ca469c48f09121e241cd811d1076011475e80470906123c1a984890f120e5c0518f0f044a19dc33d88d31cfa3a541658f61121a47c494f8f691dce3d7c30a8601194236bc06a8bc091a7123c24487891076011475e86710cfa010c3bb80a3072e0d64015848306a619dc33d88d31d1e4bc44b789790f3e1d1c9b048d38576120c338848d0cf60b2c46985831d3a3a24401929f1d4617c420e89778ba60fe46c948d38e361ddc1128c9f0f1625bc4ba897712f247741bd879f0a0e09fc39d87450322242421d8edc81471e2441d802b11a6028c73e831b0e3a488c45289791a9e39fc0238f649a9f0d643bb879f0e8e39d40238f588147120c247835306b2028c6a787771d3e398c76cd2f112de25e49748e749d3f011477a4d4f9cfe011479340a38e3600ac112831b2446229445488ad12f225cc8ee8e9f1d4239fc2c18043193e353c05185069d3f1ddc3cf92f11d3d3afe8ed88ce9cfb39f402980471cd939f673980451e39234e24784890f120e5c1ac883b0056234c75e8e7d0e3a488c45288a912f223441dc8359027a3a843bb879f1d3f1d1c74b48d3891e12243c4839706b220ec2418353045208ac8f288d3027a3a8479d87771d2e1d1c02f879f0a3a24544bf48d3809e08ac11491e506b200ac1138e9f1d7e3b6479d831d0772233c46985a110be4bc40428ecf03f207ec7738f6388724a8279dce950a563a5a76cc22b04524794044885910ae216c8de922711a20ee418e8e951d121c6ca2a8e0d1d363a8c9ac88011d393afe1ac8ea11eca0c742c18d4f05b23e0c2a189669d3f08ac11491e500be3a5c7b9831d0772233c2d092f11eb139f6015867d0cee19c433d8ebd1d1e3c9c09e83b9119e234c2d0885f25e23c740288ec91cfa021402f93609cfb08a411381f903f63b8450bc43903d91e2650b87891de92a5e34f84708f132a5c50b878905763dec16482cb056a1d4c73d47899cfa285c78787771d7a1c7413d88a912e61e2273eca971076285c7878ebd00563a3c731871d0592488c452918b1cfa3a7c748805d25653a7e747871d00560b2491191db12ca3a7c1718e9c9d3f1cf43b285371d2d39f6241848f06a6355254bca971d1930d611582271f152a5e41d80470906123c1a98a171e1e1ddc75e822b044e2a5c61a871d04f622a44b988d125e21e2cacd8d851f163aca6c2c36502660ee261ac0470456089c78e85831b0a353c1b2809f025a3ab254bc047152e2b1478e4a978576011c16582bd1b66160c7b08a1b1e61028e0518ed9031230d250bca171e1d286e3a982b4942f08ac11491e510760114241848f06a61ddc50d8a971d2a398c38d8a171d220ad43a98e971d3a14ac02f82cf2859285e1618a16952f0c7454b8ac58b0636ca54bc31d1ce62a5c79882b50ea63d841678d54952f0d8c1618d489437013c022822b0452479401582bb050a286c18e8a971ce6)))) (q (q (ReplayFast.packedGroup 6 0x4dbc75d4d4d8cfa123c33b848928c52b0624784891a9a0e5c61a8eaf158214a47998eb51ee64d5c4668d849a9b165c59685291e663ad43a193fa9517028c247848304da1c1c96c490d8e5e011c2a88512919f564c2f180df1df2123c2418489119e09b4137834d1dae29fc4868319151630d42cb8396951709bc74884892b0e3a1c1b08a82921b0894509826d1d1e037454548cfab3a120c24780df119e01141a6804300565654ac985e31df23a7c7468efd1d8e0c6436e88ad23ba4abc7838559121a3532acec0df119e0114aca8ef905963bd2467d5951df208ac114802915260b1437b8ac50146123c2418a8d069a0a4c4678ef6ab37243477e4a8d8e0a2a32acbc5271ef9565678495938bc6037c051867d091e19dc24487250ab61dd43a8875328c70e5c61a85a2a88b20cc27652d18a521d0496845e381be178c1709444a8bf46dc28153cda79a1b72a22c5e325da4a0c9d1543f808a568a003c57f000d4ff6a2f8e8ca6b319f433b86710cf63a5c18c936097df3aec1b08f3897771d443d24bad9e323b5c9ab8f2295472ed404f8d48939708a411584f7008e00a22f1cf01287e120c24789cb069a3c0c06f8ef901463a3497694450bc62a8c29785251ec12a8e76b8141044a2a8c5d68bbb013e4ff477e4bbb97de2e1c06e8bba975b029c0508b7d175a03745d14aa39dae0504114822b154600a22f1ced7028208a411580470052178c551caa31dea0c649ac80ad13792a8e551945f86323bd22f1c483091a148c297852d29da3c8c7be85e30bca0c647c28ed5083a0fe454c54458146120c24789cb069a4c329bfd37f28bd50fe3828483091e272c1a680a3151b1bdc3cb49cb9e06037c7808ef91d1a08ac114826d008a00a48f28efd028219c433d857f0a4a272c59080ad151a3bdc1628f090aba0bbc2f78f071d8e173c5995359845208ac53f8a8100514b661a68796924f0b0c96c4863845208ac50b91e526b1001e29280390b5e4c2c493800710c6038aa18c7c310314ed63e187b4a74b1c94246867b0ef21c3440187f70f694916044924525654e061148225009e104c10c81b281bf037c7a78f08a6b300b40198e94908b173c42253519dfa14ac780532197a22fb4977c3a517854b8e70692d31da549d63a39236a437486c0714f4f890619c4792c8091cff200c40c4df39be614d42958f5e9be73d642a08f6c942f00c40168e8e8a3f17e428f4961891e12243d28597072910ee3f887ed1031037e051848f0452120c11580df087625848f2834d1ad525860c0896092df14dc7b5443b81be3be421d896f0a6e3a5c4d6c2cf0cfa19dc338867b26c23dcc38b94450e7a56624b7c43b1df2398c73f8e6d0e7a1c5c1659599288910ee06f82290456479421d89619ce614a473a443b845608a48f281818a8614dc7ac40df9df239ac167843b030200b409e80df154a04f4016822b0452479416782271ee63d64993896b10be427c04481f900ba016c7998285942e3ba206fce6b1df20a1421d8181027a00b4115822923ca028c398826d059e08943bc896f1eb213bc38a85971d6a02fc02c933510b2215c8de8863231621a428289610212172479983590f2e1d5c15a831105060a0406f802903763b440c28191135a20f24b7ce6b1df210ec0c0813d26410606115822923ca3be474a896f03023a824b7c22b0452479474a8ef9059e1cf499389631d2e489c971418180663a5c0c0896e9ad71cbc047418183024bba21dc2851df239ac167843b1be600b409e8d6b0e82017c98b80891e42217c4b5876525a21c3c3898f1d1e523a662a685e30a1d37ce77c82cf1d1e1c5c74b874100be49d2142cef91cd60b3c74c8f251df239ac1428ef91cd63a649908d6b859e19f433b86710cf64d84a30943900ba016402d8f731e663ad477484392769334e7ac93171e390a160168e99059e1d74114822b23ca158c1428aa51eb10a1601682851ed61d047a7428584da00b41148225045644742bf92eb12162c846b58cd30e8221840148285213e013c6f981871da14c6e06788389e4b08a41158e9726361d0402f91e51d2a00cc7924e99828604f474c5321805a25ba98dce8f1d2e4c5e02f943ea5ff022402f8f00a5df04dc09e8e86a5db19f433b8598933301a44cc52e9817e04cc97e51c380ca4bfa36ec2cb288910ee77c8229045610ec8e18e631ce6479473682cb288a476c4b2822b0452479473682cb0db9470e77e8ef9059e08a4112822b23ca470c747871700621b744b2896b23b6217c13e959307e207e40ff82011d163a24946c0512519470e8e1813d045608a48f282cf26a200b41148227213e02240fc81ff00ba3b8450b8f189ee347847b851c3859e51148ed91c2887710ec77c451f80be147a21dc43b059e4d4421d82cf274a0b3c019871511fe141430c85c925da04f484f808903f24ba402e82251e7e4bbc76552e9a5d24bb61128e891d46105c0db81f90416022c02d8e8aa5d30894113813d213e02240fc81ff00be3b44a9581b7082e3bc221dc7151cc600e421d82bb05960b147368e6f25d223fc30c8e6728963a02974d2db1d061cfc9cc443ba5d21cec39e873f0e8639fc7418e6f08764b6c15c946305aa0d647328e6d02660c644b352e980721c5411482250ece0d5c4b28e67237a476c282861927f217247408e6d082e013c0dd51c392ca) (ReplayFast.packedGroup 6 0x20e2431c8632b3926fe97680731dad218e2f18e6f10c62b1400680732b46478c0978131137e3a728f1c2bb056a178c7378f112b3e218c7be8f6f0bfe14d4791803103fe016c9874ac585760ad42f18e6f1e22567c4318f2300623df40ff805b25b63e1c56291e310ae021c29a8f6ea3c7489c90c8f6e801300240e84ac58bc639bc4318225025e2b14ad181311d3a0d1407c4f11845219dc33d822700ea110c21c861103ed3b5e0ac8ac49d631cbc27b8f210a9609bc33e82290cee19c433d822b00a200a49b080750e823b840ff85ff250e244c8e691e30a2d218e1668ef4856b218c2f182b51dae20347584ed78576120c3388731067e56449c788189d630aec73792ed274526fe112822b137d0ad64068ed7068a0aec15a800d2a5e218c2f18eb11cdd3b5e15d82b5001a54bc43185e3044a08ac07d8eb1101a39ba758c07302c90ad643185e30576120c33882b51d6254bc19f804b2b22206427583cf023a0592758c80d0576178c73792a910c619dc33e92ed0b3d0ad62f182bb0de21bcc39287311cde0ad440583bf1d6139be76b8e6f1cf5218ead2959d287e057c15d921f0e6254bc19f804f101a0aec14783f1045608a48f288631dfa3c2476382c70a863bdc96d95911e2a3c443d38e0d109321243de521fa43e5672ad2d59d05760034a97921eab473aec1668eacab3f3bbc1668ee0ab3b178c735543f8bc639ac15d921f0e620cfc147845b07ad487e4068ef5059a3c2276bced71e720afc7914ed7858e0b3478c4e6f9cde0b047364df98ea64d6a562c22b044e0df409649cb841202c24dfc34501e52116398834b0521178e15d85e303f2085410d820f158a26fc13792db139637e46a68edf1e023c1c7638efd1e2a019c4224df98ea6115c48449bf9e9e26fa639c14f02aa027a562c06b00de2b144dfc2bb137e487cace8ef4958b19dc33e959e8bc719f433b85e31bf22b14035806f00da3b8c77282c52b452b166fc85e3057608a4113809f008202dc562943f1dae3b7c0f781ed087a31ca76bc2bb1dae51347708ee505963bbaa1fc34b287d568e777959f919e168a6fcc2bb2b3a178c11482271dbe01b40f781ed087a10e477a8df9243d5676022952e9bf319dc33d880d0c2131ce33b867b0aba18422f1c5e3001a010404f8043008a011c15d8c730ce2120c246867b1d1a3bd477e8ec71e0656742bf959f102210742fa8df91e21567e241867110323c5c72c86b5100a3c1a639c16101721564639559d8cee19c4369c6d710161b4aacbc7250f2d31ce33b867b037e184c33885ef1e0231cc78353418f9e1072758c4830ce21e5c39688188bc7178c4c18eb12745487e77b82c11e11178e7588f891d620aec05885e31f17053c9d14f898cfa19dc90f4ed79dae3d347c58f2e9e4b19f433b921f013d3ac6758815d02c2027c03784830ce23c944df4c739d8e31cc77e4eb1921a06fc15d86770ce219ec05c80b10a4615642ad805700d601bc3098f890bde565cace87312a5e0a441a58eb11ec23b547b78c731ef93ac61338743058a3ac47498f4b1e8e4d04766559d8cf619c42f78677037e184cace959f2b4631cc79082c11ef9568e7b782c11e3d567e78e82c11ec1567676a82c11d9154be19f952eab2f19ec33885ef0cee06fc3098f371e663cc47658c738bfe173c0fe8c72a86f48fc99847358e6a50daa31c90106b2518aacac20113394f1e39083f9278d564e8c7881ca8c7462c14e545f809a497aa19c52b0a394ff60ae8041016949069209222a7f719342b352ed80e64aa4976536f857e02226fcc3f90ba637e2966c36f0e924b3296cc6a504a1353e2988d4ea55f1c4416387649e873d5c1618f429d7f3d441618f3c9d5f45fc26f4e9f9e9a14dc7a34e8f8a86152c7af4d8591ea136a61ac5490e2e0b34a194ac1918a23e2551c62903923bb24dfcef91e120b1477b49bd937a3cbc1678f38937b0b0c1638f4c93731b7475f83b892c314c4a0c48cf803600743a893a481bf07fc2ff946c8147027c77c8e8d026604f4755806b1cd5027e0518ef901be178c48688cf013e148c2ad89b912c20b5c7468efd1e123c0477b81330e2a266475585971e1d25864dc80a301be178c48688cf013e156c29182bb1df23a344b081330b2e3aaa4dcc0a301be178c48688cf013e02b40538ef9091e08a4241822b137200a4136834d27fa26f24dcc5e301be027c051890d119e02b429182bb1df2123c241822513723a34176834d154603744df4aa39dea3bf4545c03f0e46517c9fc409f8bc6028c241848f01be2a2c022834d013e023c48688cf05763be42448e8d1e1e2a8c1cb82e52b362582551c0451dea0c6461a8eab02660d9455149619e123a3477a94391e1d027e051872d0de61bc4241848f01be2a2c022834d0bc62434467809f1df219c42dc8819106a3a3404f8ac11d1e0b844b04d4d9b0a3534294853f1ed93a3e247848905c20e5a6c2cf591ec214cc7af4d4dab2e3dba560cc35264204cc7554a8b845208ac54586f70df200a2545c0a301be178c48688cf091e08a4241822b151600a43828ac105e24b62560c22b04522a2c014870501461e5c746822b04522a2c01480a301be178c48688cf05763be433e848f090619dc2448311069a0b5c6a68ac11eb23cc43a0806928c62434798859726de3aca6a6cf391ede1d3c0348d4d0b2e)) (q (ReplayFast.packedGroup 6 0x9bc2f183b90dce3dcc39e8845264e25ac42f8089011a015c02d81f9050921160fb8f0b045208ac7ac84f7009a00a43de805728791b9e0fb8aa48837089411586e701ea03ec0a9834b21190ee613781f71e1608a411580010056000c0198031005e21143de92fd0dce01cc01484f719a63b3c1a5841b07723d9a3dec67d044a19dc338867b04561ef49b04845844a08ac3de8f268dcf089411587bd1d59178e15481f71e16089411586e7091b00ac422443b855207dc7858225045610ec3a1848d1e8e178c91b884580623c6c3dec34b01f51236246843a8bc700ac91b448d9e1e1d0c02e81f723dd10ee15481f71e163ccc79e805f262e3c64398834b00960a5420a8f3f07731c4ca1642a983ee3c2c04f80a3001a015c154807300e20ee421d85e30f7a3a447998ee31e7a00b43a0941901123cd442b885f244e25ac943848d1e763cda3dec1f7013e0aa403983b91e1610ec2f180710f7a00b47498e9710963a844cc87130fde3a8a3dec743013e015c05181f70112215c8c593bb0f7a0d8c91b8f468f7b07dc3a180a3246e3dca2f1c09f00ae028c7a68e9d1e723e0c01692448877027c006884508761ef47b7443b8a6e178a1dcc2a90b2e027c1548073014621741dc8f4d1ede3a7479c802d124d0ee60fb82a910ba0ee4785809f00e201cc051843b0e8248dc016884b0f5b1d54942443b83ee027c02b80a308750ee604f807100e6015c1ac811507723dbc79987ad27750ee604f8057014613c41dc8e9d1e7200b43a7940e8773027c02b80a300f208943d693bb1e5e3a447719461005a3c644e78b8d17ee02242b3885710b64e044688ecb077205bc98d47ad813e015c05188b710be1eb4044485d9a9e25bc7bc484b9d3a3a2c7488ea50a6e25323d6c02d1d1910ee7b78e971ed600b42a494408553027c02b801d014607dc78582a90e6210ec7b78f471d6a3a5c05f85e3266a215c8c5886926ae3ccc084835906ca3dcc3bc92bb248d178e291854323be3d6221dc09f00ae028c0fb85e30a6e1d04a1d87410a6e07dc74392590875178e04f8057001a028c0fb8f0b1e9a3a7475d802d0f7a022442b918b0bc63bbc03a8f390e9e25622f1cf0b1e9a3aec74e809f001a1ef49748f83014601e40df80770eae178c1ac92848bc73c2c00687bd00ae07dc016808910ae21a49a642a9813e015c05181f71e16285c422808910b2476c1548f6f1e8e4d644a48f1e8553178c05181f7142e3c2c4228aa5013e01e417d82a900ea028c02b81f7142e3c2c422808910ae489c42c91db00363d347918e9d1d763bbc9fc946725d2252c7b087211f063e1c3d68f84908b492404f800d1d3e211429b87bd8f7a14c47bc48459ede3a5c2a18f591ad626b23dec5370a6a14ac7be8f3b1ec11b9e74f8f471e9a3d4439e92368bc707dc051807902c62eca246cf391e7a4c9c798443ba66a3a3210fcf3506c23ada0fbcf0b03ee0aec10f959d091a092404f89bd00e610ea246c48d1e9a0b3478d448d859e0b24791443bab3a19f433b85a30ef2087c15d848d0cf626f43ab944d08760b3c1648f6f1d763bbc79184f100be04dc3988249013e3a7400e800d005a02fc92382930826105476a87b503f605bc99e8359021221ac436883d1222216c3739433010e3d8421ec52323bd10ee10f82bb1d3e3b947a38f4d1eca0b343a08f1b0a3a1cc41248917013e028c7498861001a00b40438f5303f63b3210fc4830ce210ec10f82bb0492027c00687250526178c73587bd1eaa0b0c7a088cf0ea6112c21e47bd908a178c73587530ea23afc40487bc908b087c15d8249013e003439282930bc639ac40488cf089610f475f87bd903e3d0a21ec48f091201cc1cd82b28493012c422421f8bc6087c3a982491cda47c42f18e690cee19ec40688030fee18547408e830bc639e430082bb10123a1433b867126b61ef421e8e768f7b148c2a78e751ce6019c4a5803f260109262f1821f0ea60aec33e86770ce219ec12491f11dc2016c404880d10061fdc30a8f211e523cac0ff860126b6148c3de854f26c23b6478e47bd9e423cb433b8671211a10f636886b51cc1092615d82c904921ef4404843c8f7b123c244933d29ba4b6a21ec2491eae3d4440f8f5484931d4c13793a5101a3af210fcf7b1e5e3c6c15f8e7083ef3d3c78582b50bc60aec114822710c609d4398952f067e013cac8800d00560a3c1f8821f049239f473d8e791cce3a0438a853f27d2173c483887b239a262c98a87bd1cd21e9c741843d03da07dc0fc91d884933c241638ef6843f3c2c431873105760cfc14783f12b220ad4a978053009e17cc015800d009609d41d085e30cee19ec78889bf25b6185443b884b043e3aec75c8ea71d823acc747824925a5212e7778ee71d863bb47798ef10e2a51542e787a72609087e02c821f1efa3d7c74d8ed31efe3a3c09881fb25c24b8a10fc21f0c023e1c7b48edd0e2a5154124d1bf2629087e10f8225044e212c134826b155a28f4537849f049254a2425c84b1dba2174752484b80b217cc1138ac51daa3b6c7678e891d1e1cfc96985cd276613bc05f890b1a7a07344254ac590ba3a747518e951d1e4b4c3d3884890bb07fc02c8131017e493c7b08f671d1e4c4c42e808690ef19dc33d8615005639f473c8e671cc639a47328e8309de4c542e7816f017e01843008877167e) (q (ReplayFast.packedGroup 6 0x3a6e39e938481471c840514e99875a4bba74bc5c72aa91e2609987889d2b1a94a534e938962533a748c49d29453a3e016909e9d17152c9db4e89859650e2743c72928353a1603393e49d070b3498b4e81806e4d7273ec03f27c539ee01e93e89cef05e49c14e71809a4ae2737c06326e50f8e13583e29cdb127c5e64ac58d4a2b12556c4c3155921b6256886c9bf300fca0e42df85be37e2734c54125a5383601e8e0c9ccf082ca954e65895e5202731c69729390d1e025834686770b9c19d4d6b858a4d5a4a7c049129d356626792f89a9f1d1c1b287770f3d2a2625282408dcf1ac454444758e6211d2206c40d0dcd122639984889a9b1a64aae4d3d85e251aa669c55726e131ce029928897df13248be89a117dd2fce267957697df1a94562824f0fb206fc30a4bcd8d1a563a5e3c68d265a563a5d7c68d09be223cac74bada3be22541a64b6d8486560c07b4b6b89ca090c06191ca96cf09243988293167f06b41224ac58992209a556c6a129252a9624b83b309b52a8e345956290c71a344314a8989aa04ac1304a87905e29be34e86ba834b03bc0d24a3d92a21aea50bc69b0d0e1aea4e7c1eb26d126fe8ff824e937b12ac12049ad8d4607241274993823605924c6c6270cb525be1e584ec92b303fc128494d8d62252e08d918291a31aec467d1f5104d22be30f919a90ef481c35e486d8f9e205a435c3970736030ca5e486381aa08d242ec06f05ba02d242dc04505d254ba23ac04b06960a52217c72d22d910b6217847508592116018871713391ebe2e883f903291b9e0ba87ae8cfb01749dd45e38e620d2414844fda37a476c9a4448980a24e721dcc06f05ca264a10fc75305ca1dd20c0c06d02e608240f940a387f209f204fc72f1d31025e8e9829c812706047358097012601ac63940938bc63c2c0518523013e024c27e86e71a99024e78585e30cfa19dc0498f5f121a166a049cf0b0bc6025c051809f00de024c036812f043e2434246421f8cee19ec2f186130912123c1ca852303ee3c2c42d889507723dac10f8eeb0bfe356a1dcc0570a4607dc785852d0a8a3ad474b8f331ede02fc1dc92cd1ee5027e291885d013e211444a885b90b63db47b585391eb1216e42d8f5f0a5a3d6a42dc5270a4a3dda246cefd1e0e149c78040a3812e21742f181f70cfa19dc051809f108a166a115c22904562a2454380288147123c33b84890cf6089c04a806f00da024c04883950c2635649ba80a2812f217404b809ba4be027a04bc09710ba178c0fb86770cf601bc04d809900d601b4309848d0912123c1ca8227174a2d9c5c78baf0392028e43b8ee4812f178c0fb8f0b091e19dc244867b10b6027c051806f00d601b41ca861310c621ac04b8f4d1e8e3b947a5886d0bfe2fca04bc1f70bc6216c04f80a3091201bc247806b072a21ac43186770cf601b43098f0b044e2fbc43688771756025c9ed48779dc60d84754486d9a9a243410f852f0a8a3db2435c6770cf601b43098227178e2e945e68b93012e2a8c5b5486390b6027c78586e787721b9a42dc85d10b602d423480b288371c8c20d485b90ba21147c4484b843602ca2f1c1811cd621742f1884b10b6027c33e86770b36047492f485b844e19f433b822b0b3631cc096484b9f12178e42e885b109625e4785848f0912243442285e3013e01bc035839510d6218c77c486b80d63aaa431c06f2b363bdc9f8836101262f1a42dc9791e11212e425855910b621760068041013d216e7928f8b24bd106e01f841a843f087c7a4484b830239aa422c15d24bd1ef601f872324451b9e33e867700d6168a2f1c12f091b497c051443b803a495a1dcc725091e12243bc87510eea1e941dc8597054a0e521dcc67d0cee0ee43d2441b8a0646dc91143b98252166a0c0cf4f03010aa610088ae850b0a145b6818917010a160c8818b16c5060678582a9050a148c44a81811e110a161428f08872304dc0444285855201e4785828507720e440158033006200bc3de841b0b4a089411580fb06963c74764872f112a145c2f28566883707dc78582250456106c07d834b211a3c74764872f0a2e3cec2f58f211d623ca45d6923912f90e46112822b072210ec09780f4887710ec1c886e703ee3c2c112822b1ed6497c0a980fb1d6a0c441a580591e3e0224453894888770e440fb81430876216497f443b828607dc785867d044a19dc338867b0456476c07d8311069625243739360872310ec025800d03ee0c44076839123b6252477a43918722243c9998f00872308ac113805f00ba01647998eb5072204b221dc04b009201340fb8225044e03e4097843b10b20224046805f00ba016c0fc8f331ec63ba221dc1f719a646f43738ed11c1a23fc7ba88051ed90ee60fb8f0b044a08ac7a3805f077210ec044885910be476c4b5848d01f63d14945448d83ee3c2c188834b12923c6a21dc225045612321dcc05f044a08ac09783b9005603d21dcc12f044a08ac07a812f0e8207dc112804b08763c6a142c2a907720a1221dc0f90622178a1dcc12f03ee08941dc805f0e8210ec92f80f90056012c1888f270bc72524914851c88771d040fb82250876497c07c802b009a012c1888f1d0e2e263221dc74100be07dc9399326877307dc1128f7324be517c07c802b00963d641888f1f264e47844a44285855207dc11482270876) (ReplayFast.packedGroup 6 0x4c064d08ac49e873d0c19552ff80e207b28c0c63b23014bbe35782609ffb03547fe4df98afa37e2975c6b123254b861108388882f117c20b52819d2642fa7e2c6650bb13d8644784de9e8316e48754edd8b7a26fe35189be92ef0c141dd834e882f116c09789770742105c76e8785068a0f547b083e525f9105e2549549082e4bb2775cc612602333a76ec9771dba0e8422d84a908c21f3c2258f411c753b7697589769d7b1a2c9704c1389324bbc3458e5092ef116c25483f112ee1a64aa48e63235e105c75e881d21761e5497f497792ee118422d8c130f0a024c1f28ebd1eb63f1275eced91c75304e4bb830508c2116c2548edd069e135426884151d7a304c9404ebd9d7a38ea4bbc45b09520fc477589770f2a4c14aa48e63235e105c97f90baa60b116c2308eeb1f8a112c7ad52ff86220ce41a592b9211242b4390803f04fe22ac4c587b90f821e9c2e690bd0ff242ca7e2c12f1ace31846678e2d00fa03547d69001207e01047e2497789524bfc34c89772a914a06230845b095204bc6b38c61199e01f47d69305103a38b434a80d51c6640040c4903f00824a048255305882e1f5c8259301831238ca97fc45b1dd6112c97ecf5b1c754b360ec935ea2374b3488d94d91fad4b3696682c7059a444a7a0d1c71827480440b881d105a1a0427188f311ea45f44398f4118264bbe24c8e510466218c0c48c6ea5db1a648d7834510394bae22d812f07a94b8e345849925c3062411952db855e0e7a969c7a312120e52205c48b08160d3a775ceeb1ace0eac6e64edd89523b741a78671082a2072923c4a9080a491a966cfc105823f1a95cc517288601341a652af89520a1c7c2519989520a1c8cc5289802a009c0da5281803206d23eac4a90faa1e5440b5273802e0ac292fc0d50461496633a925781d2032a3e2cf4726bd0fa62e287e10f8a0fa2927c5bd137d3d5e26486a51eae54ca924c6470c2d3e2e2648f8aa48f0cdc2485245a40a01c48c15239895206ac078823ca43f02c481f8043047948664d08aaca41f4274817836f21710976113825d04b140fe02080b09fe73d1c12c4f979f2e3fcc09f903ea3ff19ac33785a29f233e5c7c881351fa547be03681ec9f9b1ab42cc4f739ee63f32792c6ad1e49478e4d28aaca3c301ac058800f02594766950806d0161475635184c9155a073c7ab51d391c222328dfc5690b1546de03980752051466e03681f2a33301041a6517b8fb220aa84fc07124253e2e1828395235a03fc3cc8f8b25b1221649588849fdf01bc4844fc5802e03d27c5d17b2a653e2647088829f0f18bc1034f8581e20d327c1c62323353dfe0df92049db71a5c76d4f7d8d4a48327bdd33d29be0ac4a9a80752acd3de600682b09eef4cec3094f75aa8e0ac403a86169ee73f141608fee9edf12dc26f4c13990e1a946094f6d891610727b5c4ad105a54227b4c7d915893d9e7a391828f231264677478da65a08ba36fc7910dbe1e327a0ccc309323d027adcf5b19dd1e0e3c2832a861b0c343c14f658b5255b2792cf250c253d8e56095509ec307dc7468c9301aa35ca7afcf3310c53d6e24c8e211cb212dc9968862954736ec5518e5e9eb31a5424c8e5110c62a8c6d84ed38932218a109c2132409065e76989aa8327077c30b4005832e00140c94f57a2f6093a7aac87307663d4e47a84e09e4f09cc7934f51aa66475496c4f4f83ba1b9a7a6c30909213c463528f109e9707649a94f4980d602d2428c851113d214e42988c69e8f049c940442991c2232414c84289e8b1314128443182524cba1b8c22907ce4662092c37108f210c208fc125023d3d0e4628892885310a423c83709e83330c4318e129e7f32c414c8c929e7b0a1c9304f39a4de00349354f378f4e212279ac19d035600a2799c88f09c1076e0ed86e69e6345fc2704f2fa2fe094270ec6430c2d31e61d68de28903122c240848f1e41308663c81cf1841047e08f802898ab48148d081f29567315470e81c91a410fa61f487b4909321247064ab195622acc3864f2d85463602795c88911f53ca65ae8b610e193c9e1f380289aa70ed41d98d529e4b19e42cc4f1d872e3c741cd4f2386160e7a790d1a927521242609cc13241a321a6c3c3ad0766361a78fc04b27d9370e25c8dc29e3b01cc4844f1b84861394024926a9b8712dc6e14f1987d21242788c10104a1394667388631ca13b26764841c9e1725cc4544f0989f2166276ec4a91db93bce757920c9de345fc26d4eef89521014a034eed809a145a775c3b5075a3572774c0ff037e0962773c06f05613b961e990be9dc703241874ee1876636ea76ec34f080a124275ec4a907420eb476c8de305023af276dc1af04893b661da8d809daf10141aa4b6b8d2e2daa76ac5c10bd93b4e47e84de8c9f193caa64ed189760942767c87310c53b3602593d69cc712ac7314ecb839e1a8c1274ec989160d52761c35106aa0c141ea47e78fc61f9c3864ec18956139275fc6ad0b3d3af6182834e9d77035cabf4eb9898a483a75bc03b28a53ad6292930a9d671d0c9f54eb185aa50225b3c69716cd1ebe01d87ae843f156c10f42a98a820aa232fc743255d15d632f85749d5b0b2ca304ea980ca4c42753c52f28593a963a093fe85b30b64a054ea38a764baa750c06328213a7e29493789d3b1ccc287496f899e25ba457c69b115d))))) (q (q (q (ReplayFast.packedGroup 6 0x31f47bb818b261536c6749822e98eb08bc2518cef093a3964431888d22fa31d49cb8d470992351c1178f11292e378a63accef093a08bc2518e5910c62244443889310e222348be80d519460e841de8de3098e3c446a384cf2816119c63a8c7d1eee080c774814498831abc958422f882e08bc70043fda8ce3602117c22f092a12f46518fa91b0236ec13b84db11ea21cc46088d718823534a8b87b70f0a0ff423c8326988336ec6778db101a63d643e68c410651519e13b8dbaa7ef520ca918816845f105c1178e00a617130c35281c72616093a551c277211108be1178ca31f52360471d8dbb04ee126c2288e2107b63534a8b87b70f0a0ff446d88c50652035c72c422f845e328c7d4841719de380471d8dbb04ee36ec06984171c021274253940b1cbe2a8c0c888931122231446c8329064a1e1423c93f6a8c30f6c775543d894e502a651c2bb194550c624a83fe9b4b03fc1ce4ca3845e1154a33943d1a9a1edc259940b09b2105c7008e211cbe1254a308da52902351c23483db18fa328c0c59430a9030c14259822509aa12442069548a8c3105c70083db092a35343db84bd28c151ae3568bee904b560c08f474d8e921d344125467845e35343db8455287a31e663c84bd082e3804710849507b6518626d88f511ae4c441ff545f8fc21714308545786b6109a966cf47259a00a2a29c18b2ab5510617f849b108550fe2529396a87b119471d54338ade1e5aa18c89b11ae0ffaa16d5492b0606e29edc6430b71231ea8b8d4d0966089426791af2a9213b4226840d07820f1c463539d9d9639829b4c4b1286146d625884909eb7061c0d9904a9dd712748da93d69d67008400d812c92ef4b5c74847b3893a061c9ce8e9087e71ecc2e383ee845f36047ad83f308ca50cc20b8e0112ee38ec67784bd092a137c47a887311e626848be84b107760c1443184691a724b64a9980ff0f320e6416a834d019a08ba728c4c926d1304e1ed83fc92ef105c23484b1105a502c0db8455025e0eec7008b611ca238842618c13026e04ec6778c75285a3e6c2dc82ed08d231d47cd82f909620eec1828977069a1e4c3ca930125723bac63a942d20924154826855900c63acc8294eeb854e0b8438687c31f75304e20b81b718263bac8254e519a8e33bc9ed8e50a8770eec15184d12359065e25e8196a4d3130c41587dd039649a2a1cc3db2b1150ce8e38f5aa85b31d4828541da2fa26847a8541b8b72166a9fbc81708031edc2004e51893a4f5c728482b8d4220aa7adcf5b1b013d7e24c8f5e9eb7378c9fb8455075a3d6aa0cc87327ad50460c58ce6982733bc24c932d18254fde9fb8e3aa81f3d84748540b8d2a546a8dac1912369502602080f4a7d7072c9f554078c764ac21f9c3f31b754f769ee88f2a7f31f348c052fda2fa268496c953301fe4fe21f9cd8119de0fcc09780d308aa03e4a0383a125f9501e6d29000a7ff06447fb53f98f320e7a1f9c83307e531be07c900087e70fcc2538d871b0108be431822f030e31ba6c3c4cd2a3d0fce1f98dba9abb1f3440a4c418f0a20521f9c4171c024fdc6c38cef0936034c1f98d5d1b9a12f426d88f510e608bc0c3846918810fce26382ff01a6126c9fc822f030e0fcc63e88f5154a11a46b353f9898e21cc47a8aa51c7531d60c3819118e92f361ed838917994fde2328d8087e7127c11088731182210c11783f306494c5e1518444862f0c5c1fe438ba62e2242064c38b01914fc6446889111d22364a964313862623a29f5c4c30fba49a455648899112237223dc31308f54fa61f58490a7cb012c9f1c72b05254f768be92d8a7b74b5c96c53d7893a1a2c0c88232a77721cc47a8f6e9ea313247a84ecb89823b2a9dbc5bf252d4ea64d087d92a094e9602993dca73b224446c83faa737073c351842b29c2093a9c7c8d9113946d68da83fea70b004400c80b0a7070d4c1a7804b27ed4c06010801301e91f4627d84f70bd91e062569508882f105c22d8da50fa246bc09787812002117c1eb4d5382723eb2651cf7d18f9263e98088f28fa3117c22d8461082e04bc6a993830d3212b41f887cf1a9a207412483d7211242ec404880b0fea1c8485a90b3217a1e9c3dc8985131e489c1bd8ca31f5a00c43e85383825e105c07c47c183123e6a3ddc7c10dc21eea193c497064d4e06358919ca6f31dec2d15375802e003407b53738d4a13241275371895a1f5c34a881c90bb010442e52d989924b629b4c4df26b345fc7be4f7798fa01f46c04ee18d5a3dda6d2cee11c75354e6a993591b494d860e581c71a854d763cc80ff07314d661d88d66832f065c414535784e209bc1cb5353a9c2109a9a6c2a7073120ae3ee882aa6931e843d1870ca67b079c0f18028a5a73e5c03a83948847130c3528ac50846093a7d4cd81076236ea7cbd2d3073536c65518cee99c33edc7d582c11f51328e05c903f0a46015c96390ae8f03338465180d51b61032606487809f233e447cb81310272405a7b1cf63264d33860698ce0a65f171c33f4f678d6246747b35327892e138298dc89d262f221c10247d1859a09f20d7c7d10d2e06ba982c7d90c35361e6c393051b994c563e78d4ca6270814988c17f2a91493e3518623249d06be0d79180a6172274443820291e319942c248c7a7361242333c32b28ae231c33388f10b154c161d683a71b49) (ReplayFast.packedGroup 6 0x31dc63e862b18d1233e34e88ce927f173449f55cd9ae230bc03f8bb2ab8f1a3cae3524ba4961eeaae5c2312b9324ec35c55c78bda19cc36a55c5894e205aae1c6830d36556c99c86b8ab83071c260832eab7f20c46a655bd906a206276bc4a909163b5aaddce9125ae26b29f5c3db27d552be25394aea42f16c490b53dda7ba138aadcc8332a7556de3e795a4a87b20cca1e55858d0e2e32ab4c49d046544de0398a1a99e733cc2a18537226d543647e84e2a5db12c4976525f8d1a497a327c6970c9d211616688449eff12c47bf485d82b62172051c03b014525be251896ea8571274ac2430d8f420c32247c48f01261e14241835291ab0b1c46a48b180d222c29abc03f285521ae9ab886aa3f31a94ab44f2789365432711c4ef23f12f1e24f8bc698bb12ac79a8f270839316662e8e230c5a316262ec6310c563172adac4c31b7d519e24c9466ab671fa430851f78d3a47dc35d4d6dab6618c43168d6cab6730a43158c269f8745547e18fdd0a763fb2ad8c49f046956be0f09302ab5b2ab468d55ab96862ca430f8b26968718943158b42a6ab09bc9aa55439cda365aa33cf61046944967e982bf224944f63998516975304045d45139897626b2834c4bb24593d160808f449f273e4409b813302763e4a819c6ad0c253e360a181411f193f5e33990689f2b352c35e4dc78d3e2234439917d12a6094409d86bc9aa7519c6a98f95027a3fc25f8d54317e1110e22186109a9335246e38f95028640ca679d1390a5644f2288ccf30a213f4634e920a9f9f3f5c7e785291fa156a633c866f0be1569e24f8232ab4b12b440e4ba3974626a2467c8cf0d794bde97b85a2ab47007c00880f6ab3f0af41648fc8aab309b4aac4f3d89520d3c79e8352ab3b1a6440e55918cae159aac7c4bd12e13b6e2558edaab133eb485a82c721392ebe24f8bae97e32fc45b9556d9e6a1392aaec69d0d79553624c8234a2ab55348aa852b22b55566138834eaaab55347ee85291fc5553629b8543228d551e34286831c51374e34286831ba5550e318862b16ed38f63168e3c9d3f017c74f551b96e218b45f454a18f0a024a64bd4a1193a0eb464b54a187660e9c6554bf98d0a1a0c5fc4be78d323c6a5c9cb9317cd51a638a8998a2bf457c62e86271c61457e316861f18bd44ce34386850d063372679c05319e5102e254840a96671a143418b32a23f127c1d78bc6a22b2d943168b9e91a31a74468424d8d3e215412650f18e6251a26e3cd49026e04ec7d94bc59b8e32ac4318bc4825b003c006812c9f9721cc7364fc3a2ae457c29b8fe89f1f12a4a504eeda1da1d048694ec98e5e143a6c1c72f1dd9355e85990f12146423c86982bd2555354e09b81331f1d352e44c824e9a9340bc6a990b0865f1a7c197824e9a17342c6a482c1059a3f2a6a4cfc3058e4452685d11f1fda0afc8994cf3895201340288ec8977b0774322861297272f241d28bbc87472e4c1d14cf186ca0d848534ba392621af21d1cba32a360e8c6a54ba39b06355c1d88bc4972735245d14b8f971e33cc1d683b519e12e3e5c98b9907522e3a679cd0b075633caa95c69f097654a635e889904a1547e75782509753131454b43a387460e9c5d450858cda05f2238c69f097611c2834c6790b453f568428fd503f641a25d2c9310cb52e8e5d18bb5075e2e926a4c3b3075a0ed46a44bf18c5a2fc2302c69b0c092e8e1d283a91745546e1d583a317713d464d0917d060a0efc2688f50aa131a5c7325507a7ae4b5c76554e1823655e2a6ec11b2af5092e262822304955366736888f264d357634a8d5ca99f134c4a653f1844206449f893d6a38b471470054bd9a9a541ca8b549d8e5a1e5a8e2d49d094a11941178c011296351ca4c82230992378c2288e2107b652f407783cb047a4714243834d06a6013ca6954bd9b020ff46dd849b07460bfcaac9528a93b3804228949d129611946778d811a8e3884a51846718f9529e338954303ed528e1ed818729464d4c15f930aa9470f6c24e81871efa4e3c1fd53538992071c9a9549d845e30024a5c6b1099e252a9a9d3531ef9092e8be88e111d2092c1b38426a9270f6ca204c21834e0912559cc211565229e04588a724454ac675992b10e194d862dc859ca5ff4e6c97f4c21a6c230827c2c2831f09520e34b85eea90303c40d1823ca8cf40047d68131205d50463fb9224a73b0114058539b803e006409652b18876008c09651878b2e157a7bfc7950f96205a3d8c7b107dd3dde260939a9db304a41cc4825aa920664412957a9947231c1e84c758d2a17b25aed18715592cfe3588f7e845f105c1178e008fcf1a5c25780f1167d1d66749943e845f08bc6518c751db212f424a8b6116ba12c4a058e591cbe136c34488f311ea23dc8be88731256221c9eb8cef0d323534a8b93690f6e1f2c3c9870d0fce0c147bb91c71a8e1a9412792d9037e03fc3d18e9307360e6426887591c4249249ce4f7798fa3ddc0c5955b040e080c730861d037e31e63f286168fcf2d746a687cb2a2e1e4c3db8ed9097a125426d88f7110e23d449584b12816397c72c8c790fce115c3448c7d1eee062caad82070406398430e8fa9837e185a7acc24528960d32415c4c310553c462638f109dd30f643db8eea9b63061ca084c759c7631d46d8822f0946328ca1f8d472816114472f8e2108ce)) (q (ReplayFast.packedGroup 6 0x47da944c80310293e06013801509ee13ec7c092888fa31a5c3e84e759cea2752b25c6872c59592689c917f2b41591e29d84f72186434429490e0ac8b13dc2d9855eac871a0451a822523395906505963f8c5a2d42b1ec6870932578ab1dd5c927ad455627b9155219d58e63438683147558de4ea85ad16595896013801509ee13ec34a87cd2c4958d648f8956a6a3481c26f4fcb9f96254a735d3511cd558ce31686b92c6324ec75e562f8316577ab16c6b9127650aa44cc8990d7158ae13b83db0f6528d6343868514694c5623384b3004e4c54a05942cac531f3c4198d4ca907532ca415451834e1944a2856278d62455ab12d211036617d2b11c0dd1fed535e9eb94d70bb158863178083040d58760f6861aab971e5cadc5555a5ae4f5aa61d60720a5520e3cb9516a8a313dc27d9482a52f1a542fa4bbd8d5e2ef2919c4f709f61a542f75157844a1a648ce488f911e08ca8a9d1530b0640828aad0dd2c3e14a487f514b9276196a8a2cfbf057e42aa88ec1bf0fb2185a7f6d0f7219e173c82f4fe7ac221aea7efc5ab0d793c0634e95ee96430624ae549c98ba63f7c59086a9139231d6349951493933f7c2e98a311e02272435480150046035407a8e8d18e93f7e34892169fbb0bc41494f018d521c1437f84f90b6a166c8a2852c9cf31a4427c84fb1cf1026e00e8015013539e61138f009ceb29f40808ace98eb1a448ce4981899e5142437c4cd246504264c0886f0211174e73c85d31cea31d22e9ce790ba60be463a4f958d563c2634986d486c31c741b04c759e1231d429f90d49e1313dc2938533218d3c06355867e9dfb19ac2724e799cf243b42e982f91df939e686984f71cf13bf686985230dfe1bdc3ba84f721da39e629490c49ceb148c37f86f70ee939ce4178b1c9be71c1437f87a5094e361a2e9cdf30ba614d473c4c7589ee43025a4d1550a6a152c2a091489687149c2998fde8d8f1f345a945d39be62d2436385d30a4e14fc7f287ed0f9a1b345a14b498ba62d242fc8df316a62d0a5a4cb5909f64a645a484f72aaa1fdc7f64b5389ee13ec63a4b498d8e149c7f384f709f631d436385cd16a12d0e5a18b530c422d22366c4fb25311b1e27b8fae8ba71b3473a85270a6a13dc2e98e730d8d39d636685d31dfa39d43634efd8d9a39e627b8541218137ce27b90c521a614ac7da46cd8d9a37cc363c6c7298537ce27b8df31fba3f8c2928fe89be713dc6f985310a7a451a6f9c4f7229614ac8ab46cd89ee37cc73c46cb89f61a7426186bd12a22684556882714821f6432392968d8b1a7c2608f948a8b13548c1452d8d523c22246c4f70a5a15142468f010a4a1b0a2a2cefd09f213ec36385450d8a1b2c33f4545ac3e1512363c4f909f61b1c366867e9dfb14b486e961d0a4e1b0c87b452da23a13dc86790c11dfa14b4b0c90c4ac3f587c40490dcac3f587c2938809101a43dab0fc4f71012433a29dc4f70a76430429790c68a77149429d90d4ac3b13dc867852521b93f6e0c490528ba7174c27b8fe11fb214b47ed4fe18a72149c7f045d38a82174ab0dc26904d6210a361c6c31e06586487556158b665852a43c0d5290d4476b0d911d09ee1b1c3668efd2339586e27b90c2ac331b2c362919cac2b13e43589614ac2f224449685d6ac2b046c2cd44a1894213b2b09c4bd09bd58465ac861f16a1583e59e85ab16b2275431380ab1415451608e87a48d871b3c78b86c30d92467288ec4f7219d174e27b85470a6a4512283c5d30a0d229e38e88a6886f447429d9398886710dc2194d5f82ba40fa648c6f10df61e5a646c18b030e3242612cd5f191a0624612560d80de4c62042c1310109490602f80312481582e05f81311d51582635586d49f9f42cc7da8137206933ce6798fce9517360c24482448bff15fc54545038e36140a2a2c54521da437c29790d28bfb17f4839860121b517f62ff85fd20f9581e865904d0b9a416a865c5d10b9e432ab02c6510be515162a290e10a6643422a2c5450a5a4352481c525120637e2b01c71705963a92b00c03f0a0956f634895bca42b086c05b49cb80da272a8d8c6192362485275ac065026a3ad24d1c439134557fe03293328a0700e4281451d92ca258c8de92270a3957f64818e0ca83f013ca0f55fb82c202e2150c8b905414d0e9a1897cabf3245499941c3838620f2afbd41526614af695e9250abeb0544935402d805a04fc04445038b06140aaf9d2b525a157c69139332a31b1f9430847bd8e9e0af4737918d0f7956f625395bc86c30c6c911409780c60b141b08096abdf20bca8255ed8bfa1d2c3ef451d8a4a15f438d851d0002140aaf5c7510ee957a639582eb067e0a3a3c5c77706461e2aaf3cbc317660ebc5f640978e86025a843cce1059a0b1c843424b897612541ed84db049623caaf2c82f150e481c7b7438b83120e2c75e55e389761a7c905550b895a1a44a8555e18d56133c90255df838e4c6c906427f80761c8413f48a786360b2445345f780da010c2fb48cd911a08ca1dbc06906c64acc46683b6a64b00b416193249e3f0bac78f536f80624dbaaeec05d0586022278fc33d1e3d576e2fc92518e9e49425e0c58300722f0497855d9807e09faaebcf330d812e8e5d1950487fb0ff470055d5810231a2ae9d5d317ee169c5fd55d38b5a16ac72055d198e230ec06e8c14ab9f) (q (ReplayFast.packedGroup 6 0x1c1632686c68def1c1437b87972b6d1c262d2852c8dff026c27c85a51f9911b624c96128297008c53e8ed1163902b607f8cf0804711b40a5912516c229f434f8023287a119c2288b5114162c0c31688991ef9008e0568023224a2d84340868709073994525446d8296026c27c85a50b321ab453e8b5908da47542288b0288db052c53e809b0b4a167407f92d9113621cc01180ad0db63994525912516c220b43c0943d08ce39d20a5c94b015b27548928b6101361c1437f86f70e12119c0a58483105a3e0434e8a0b08da50f405692b12c722d448ff862d08a21e044f3448388da052c419848288db2bbc011414ba382119c011912516c2052c4168a0b0eb250f451a8ecf16a221cc31689530d3a1ae20a5d12516c21a7426784670046026c37f8a0b167a1a1435e895112a6255c4d0887310e211b4525814b159e0ef4182845108ca3c720a5d12516c21a74267809b004e007427c84fb098e209c3ec86b10b4603fc902814b08a250fc0f9880b0c21052e01183a1078e052c03e8a9288db497c0c4846c9aaf20cc3ac4aef877a20cc5774cf199e2483a577c0230946114404d86ff099a0c146c38f1c951b1a747ef4023a24a2d846ab8a4b0d0e119c01185a5287a2a345058b510c5a19dc5774a8d951a405280cc49f1d79284630e85d3142139d673a8aeea02f21cc4a9955ca02b20cc4364e75a8564f5c4fe4d578e0a1bdc34c95ca9a7b13244d64aa99ee62a3e15f82cd22692a068a2909a933339dc24847ed803a00542ac80b28ac7403484a83232201120e37f87050e121bdc9588e75207511b6a1e8b50815b20cc98a4023a24a2d8401180ad045708ac59640ad815a2a3487140ad8f0a026c36d95b880471c1437b801509ee008c29184830f2e1fb42b1846d211a0a4416b82bb015a0ba407b8a8f150226648a6901b178244fa540c09b203e450c18e8a8093331c4400a802301ee2cf455c89d501ae406480b899920292a3e04d84f722b2459c8a79165226251a48a0446d8e0a1bdc3cb8483002a008c419951701f611b480e8b3d15720374525446d90661c1437b87972a2e120c27b87ed0abe18748928b6115721a74191846c9503026c27b9151002a008c5548a810b0602b407b901e8fdb44945b084831aae1dcc27b85611a7a423438286f70f2e026c27d8833287a56e443695c5229619ac3f68b510c222a3c30f9161103e458a8a5c01509ee008ca8b916901f6454c8a590209aaf201c38286f70f2e2004ae24bc18e362f02241c09b0db64a248e084831aad4a2604d859d01fe13e42cc86b10db6355c30e912516c21c1437b8a350f2e29f4a9f84c9152d47068928f8116c1355e27b85610abe34f48928b611f02026c27c859d1f9a13dc2b08523224a2d84013801d002a008c08e8155015a4d54b078d56a2970c8c5545125ab7a20144e44b21a11a567c8924a73aa6620a43508a7295a71a449494a558caa2722512c5bd031215d44774a11964e18b44fa49e78d7225444a9917d10e628444fe89db27ae279a508ca252856284451d4a2594aa48345694a11a856062c50895df14492b9630e86c6955f20bcac74a8f951e2b9413b8aae961720b4b124a6983720912515cef1227126ee07f8a9692f3452ca154875946a28ac5858b1113de21be06a86cf8c5a2c8233bc69d2c59151608c85448bcf35342f395488c9f0eb443a446d9496127c343846c8b2b20146a6446dab9208d215ac0ab02d50a8615089168457169c59e409b8e0a1bfc04d86a90c9e19ac23687a5045619dc3cc8b61090628d415a861d14de25444d089ba89071c1437b84b329961e5c40e87fd103511b637f87050f4a026c33586a916c20ad4115864f1f02202c87542b58e0a1bdc4168e73292e1e5ca9d409b8dfe1c143d2822b09f2166c8ab8393070a047404d919d0d222d84236882d238239ca115c6ff0e0a1e9432786f7003a005427b859510de29a436785b10d924674241809b12f2206c15a808f077608aa735c4f71cd53b3e5058b51167a292c4ea8df38312497a534cb6110de1654534864f0e0a1bfc3d28df30dee20b4a4b808f100a5712115d59b045537ce5b08e7310de1654534d15708d921be38286ff0b2a16943d2864f0f3216d45b091c710de39cc30e96430cb6254427c897123f212f452f486f8c9e1c1437f87a510de120c534486f8dfe1c143d2864f0b2a471c2d985b508ce21ba534c80b293121be013801d09f6467434a865908a21fe4b0e46cb8d96289233bc4f90d6204ac2cd464f89ee19dc437864f105a35348ab85951006157a327c7990e0a1bfc3d2867710de471c4e48b6122ae1ab432789bbaa6629f2327ca7d1352228427b84fb09922d644d68a0b0c9e2cccb2646778e0a1bfc3d289c916c228d4437867708da20b44178a4b163a525c6f9846708b6114455c8a9314162bbcb158b0288db3e0438286ff0f4a471c3cc8a350d3a25c435e846d0992254c4dd8a111d9e29a27c0c9d50b562cf2437c5d3165919de37f87050f4a04748e389c916c21e6400e801509f213dc27d80230b6615842cd8941015602b433b86ad1f0217bc944816901f60c14b2284cd10de128c2198f96ac8b28d453e84c91ce65932944c4fb09ee1bfc38287a5023a16cc4a085610156591437b8f810bde471c4e48b6109f2166c3568a350f320efc3cb8a7d09924a24416964dac22) (ReplayFast.packedGroup 6 0x3c44a4f95329ceb1a64a8b8d4d16c25272739c6a7299939ae25d8df9a636093a6e3c4bd11a135de345819129ad352e0e4924e99e324b444e4c8d88723b9a1a4c3370692124204cc0a5013200a2630d33b253131763f481e1249130b616192b298571d0438a85290ec1234e019853d00ba234a614c0c3009200525b5d18308fa090a56ccad9030e28b25b0c4b126d23dfc40d87930e192d663aa881b0ef206f23e3c75126b510be3e3842e96a71c8c2e79600872301641c84139a1d240e409c8fbc96a31a0c35d4b3d894e5112599d48b0c924ada596c69f1a961ae21bfc75706fe10cc1594b2982a649aa593c04d1b06145c399881c802b00548c24b1d802a55b258ac01518b92c4600a8f349617005499e4b05802a4b32581c0151e951f1600a87c4904b00544124aef802a4d22572c0151fe510c600a8430959f00547a3411f802a047a55cc0151e41120600a8480952700545b5486b802a21aa53ec01522d910be00a842e94e70054ac047c9802a1f22537c0152395298e00a94f494bf005492d47d3802a1f4a0dec01503791c3600a870c805300540144a558a7a37e2525c3452be9235602e88d513e929060ab8f48947704e491b4a3580ea095422091ce946301147ee4a11a86e5152505c03100b6022a27ec1730412010c27e4a0180de0b9410b49fd9d0248fc01649f580ba4dba4f7c15b2585279e170921493b71d049de49c98a6249024dcc1431d051f4609987d0923b05dc8d0847d09c921d600a95832b011fb625d84990d0e08d44398dc71ea508c60c482308fa30b2c18c89b88e1302fc754432984ee0ca237fc01501d64c8a365cc8d1849174e2e986cb1af2189c6bb46cb8c5a188c6be45d3985230b430f8c2a89f70ebc6d9448da2be123227cc0150e6245b227bd1c3000648da246ce331c6e188c630448381ba4ffa115d58904563edc16190a484570b3c1628faa81370ebc271401d876a138a00ac01d16c21234417869d002a13dc24189510456195c04d86870d7a16942b080ab1f01026e115801d16c2284400a848312a200745b0848d105e1a7404d84f90d761af42d28a4b28a23f34b08422b89062544115801d16c21234417869d002a13ec5189451164e1a0c35e86ff1fcd13ee2418951091a00745b0882f0d3a1a1c35d86bd09f61bfcad5448384562cb400a848d003a2d844d08f010fb245f43e886bf037e49245ac86010c06005432b90d284571c2400a85d30c8e187424684bd003a2d8441786cb0d3a026c3e8822b0cb625448be89a104a229cc07f87ed10ea2c0c7a88acf06ca47fcb1e848290eb123425e801d16c21a748be825101fe2684780882f01361f7440391ff1cca29023f6c48d003a2d8441785d30c3a08ac32d895d11fa1fb2115c523003a08ac5b047ed891a12f400e8b61105e2ae424b84de8fa31b2c53e47098d9629f4246801d16c220bc2e9861d0a4658dc32d895122fa12f434e809b04a203fc9b0470587664c9a365c6cb044e1a549c046cb8d9600745b046cb813613e435885990b4a00548c9848d105e589cb1c869d091a005436586cd8d8e1af2361c95d11fa584a2fad50f2a91009e08c957a804724b448e401d94aa00560118015003a39cc5b0401d8d521a444e48015105a00748ce86d70fda39ac2d88b2c802b00545b089c90d8600545b0809b0e1100562fa87050c3a00544ed862d0d9a28ea00ac7050c3a00543e89640802b1f3c013801510ea06e4aa449d591e6568243acae50e0b1234382801d13a91c1625e869d003a21d455c83b3092e4c9c90488fb0d0624c432d8b510e0a58da43ac9e7075a0ed434e85f5003a2b3c43a895122fa2684525809b22ae282c549943b16062ab49068b590d5e29f24f3c01d10ea2716a86895c90eb3e0432d46cd804e00549198b530fae06ca2fac023003a08b42fa86cd138a1a747c088748d9b08b401380150bea06d427b88070c3a58fc4fe96070c3e3fb43f586cd1401201e3438a870d8f257447e846c8beb201c27dc68709ee13ec34a86c70f9a18742fa8a6f02fe4e2c4a948078d66008c00e822d2c4a1b1c3828807160a16e4b2349bf8232135443bc305077e0e6a37bc49509bd1b268be89a10d7e4474af7464d89be1a1443b45e78312569a29dc4d5291114b647e95a0829711c4947836523ed00760a5801d004e50b434c94cb0ded07be35785448297052c525401d803a174c0f7882d0bce2c2a0f7c01d0ba6202c8aa414b82962d8400e85d30c3a13dc27d822d0d0e07bc34e8b0b22aa1aec3fe895310e61234360817f252d12360118b1c83df052c5b0822d003a008c013801509ee06d40f789ef16220624826904f0a524154739961e83df052c5b0882f0296007429185d30cb22d8430e809b09f24554403853b0cb6254435691f90b46046c53e414b803a174c246882d298e026c364852c803b008c04d8027003a052c5b089c90ca618fc324861d160a27d45948b270b7a39e453181ef097607244df8edf20f2586440f907e8297008c0a58b052c2a008c52f84c913de026c013801d09f216cc7e6859d03de2c5450880ff0c4e07244d68a9720ee41e444e881f0c9a213c4578b108297279c596882f013616cc2ce80ff09f23f343828b330d3a3f9c4a8917d0295279e35889e694231c1459949e7844e58544fa9157233a28c43408695093228445939631150d)))) (q (q (ReplayFast.packedGroup 6 0x6e403f89e313ae06443e0407f80fe062c3e0c7c1209e14ac82647c19f423e7c294880d1f4901fe4e18a1d00fe1f024e6d4e50c92009400986550372194c4188691003609b44fc8adf1646531c05989cd00fe20147dd4f8780fe3e1a85bc7070df2502c6ae84b10f2d407e41894c08da31aa42d886d09feb0c647cc4d85908636127f0c49d281d3f6630886130fb206fc9334fc384e609c411284b309213e6654c89df030e28527c9c3a723113e4608093dc9f1b129c8d44f63863a424c18c90b6863b0c8c18e90889e9329fc0698a1296933e447c98f8d1f3204f47fa439b873629f41ca4b4396923f0c7f08b431fb1356600b800d01e9266626786ab248a57846ac8227094e52c4a57837713313abe757824e9e631a3406a94669dbf1a340c4823109fe224c448891f125a19962c386650bad3aa625c83a529b139e625d83ad1e623d125acd2070ded05260a491ae90eb1a142d595e285fb0724313832e834b046c9af417789aa046412c41498292348c75481771c1606941d683a517c603bc6ce41a590ea388470a868502ee382c25c81491a4606945f180ef1b3a125c417869d264e482c47985a5134220a408d82818f3216720d2ce1510ea05dc76f8e0a8293033443a8e2102ee382c34f81a505022f8c1d681011e8a227c4388b5902910a060bb8e0b10ea388441781771c1621d471080ef1b3a38540d283a50d321a1424b84b301d612ec06695e3251e3d8c2d285a70c3a1e142be8e0f103a49942b0815b2159069634c84b31b8a21d471081771c160a044178e7917c6367443a8e211c2a1a1434f8f490b4a04740d286bb0c3a371c70f86270c3e0bf462b41a5823a21d4710869f02ee382c25d895112ba268447e8829264e1e640d24f4990ea388470a868501ca05dc70584970d3e12ec58086bd2a56578c557895d01fe0e841d7879911fa0e646b282a5163a1bdc6f34e7982ee382c6ce849710ea388434f84bb076620bc27088fb126238542d586850d790a0643a8e211c2a1a147328be30b561a7c0bb8e0b105e563c35e952b0f32257447e84e301fe0e84140401589aa005243ac8752a05371e770859d037e328e3cc8f5690eb2014adf47c9874a48ba2d6c6a72a2905de41985ad02ee328c69184a50f923884349947309ca05fca938be30d521b5436b861d0b62383c03f82071f7e220c983917d134239e49ba47c982ee328c69184a50d3e1f246e3895122fa21d45f194991c2a37143428f49098a387c128897106de0d9485590bf1f9f0b6c7bd48759946348c34f81770f92371c4a8917d025e13244d68e1f10ea38523e4c7c917c62d662d58e148f9316946518d230d3e05dc2528e150d0a1f248be89510d7618b4a058e1a8f93328c69184a529323714262869f160209444d6824f01fe387c0df86ad0b3a250499d8b590c351ed631386ba85fb090470d417782ee3884a85882d1a9a1a6425281771c421394206817f28e603343db95170f0a08946f387b509da124419983a105fa4ebc6ce83c10936359419582772a391ed60bb8e21105a353434c8ca3099a139cab0949b08ce11944028e1b285a387c62b94c927364e143118fcf17c505de4168d4d0f6e545c3c28699094a55248d7817f019a05dc5f19499299637146ce878108ca379c6b2849b04ee5474aa9417782ee16b62338c5682ef07e46518d232a9205fc34f882d2a2e353439687b70d32129458084c9203e386c3c087c30c5a1a0ca1687b5162a05cc0bb87c91c3e16b435c895122fa3c4496c8dc501fe2bbcab345ad8b5a383c32192989fdb50f470d4ca39fda20cc8e3812f099e1294276875919453d56252869328e23d54272501f905a502a80ec6b12037460c9228a929fe71a6c5a84fed92962f8a6e3c65b0d7a18b46e38e1a9fcf171c0f286149fbf189c50b4fdd8d0e2a1a7c0d19b002248827aad5e11852356276dc0d31e8655ca767c49901a63d54ad84dc78d0e331425986271c3e50f4a058ecf1c1533c641786f6962b556c67889ac8f931f643f28d4b1c3d1ed641984b30d322c045b08e151b3a16ac75c80d70d7237144ab8d8710e255fc6b2479f905e371a2c7c61f0b7a1ae499c85d888770c1421d44f9860a21dc1df843b872a469c27c834c82470c1407481232a610426084879e834b0e840d2882f097a1a742ce85a526a21af20d2c82f07322c042498497092a12646ce8de7198a0c1443b81a501de1a642428c571db64fcc12294f32346386c3c9879516223d6431682af1fae371c21d87d90f690a066e2858f1c1620bc182839b09aa348c1cc8b0102760ed40998d650fda0a9c1528cc51f0212546f3828123464abc8bc80e90f261f2458a4f81905e1a9434286c38d861af27a5c4ff1c353d2634281c90c4e3d1e2648b2c90eb1a743428be30b561af44a889a122fa21d469184c9049e4b6479ad533158a06fc07f87990fb2559a43ac69d0d0a16ac35e8953123621cc5808227099e1abc79a8cc51302481409088749e6b035474882311bce386c34a937124da1e148df4ecf8b7e20b430e88310d2a1f3471085f10d3a12f40bf8e150d0a3cac66281af1bce1bdc76793a911e53cae24c888f08d93c862f8928d0bd93c761038f2b09bd3b7e1d68e210d3a20bc34285ab138b271435e4ed1a2fa1afa767c62d1c3616fc94c40158d564be400a92049d53471c6e24e79a5b2) (q (ReplayFast.packedGroup 6 0x3d5c0e3846913d5283657583cd138a2834a6580b31521283657584b508fa006c1e689c50e0e1be4137827104da275c24c84df11e645f44d08a0d019a0d343cb89df1ec62a645264a0d896a0f3473549d7896a09bc5098a19141a134408e8a2107321e64a998f571356071c47e89d709be117424a8a1c9d1b291c735cb390d1a519a5e6c47d15d62be457ec46915212be6a0589d1079a004c012827304da06d482f93410f812bae1e6826f04da281c56dd0ab21360af485f4a518ffe2072503c26f04da202491244cb8d32532c56d401b9066129c1e6827104e6006c78b849080372714a5484cb1f1a0f3400d802514f22b345808aeb05322a442318a0703da2942575c3cd103f09bc85543cd938a1c1c380826f04da20b45758b1929522b341e684cb0f4a2c042328a910532429c40f90a909ce50421e6caeb1632129c41689c504e209cc24884ed294e0f345484aeb905a271438387010df21c2c57594b31e512bae26c8bcc95cf4f5c9718aeb08c2281a4e8c9c50e0e1be4a4149c593a203ce03f80f31cd603cc4e28b1893c30f6ca1849c59d1a27847e184b504de27141d083ad159a13545738b3914f21a14a95935d12e1271657c8a7915ce2ce434289c495f327847e180f3025e135457c90bf25020f4a57cc9e11f862bf457c4f2f893212ec34f963d09c204d479749e1948e3a3409780f313c22b9c58c8f0f8d0e12645974e8d80fe3a3277bc6851d67125c59740f381e63f0c2668acd1f1a03cc7e1812f099a3acc38387010f4a09bc53c8101205a40dc1b184e7241d3a3638387010df21c2c79440f39dee3c3c18983c1025e004c01080f3094e13348d48e8d1e9220cca534f0f899a0ef48314ef79f1a29e47c68acd025e3acc0808a4726023fc406a8b389d573bdc755836f1e1d3be624c95d6938b1a7c4e24e6b905a08bc5e6c82f16312cbe25e8b2e968b12744314b2f905e3f424f0c013004203d44f04b2383ba185a03fd50b00fd2786138826d07422c8c4f084b106992c8e138826d094e0d341894afd9f86133c4168afd16320eb434e8ae71f86134c58086bd12ba23f48b74afd8d0a2ce257cc4d515992bde24a887495cf16ac59c4adf84de09b48539095058243e2568c4990d1a08ca55ecad107921c1c38092530b3a058455e4ad18792055455eca9114d709bc1368a03901233824e1d4a12ab126d613782710742277ca7e89e0936723cc8be89a1153102ce23482bb04de004c00d802504da008455e8a0301e6117c0d98ad10ffe1fd44048a6b05f602cc29189b320b64154823905d1fee1c847b8942093673e641d989b31386061c4da4ad1804a004c0d9826d213642fc82f8ff52021280e55e8013004a09b4010845f0366280c84d90bf20be3e6418c80fb2021280e55e845f0ffe29ac22a8a0294d742ec55e8025002606cc82587c10b9209b484482bb07f2492c0514a57a11242ec85e90b320961c843d385d107f249340514a0394ae0c4c03f8a6b13be29d450184df11ea291c5038aeb158f21cca15431d9ec60c748054abd88be2b4434b8ac715b50c7618e8ade94af12dc25c8a5714ea2af256fcfff0636400256dc7070df212cc3cb881c95a30094a164ac7804a1f34a164abb8d3e4832555c3a509b52a6e24c8f6125c52a6696c935d2a65295e25d84b714ad29d6137827109aa419a535c495092e2a62501cae715fa280c53a84951ca1290e34e882893f318b45a847c18f823e844fc47c18f8239ac56f49e38d3208fa4f0cb19164627424efcacd0bcf2ad41d28b188627116c77c84cf062629e2212d03d20821094815431386263be426685e7152a119c26584cd157a2aec4f081c713be226c9b949df8996133455e83db0936235c1ff817f030e552450c45e793be21cc77c84cb14d6119c03f8873004a50f4a1685e715ce290c9eb8b448bcf21cc1118ef9096a2a6c2f3949315bd179e3418aab13c6179c50e4a6b804a2b44a1e846715f24f5ca168a2093bf3be42658b011df212d444d8467004a3df44f189df287a27e4a168aaa94cb1a7c7a24a51838e41fa51bc389046d0c4e3db88331a9a004c0108ef908fa206407d8681287a133426584cf096a2a6c012801303760c4c5288ad115b6287406e95b1111a45f42338f7d13c50c4e24d831314ca29ac52b8a4f141a08dc1ed82ff25c10c4e24d8223062628dc5638af9165e0bfc5e643138446126c1368313157a2bdc51082ff046e03740c8888d291e3fe2189c223093609b41ed8aab14322b0c9eb819101ba22347fc83131ff52aae1ed822309360bfca2088e9113622349eb84671efa275a54dcef90996133c54c8a4d15362aac50a93d7111a45f47be846713bd3be61388273094e124433880930f0a56e277acef506363be2843c013004a08540d9506782320e52831c27104e6128caac94a109213f6e2de8d769f4b18b47ed4f8d844e133c7c64fa193c606444eb4f9f8d5252427bbc5b724f139ae0c38a3699c3421c67090a5057e4242591c3b315692b6683290670b9a418a516c7dd1eed27c63ee9194939b02cc17d407f80fe271e41894b28f8306240c58a1c88371a8c0e48e6a80ff539432486f90026194c28a80250caa06e400d826d016650b4980807f13e22b644e38a2d209a3fdc7cd904701aa034c03e841a80ff539432a80250c9250b43298013003602cc4e686f90a2a) (ReplayFast.packedGroup 6 0xe169be90da818702bc8078153217a05440618e712206013416080310a92197c4b291db28522522057c0ff02a63c4c0578fbd00ba152409f8c3511a902be160871702a642f40358155008e436c0348ea722120e144258555130643d416085a502a642f4057820f2722185c2fe91110db21ad46be484b808e054c85e87c785e602d20a9c15321b51ef680788952205055e2a082f882a71ef40a981571f7a17fe29a82f9901a43d20abc1530f7a0be486685250a4e43a487a8157253d0e462cb903885f3334c3de41538f7a054c7de85ff21d2156c0ab8a8505f2083c05c415380620e448748153201e04f4493439180620af60a1892682a700c43de82bd284e4334391937d10ae22941c8922320720c440a947bda1fa1ef487e874f057a148c29b852f0a5214cc7de90e9219a43d40ab87c7008e212c36e806b114a40e48c58e6e8f8f43f480787bd0a4614dc29485331f7a433487a81570082212c6ac9375288e1a5c25785e509c91ef638b82bd24ed17fe15e85ff26fe43f22ffc2bd269640e403585ff201e01049be814f114a4d5c86682f9278917fe15e92ab221217fc866855727ce00dc1b0910305f21f1a0abc74f057a05740ab900f20720c6401b8e6f0f7a22cc86691db19a6252487e4a85857a0be494f90f514ff185c2fe8d6e82a72ca40a9958301f129d60a1854924ea436a28ec51d1855296e87a82bb0eba148c86690db0abe058452b90a90ed244243a08a5b0086417447f8901244e4a1c973907d20720df46464a5ba7964f440fc821520fa4f4c2e7905c94af1d0415d82c12132011442d80bb27a2440c886907d0b9a4a1c9e9890f03fa46f482e85030826403c19e93ce94631d04968835712c6417491388ab250e41f2510c0710bf9287610081ff20ba30a483e4a198966567250ac0330a824c7a509c011001a07ca13dc5810e3a09ec785878a941b0b2c9e6448f8452298c24749eb89a20efcac389ea94032c2c37349eb89a20c141ca82ab096227ac531822927d127ae25884d1060a123c27cd1e909f1277e24c92089397126447988f522fa21cc35f81fd0465108625f842093873bd404949b3892a5922118c68b0461141e01e85069363017499249af8d3e3ae2469c05d1859232634a93f89157010c4e548a98d5e3f9a3dfc55d14011d36170960c8e5714bcaff47218e46576213fc3f904fd120624384808c73052466245e78e5628c22b1c49f27e114469228c548957089c7b34125897e0492214c4af1eb110861d4842887c33b24288437389562c721b3c49528710c8606b8f64863f16fc31c9032862b12ec3824263a6a21aea0b8c4b1138609c4139810b236903ce23e894c81c326ccad040c1a5b20d94a9940638e0e1c04085925300c502160558af880c70f34885806310122b7a031c9c502160f348858abd010a3ee40ad900d02c243940608155206e02fc1369095006e108403183e106423c341d080f3096a11f4131827306ce0c54408910706e60c7c4f584e111d223d450687a907ea21cc45488ab115a21944c580e10f7e1a2c119817f02e210744d7884686e700dc390431584da158c55a40c18e0e1be41b94085879a442c136909507c227140858abd084203cc23e87070df2004c01082bf0bce27ac06691af138a042c1e6842104da42548858abd01820afc1b383211e1a12d404240c184da4254018810b079a108415f910b07c2271455e80f30e0e1be481b815902a24394806831501820dce2c089de862b2714085903702a246bc1c0832111920f348858abd1e1a0e8400d84b506e62afc042c08506d223a2060c31501821c8690d9222810b042c1e6842122160c8446489c5157a0e8425a847d08f211bc27088f510e6021481b837307022b32042c26d212a0afc1e6910b07c2271407987070df2004c01080850bcf40340af90e50f2e03ec88086992a92207424490c90afa234a042c3cd221609b484a83e1019a46bc04243e18e3a1c843a6910086cf0c541b38a7f07862a52042c0bf04da425401882bf00c60f348858263141a229445588ad0bce262c42f90f9010a26c4523883925c61fec1ee83e10f7e441a506c27b04fa44041fa874d9022441a2f3c8ad10be4cd429b90d6864327141e6910b157a006c1d084b511e6179c136909500361c1c37c874d153e0c844efc79722011d361e683a109c5179e2708b1888431c1c380826f24a6429a1b4c49709322852085cbcd15d612d423e801b079a27143838701021629d43d285e7044227ac24c84df11ea277c1b4874d15050da685c826f213a134c25a8369241e210c12a907108422c024efc22d096a11f4138826d13be0d340668e8c93d7006c58c45e7948e271438386f90d32532c3cb8a50815b02b4907903706c640b2085cbcd15d6006c4e285e702161d3454249d7944e2b5c00980251eb627aa3a6c26f04da20243ff880b0fea117c52b82fb0996421a085c3cd0bce2834137909d15d612d44e280f309c623cc4d089d7149e04743a6902f00c6042a4ebc07f0bce0f3427188f510e623cc4d0917d179a283457589c504de09b43ff880b0fea295c265817f13ae1b0454c8ac8941b0d642f383cd0e0e1c0413787a5015a4f7453c45e7896a11f400d83cd138a09c41368a0d0bce532c1a680cd1d1a2c62506caeb00360f344e2826f141a296c55f8a8509a2047457883990f32))) (q (ReplayFast.packedGroup 6 0xec84c816b21b5087e48a896b270e02ec886409f811a43f4032809f0aa243a486d90f50a661d0402c90390076426439b805305da02ec148910d06221c4c3b08963244e3a1483e93d1041e04bc4d190a9058a259c1ac8c8d24aa42a20b5c2d726fa42a204fc03b23be4262032d0db1f7a0194854808d21fa41740178537013e0af4874409f811a43f429b806521520174167905d005e00ec84c809f02d6440c32f896d12d604f410f416ba0ba00bc029808d21fa3cecaca90f4813f023487e905d00ca42a43898711221a440c04f90f51d16217c4b5899680cb023487e82cf20ba00bc01d909900ca440c388816b22121cf486d853712da017c3b28143027a25ac874821fa01e217ca2d933121e905ae01d909900b205ac81c40658076426402c903900ca44240b5c2d52505019604690fd059e00ec84c806510be25ac9bd91de80cb023487e82cf00764264029905d00ca43a48ef8f3b21b6148c87a805f26610196167802f14e900ee02c9039011a43f482e803b02a60b2c85480651f7a087c881816b12ca476c36e89490146403c188910d009a360c594842f21d229d4884416b9f7a43f4165816a843f3ef487e82cb00760d848ed896502d7436c29b89da80cb43f4165806523b6259410f90da80cb0b2c36e8949277e403a02cc08d21fa016484c8717059601940b58fbd0aa2436c874872b256a3a92032c0592132054c854808d21fa417401d806506b20d9488492431f7a05ae09b816a843f1c5c3a0876282d7023487e805921323a0c86d40658fa2403c86d874105961c5c44a91032b320d8202cc08d21fa417439b8059000200d4017900f1f7a01948548d6b116e245486d872b21d2154497a40658e6e014c78a82d700de09249ef90db22061d5c8848d4f23be25fc29195f880b31cdc029808d21fa3c5402c8fbd02d60b5c03793df21b61d5c032910923be148c99992e91222403c4bd82491a9e440a0b5c0591f7a023487e90a91ad622dc48a90db0e5604ee874855123bd016639b8053011a43f482e8137059e01640fd907d027642a46b588b710be57742918512827710e416a80750562242486d83590e7614dc27b4059a1b6477c29182cf2786215c91380592665023686d821f217a417404690e9284e153c8078cd323be3ef484c880d077243d2046ccd320ba087c85e808d2072019409d85471f7a00bc298892721522034046821f0b4a05ac7de90bd207204ec82e8f1521ea080418d8b732132087402982d88a8f148c2ab85531f7a43d40178927040242a40438857244e146c29ad1f10bf91486a019108843f203410f42e58a6228ea10fc08d20721ca482e90f505ca3ef4023855705ee256c86d910909e201943a382eb284e087c0b0900f215202d401a80bf04ce01b483e85fd02de1482175c7290aae4d8a172d0f5011a4174017820105ca0bd481c872905d6509c2a795eb201e442486d853528090bae81c807921d204e42a390db00b2021c42b922724aa500c85492c522110b9682e90f5040200bc046903900b201e4172907d00ea436c854853505ea0bac09c92dc85d71ca4a13854f2bd6403ca02910885cb417487a8201005e02340df82f500f243d403b813fa072016403c87531d0e436c2fe81390a6a4c3a046d05d011a0034038806b00e641f47de90db215207ec017813f21320b9485e82eb27da4f8c2f390f5144214d42ff923524a10b9601782c301be0be2046c08d21320b9487a85e78aa6477a172cf15011a426486d94252152014c82e82e51f7a00bc10085350bce42f417593ed27c650542ffc05d1e2a021c09791911ddd179e046909905ca3ef478a942521520b0c82e8201005e017429a92ca85cb014c1788557016e11842f3408da0ba17fc85491eb217a023487494270a9e403c86d880d21ea0ee47de82e5008e29021dcc13d0402017c75b816d90064432046c2f920ba17fc854808d23d642f40b6831b1f7a0b9402380b486370b240a1854705c62eaa0b6d05d23d642f401d85230aae3ef486d82c9028649d488482e3250502362d291eb217a1d4c137803b025e0c6c87a808d0a46155c7de816d21b60b24100805f24ea229c75b9109220644343bc87d31b0502368f5831b21ea42f40468fbd05ca047489b408d825e169401d80790592151c100816d011a225442c910323b60d8218dc12f0b4a42f42a983b91f7a05b416488952206436c38e831b139117fe86d8153217a030c7de803b0f8e17fc15f92f28f8f080417c402d8e9e054c85e80c31f7a0afc016853128b904fe0a990bd01863ef415f80310e520034038907d21b6037c87a8553259e4b0428a905d221a17240fd816f278d00b60a990bd015e43f417a8153217a02bc87e80c31f7a0afc01887290f8e04fc2a990db21ea037c83e884b20ba014401685f9257a51b420f81f9239e1abc30885bf0a2d00b60a990bd015e43f40618fbd057e00c409f90db0aa643d406f907d0f8e212c82e817300ba3c544598857005a022c80781f9143a253c93e81f309a646a2459c153217a02bc87e80c31f7a436c3e3937c9097054c85e80af21fa030c7de82bf21ea0174afb413f815e43f40a990bd01863ef415f87c70e522eac09f92f5201d1f1e2a382f8818701ac0aa82f7278902be0a990bd015e403c026815101863ef4035884b0a461f1a425c2c10e861c5c2a4c76512c6) (q (ReplayFast.packedGroup 6 0x14c84c802d1f7a00dc2a890e90aaa43d429190db0e8200bc02d8963244e4a1c395907d207202bc854826f05ba30a4032d0bd141a403a02dc2bb00a6426438b80370a464a2c86d4053805e014c244910c80a700dc29190db0e8200b47de855521ea014c83e9287122a25ac9c340538e6e00b47de80370a46436c3a0802f00a23c540b9806d0412479405e805321520b5c0588291052610640978a5f081212442208a351dce40e41ac91c280a700b47de8037005e05cc104805b221a1c4c036852321b622c415d805280b717ac426402d805e016c87e802d00630bbc84c402d806200bc02d90fd259e43d439480510a26436c2a790e900ca42a415f80df0e9e41f4172903900e200b2032c02f00b643f496790f500a2436c39485130a4600c417191f120fa17f40ff8065059242f48f5813e80cb07fc02f93091415016e01780370a46022485490db0e821224886805b0a9a43d40329099059a21144be81ff12c641f491380750872147c8f3405b806e1d7403c802f21d2159c02d85e52886426202dc0892152436c3a082cd00620b9481c807300b626e485e40658112019485440898112217c4b582c7006e148c0178489221a1c4ca2c408980ba0b1c01b852300f200bc044909913ea022c2a690f521b612249a1910c811743a40578138811300dc291802f0e6e507c17390bd1362403c136802f082611d48818711006e148c39b941f05ce42f404b9039185241f432f8963244e1d0ca2185e521ea4a1c86d4065805e1cdc16a941e80b700bc0288f1500b60b34758909880b7016c032910880b7436c3a0826f006e148c01780511e2a016c87a82db1d624264044900f011641f40ff9287246a282a045c26f005e01440b98e6708720ac41ac811f2c1640e2044c05b21ea00dc291802f091244344be884512c6287491392e72071016e02f8037005e17942a690e91d4e2584388900f1b06440a01bc089005e463c8868713006e4264136943500a617242f282e705da0b5487a90bd1f7a42a42a5945912c625a44b5918b239a217c6b589b12072403c6148a1d0bfa18ca01bc02f011642a4a17803705c23ef401882db217a02340178f1521ea028c83e805b03fe3ab445387bc814709bc02881731cce082c03a843903e600a4357883f0ae217a2045c08d006e0224017918f221a1c4c789874302a642f41798fbd0062017409d90f528b20a7c4b2896312d6476c8c5885f129209f414e808b07ea0fdc25f82ff03fe4ee2046c037005e028c8548153217a0bcc04640a3805e0b84046cfbd0a96028a01bc195215200dc7de802f038650bc044802f00a243d4046907d1cce513403a84390de2479c28a86af0bc246320e1c1f9108a436a0cac0371f7a00c4044802f231e4434389805d032a07e410c90f50a964a9ca2c419582a642f401b8fbd00ba00c4044802f231e4434389875d027643d42a59459053e259420f880f23b613ac9c9827c827750bc01740a3a85e43d2046c54b03fe309a01bc265011200bc028874d116a4c6410a90a920fa015c03580b902a640e486d90bd09e257ec0ad90e9201e14bc39580bf006e309c48781c32591022601782bb00a6426416682c11f7a01663a690a880a71cdca0f402f811a43f4017803b8e82436a017c059007642f404690fd20ba3c5404490a905b604ec7de80a3005e4264029873706763ac4766829121b601cc03a900f066214dc81c907d06fe04c40fd8520814700ec85e808921520b6c02c813b1f7a023487e82cd014504ee023855504365002051c059014602de402910c814700ec85e808921520b6c02c808d21fa028c09d80b71f79028e82e80a323b6259404693bd21f9022604690fd20ba022484c82c1032a087c88680a3070a229210fc80500b1065602c803b217a023487e81951f7a0bcc05b4195811a43f409dc53721b5022621e8088816f148c10d95fb21d214bc86d408980b2023487e8089058e3ef42aa91de811300ec85e80530e6e0b9c1488f1505263bbc766900f0e6a443402c808d21fa41740448fbd0aaa35c2044c71300ba00d43b3829f12c625ac20f918b10be0a740458089266a0d640fc81fb025e40e483e825525fd016602c90da80cb0b6c9544059811a43f43a0905d21ea01647de82010a9600bc01d90bd1e2a019484c80530e6a443438985d1133a4f54163907d215201d475840658402211202cd0f500b2426486d808d21fa1d040328717007642f4179939f011a43f43a08047007642f4943907d116a4f442a88155016b43a404fc72b20710196046806521f9016687a808d21fa0164032c53321b5016686d803b217a216c881873705d23b348078059008e0a44188808d21fa1d04388876112ca168436f40598b0204ea01dc08d21fa00ec84c806521b61d0404f85f900b243d4299821f2455016604f85f921b6016481c806500d600ec84c873700a6023487e8555255a48c431e816b221a02dc389819505ae43a4854852f1d4a4ad4928409fa1b6019401d909900a6016481c808d21fa027c2aa819521d214bc05a419585da290205ac08d21fa00ec84c805300ca016481c806b013e15540b592ad221a1c4c86d8741016a1d920b5c2bb242902d601d90990e6e019404f92310b92155402c903900d6014c82e896512c621e40b58293016e02d495283f103f2053c83e900f02de00d40ca416b80ca) (ReplayFast.packedGroup 6 0x14e86d802f2152001487e802d219a0aec02c9099059642f442e900f00b643d410d934f2bf6014a02dc02f2152001487e805921321d3482e82cb217a1da488490db0e8200b486688ff1202489c94392e720fa40e410791fa80b30aec01790a900de00b4022816b21ea02ec45a874d0bfa17ccb0386171c85014e81c8eb521d100de01782e1215100be86d802d219a00bc84c800521fa00dc16290bd10b6440c029900f0a06240491382bb008a22d483e8743250e43d4961934f02c202d2029c00521fa00dc16290bd005a43344f7815b21b6295c87a4037a1b600b4866800526ee43f2017c02f21b500c63818796805f00b4866800521fa0b04af9800521fa01a4999400784223e02002c02d219a001c85480051f7a00bc01880372132054c85e805320ba085402c80b92bf6056c87490db201e495495f8e8080b3001c85480372132054c85e80051f7a014c82e8215006200bc01690cd0ab643a486d9255121e240c8de91031d02403c0ad81f480a700c401b9099005a433440690f516a6241c4c585cf100644341fc87ba80934e848844037800a3ef486d8031000e42a401690cd05de02ec82e95fd221900c601690cd101a43d429390da805f00147de800700a642a2002c02d219a055c00390a900ba00b4866803305f20014017905d040200c484c8037058642f44018f1f221a403c404871f1c1a18d4888890b0d6a2184874808702620e4201bc02d219a001c85482f9005e4174100805d142a05b2018c05d0e460afc508402f800a0be400390a9005a4334177909902a60afc85e82f51006443401785cd220639f43bc83112b2d00be0a990bd057e00b486687230c3a01740198f15221a17347348a151cfa240448581f903fe0c44191918b10c20dec83e900f13ea09f40b98049025e0fc40d981b907a208e411d835907060de42f6829b0922170420f9464800b442400291030eee00b4866871b000e42a43a482f900ba00cc13384ef1e2600bc1779099057e200c88685cd1cd2285473e8901121607fc8c5895f06f60a7499b87a904fa0db4a2088e3232900be00390a905f200b4866800522061c6c82e9455070a2402002c2f90c3a001c854805d005a4334019802f05760afc1619099217a0bbc12495e9067e417480783f1082a173c100910d0be63834483890b10f62184002808701a604bc61b845907ad00be88482f9000e42a402e802d219a00bc84c82ef20ba2844998871f10ae44348c5841511a657a485e402f800e42a4884874905f2017401690cd00663c540a98723217a284417a905d005e43a4018900f1d4240e41bb815921b6037c83e820b006e0c449f39222806f01c41e883d706b20e04274829d092222dc73b89152bb500c61a28049281a057c1e88b29099a3c8c07b402f85f2001c854805d005a43343918a1120ba054c85e82f50e9200cc4fe9413201e40e41a28151005e518c1e8402f805a433400390a902a642f402e803313fa2954807910300924c345259109282640e2003c2e300b2426401b80071f7a00bc82e91f100622034401907d120e43d4886816f10f61eba02cc059000e3ef478a805b217a04f409b900f2072012c03993e080b701640038fbd23d63c7c81c8131201d016601b80071f7a00b4866802f20ba00f486d852b00be021c42c91bd000e00c47de4037800e3ef4017905d03f647c483e4007805a4334017905d007a1d4c78a93ef00de3fbc84c8a1b06b200dc8078007207202fc02c90e90afe04d402d90bd0ed2442403280e30646440c16f85230e12436a032c57f0e46219c4328975120a1e2c74091030a460b7a02dd039201e43a401690cd0afe0e8418c883b02d221944828e81253e14e487a40598ab64d6c881805b217a016486d405b8ab6115cafd4059864600b48668583007a1e2441d852710ce43d4456880104fe4432003c037201e00b48668f1527de42643918753005e41748f59283217a442400390e90ab64d6c86d91030b062f04978852712ea43d48ee88010a0e4432003c319005a43340a0800721b500de01690cd1e2a4fbc84c872300de286c3a98fef09a2107c017905d0082016c02c91eb25060e1c0a7886b108202c486d85230aba075487a907d00ce00da02dc55b27f9016681c804121d247c486d907d00c200b48668f1527de426439187531fde107c037802f20ba149401b90f50aba279a01bc5fd1c4500be17c8535005e00dc7de855b0e9900de01690cd23e241f40188907239a203440190f5221a15040ff85cd0c6500c601690cd101a200c87a8e69221900be01690cd05de426401f91f120fa00bc7de87bf0e9a43d429190db00ce146c48791bd0c3205b2017c2ef213243a401690cd0a7a00fc8f8907d10122034888880321ea1ad488681ff127d00b6017802d1f7a00dc87e855700b200bc01b90fd005a3ef42ab805b006242f406182eb042a57ea018c02f006e43f40a9803080b700dc87e802d1f7a014e17b82f1217a054c84c4037805a3ef401b855121d2436c02d80532132019448a896b2c0642f404493d92151022601b8065122a25ac02990990e2e148c160945880b7014c84c90db005a3ef401b855121d2019448a896b2c0642f402d802f00a201ac0aa82150161019602d8053213200b47de80370aa243a42aa90f50a46436c3a0802f250e1cac83e9039115605540a7806480b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c3e240b78026209205ac01315dd02ce0098ae4815f004c25540a3802610c204fc013159d025e009811e811b004c549408b802629ca044c01314dd02160098a6280ff004c0de406f80261c32014c0130051008611e823f08fa19ac9024013802601bc503802080df0084009826f04da0f3456d406383fa08047d3405f8d0a009624a8b2e8043008400980248043004c010805f1522004c1e681710165017e57e826d002605c454f89c3021646a425689b513ad017634794c6804b042c7e1402182e20c4a00dd20d22fe45ba009c3cd04de017c8558f17003600944e283a113a201bc8d484b500c6004c08d84d520762c64523836f012e0f245414013938a0e8402e8f172352018c4e8826d21361c1c38086f900261c2c010879701f6441440d90110d021a44045832304f62ac41b495e3149901be02f89d104da426c00d8025138a0e8438386f90026008423e84b1129a1e5c07d910520222a4419183c300de2a9a02fc01b00bd01be58c808d148e536455a405f804a017c03787ff143101be012806f07422c641b48b19148e12f427088f510e62ad47368b3880df017c4e287070e0209bc138827304da2af41df83c9236a12c4541835502a21e94755405f938a1c1c37c879700bb0f2454840258576009402f84eb00ba1fd400283a11632138c47988f511f645f4439893100fe1c1c38086f90e1629e47948a470d7e2b9c3608fdd0c022d340bf88c916a9017e4e287ff099501764e291c7129a2af41e74025938a09bc13680a300ba00940ad8341068a01bc401881680bb0aec4e287010df209bc13681610b661dd40374025814600941a182bb0e021be4137826d01121dd4540808513890096137826d004a027c66980ae804b028c02e826d04e20d54254805f138a0aec137826d02aa0094057c0af2135009638086f9002600943ba80ab0aba06cc4a0933b20be17bc3e040a38576271438387010df2004c012809f02b602243ba80ab0f2e46bc85b886d036a1f0482f40898112028a057d0ff058242aa051c26d2135027e136826f15010226044881e812f2a54a6c8ac2811b12e425d8a4e81172a7c51380dd160d022616090fe80df2aa47b99117058e4482032c653242d017e137826d14d62a0202ec27104da12bc1aa405b89aa46d202cc5bf0c76014e356918c809308ac40490bf1f7e0b0c855403f854a3b6201dc69714de460201cc831271900de220843f092100b60b780611071005e03080bf0ed5001601690cd000a43f4007852921b5003e01690cd002e3ef4007800500b243f2019d5a3285900be77e9204802f001487e801721521d0c007802d219a1c542a44017800a43f401d8017001e00b4866800521fa1c543b291b312c6489c01790e90afa3a8c881900f21b61cac81c93c125460d2c84c402f805a433400290fd0e2a25948de85050b92258c913800f005e156487a90db236239ec943910d20ba41f410484fd02e6213484c4017801e00bc00290fd005a433401c803f201e426416b82492206005c2be90e90ab2057487a8a3121b5005e007802d219a001487e87150072403c01f909905ae0924881876512c6489c4b291bd007a4174a25910d005e14042e6932b21ea1ddc2ac910921b643a4941809e801f005c881800f00663ef2007c03721520aec00290fd1e2a0b3c16690bd001e4262019c017220600dc854802f0576001487e802d219a01bc0199099059642f452d85590436436c8748995201e3a0475a89012072489c1be9333191a019c83e4033802e440c01b90a90066442415d8f1510b60924398804521e242f480782930bc60cdc86d924708664ba4773838d207100de00290fd058e0b041628fbd2132216c85e4033800a43f401990bd006e42a416382c11f7a216c84c4037806642f415d800521fa3c54007876921320b347de40338576001487e8f15059e0b141658fbd2152426402285e3056d005e15d800521fa00b48668017217a0b3c16282cb1f7a42a484c8033201e1e245e0903925064422019c0bb221a01bc78a8347056e442486d800521fa1cf4017802d219a00cc87485591abe43d40fc820f0b9a4f4c83e4033800a43f439e802d0a3a433200bc2bb005e00b4866800521fa1c5400b90a9058e0b047de909914b6011405d821b0ab2260c88690db21d240e42be872b1d6a243c80791bd067a4a44283841320b9005e017802d219a001487e8715002e00dc84c82cd1f7a296c037821b132a1564807843721d1005e15d802d219a001487e87151e2a005c95491090e7a3ac4025900f2732140a00bc2bb005a433478a8017001a01cc81c90db067600cc19e8331201e0dfc024850280670cec1468291080a1bc4379837505660c3c219402f805a433400290fd0e2a3c540178fbd00b60aec16782c7059a42f48549099006e00cc874800f22061d844b291bd0a06403c025833d02be4dd4758400f8e620cfca97828f001e00342078405133e0dd437d830f08660ac2019d0db000a43f401b802d219a00cc38a84371856403c4b28053237a4874881405ba1b600b4866802f1f7a001474f90fc80b33a7c86d4053800a43f415d82cd0492426201bc005007643f2017c059005e42a40378037042e417402990db000a43f401690cd25a225948de8e0d016d016601790a905c243d4029800521fa436c3a0802d219a29fc2fb835720b9) (ReplayFast.packedGroup 6 0x1b8c27885230ec2451c27784f1101a4522137c6830d4213bc279826f053a0a8c2c2429d8b560a74171c4f11dfd0a7634186a1053a13bc27a84f305c224a44a885d50f6e4eb4543882d1a9a0b8a137c26f0b561e14341829d09de13d4175895112a62574170892b11fa11dc23985d50f6e09c450c82e285d71a0c5438ff3105a545c171426f8d061a8427784f304de0ba606685870547246c91d426f854609bc8d78a2885471a0c350829f89ea13cc41784bd275a11cc131428f8bae05fc4f14271905e137a137c6830d4209bc35c86830d4213bc27a84f112a2254c49a892b0c0a181c2eb87dd037e05fc0c580211446111c50f426f853a46bc507421b853210b2032c271051e13bc27a829f0d4209bc110868b05c224a417580650c420ba415185d7037e1f740c895e114b2111c52940658d42086c49b8271051e019453095e1037e0ba414d862315ea52ac4f942eb853e1a84147826f0d16088410d889b04e2019426489ad05d627cc765844f15e90bae13784c9053e1a84147868b0442086c44d89ad05c224a4116827109de13d431082e90bae073c23382ea84df09bc14f86a105de09c414785c900ca13bc27a84f329621e1476482f10c422c7c77d942285e309c4ade87b729621e14350828f09de13d427884f30baa24a4497893505c2247c30382230b0a06fcaf08a6684df0a7c35082f104e20a3c34086890d521b5451980fb14ce1324137865513ed0a7e138828f203e0bcc51f829f05ea1a2459a42f5a03e09c407d8a71044651cc06682ef09de13d42798943123e161c59a42f3a03e0a3c34582ef04e213bc27a84f3296256f4a8587850f6e2b8c0c885dd125e247c2c28b3485e320dc13842ef84e220dc2d28ad285d709c414789d913d2064422389e484e309c458d42e189ea13cc35088ee854713d427882a2851f0a3c13882e1161e558451442e1851e20dc17086ab01f6522c51c42e185d60a3c14f806509ea13c41708a6114da283c7318a8914a611444ee8a590c52072c26189f12376181a170c83705c21954a71828f1f3e28e2170c4c905d60a3c14f88370d5209bc4fd82ef13b109be80f80650392093c44e884f04de187478482e085df192478442eb906e0a3c80f8a3f16821a4c32494b6853f407c35086a5147e03ec538428f851e5314175428f85d6407c0328f9f16822c944fd829f051e2664536428f8d42132414789ac85d7088480f827109ea13cc5878b130d422c243468943123e192427784f31062357436c87850b4a1612174c6a1056d008e2c380230bad0b7e35382de85cf20dc78442e58d4e31d2171c9b71452252c50742b789ea13c415b42e1947e18a4517429385260b763008ac484e309c459d429f853e18bc3148b40853f27ec31089fe84e320c414f82710db10a7e2da806516560b744e9829f2ac2292200ac4af22ea03a427280f100290b7616e86ab04e20b7e348951485bb0b745a782df0d2609c4a7f42df8d12019427a84f3165629ec524862f04461a9450488ef111a4f5c2308aec85bb09c403284ef09ea13cc5a78a7b0d12088c35288ef111a24a42ea87b705ba29249eb8e6d15da2adc1f090c485bb13bc34484f509e6088c47789290be90a8e10d9448853f16a414f420d8d261aac32486552b7e46bcaa495831062542c10681b905464d942c98210858706fc0d242718caa1924138861d00ca13bc41882c31492353474e90ce85b725142eb427184e220b416d86490caa1874348950b0586274c5248a7b1a9a545c0b686ab285a1f0c0a98210858728241618b4e85b709c441686490caa187416d829f105a165452442db80ca16942d48a6113e62c9415182c3145d09c635282710c92187416d82dc84e3088c30e84f509e61a2447789290caa18fc50482d704e10b7632a89fa85b70b5c31f8b4085b31e143db8a1885af1a8c13791fd22710b560cc80be859f13d427986a111da2ab2165c499265a3a42164c693095e45d409b84e4858713bc27a82bd8d160624b0b92e2856f086c49b860685471aac34986d6854303348dc429f89de13cc769868d290d0a7635284c9135a188c14740658d22019214dc4f509e21f743054293844613d427986691146093a148d2df1f990a3e44e884f04dd0a361d68f5e84fb23d4ad0427b969e069c524427381560592138c61d09de13d42eb817f0312552451f426f89ea13c40e4860684db1edcade42678d5e5332132c07d040d09262ed865d0bbd08fe04b8260847b12f417f84971b09038615180e0818345f44d080c0847707d449d8b4484733a448e99194843f1ab431d85bf0c21086e27984f511d5086607b93890195085e0cc80f6842b3ccc11a4211844a247433f4209875a482a0fac685151907562598be683871e144169516837b116ca1e81b6836716e40ac91fe82b7056c18580ca832b12bc1214171890a46aa0b6d4cb1922545a0b5c7dd0f3d05a632a960882bf01a4150925482bb05740af8c0b0322319a0afc187031633520aeccb5188a06246fa41578ef24de20aac3f91e6d053e0a7903e82a71cb401dc77b00dd004e009803a827f004c80e413b8026123a09cc013140104de0098c288133004c04c413580262d8208fc0131ce9005600980148217004c80d40fb80263d5207bc0130dfd038e009837281bf004c58840c380262c2a05fc013160902f60098b028177)) (q (ReplayFast.packedGroup 6 0x5066ff942b19d904ce3f68f2f02660504a95437d87622a8a1bdc1c716590dde348883102d10dd64d08f6886e756f440294e2826f552409b91ae86db03a416a42f39136227442188e528ad0bc6418820d841a3e52109c6ab099e2664109953685df05e403a81f285d71324111917d1342108c47442cf935203fc45092d8853f20d4a4b429d819a519a149c4b10a1e3b243998816852312c4900427d8c3a0c3a032c27d08ce09f4a1e82f109ea13cc14e80652aae269434e82910d0e254c35e85a504424eb430e827b053d0a46148827d098611444f44291853a019434384f509e60bc4110869d275a18b417988971d2209f414884c305260bac5704293a87a09f2148c4f509e60a7403282f10d3a1a1c11093ad04fa0a44a1e829e8523019414e868704420bc427a84f32aae254c34e93ad0d7a169430e829084fb0a7434e82f100ca1a1c27a84f32aae254c35e85a504424eb430e89a5052609f416789ed05de3f7c58985bf2b162bcc261827a859f0a74178806509ea13ccaab88f508d90a4e167827d852629ec14e80650d0e0bc434e849904f90a4e14e869d05e2019434384f509e6555c4a986bd0b4a08849d6861d1136269452e953305264b649b98ac50f322c4c07f81bf0fb20c3a167c2cf299e2c6c14e869d05e2019434384f509e6555c4a986bd05e6225c47a8372859f0db414e869d05e2019434384f509e6555c4a986bd05e6225c47a82cf06e7126425e954d09c205044e942cf853a1a7417880650d0e13d4279955712a61af42d28221275a18744d28af309860b3c13d8b1286db0a7434e82f100ca1a1c27a84f32aae254c35e85a505e6225c4d286b1034a046c4a684b510521e642cf8571017a02744c980cd01da5534ad88aa085e30bc444b82f380ca0a74343822109ea13cc34e866885e30bcca1e8b4f00ca4f5c179829d0d0e088427784f509e61a74477891915da40543c28b3b0b0a1ad4178846703122822179c2f305390da61f693b486c31f943f0806e86af05fc46443478b7e51aa146c833238909be3ca881c84cf12e414642538d5a463430b82531fad0196032826f16bd044e0d68113026e099a1a1c6af01160982137c26f14910d062d386bc853f0d04316829e868327ec3138b40861f55ac75f42ef961e18b44f6426f84de13bc27882b721810ba63938725143109be13782e92a262822174c6270c3a2d5c01dc4b324021a5c11285bf043e0164936958d0fc200ea150c21f253640ca14fc61f13fd0136026926481e703cc120429389ea13cc11188ed09920a4a010c0212af2068c0cc82f684fb13d4279822311d609f2148c9a504f7209c41487d90f320a42089c6af0b7e1a5c112825b16d64ca4045402183ba55dcabc8021090a11f408984e5210a03da137c26f16ae09ec14e8a49053e0c6c53d82a104461a744fb943d2c522cc456e818b05e10a8611186990d3a13bc27a84f30d0a0ba4477882d1232545c3c282a10b190b8e17b825a853f09ec14e8a4905c62c6c25e882f02fe1a7414f89f705de2cc42df81af15ba33c447988f71342221c78082050fb206fc356861a853f1a1434e829e85c75524524427b949255241718b1b04de0c3c5ab829d0d3a05fc5248647094a068c41684ef1a9a49947ae82f104f50c3e524829d0d3a0c3c98882ee861f292413d954885c70a745249549105e1a740d3830f05c50bbe27784f505dd0ceeabc95492b06066404f43378d5e0c62191d5170ffa286218dc6af1302133c8d79549026e481218cc6990236096c5b5958301ca022a17cd239013d0ba627a84f304461a7c9d6419d8b8e07940ce936684df292414e826f05d2552434d84ef09ea13c40bf81a3034e06641878b310bae24a449a8607037e13d427980bb14ce088c47742e985f2274c34d84ef09e616ac34282e9235d0be6137951304de0be453d8313aa9246bc072958305a90c3e0328313168e1a2459b42f985f20c3c189c6830d0a2cc2187c2f90d460c3c48c892912a213bc27a84f3235e5524066817f0bae2cc42c681c30d750c3e351822309ea13cc47742f98d46088c03284ef09ea13cc5a38b372a921a240bf82da85ef044c086802885eb135404b825885e720bc58d42f189de13d4279868305b50bbe34185d71256254c35d426f84de282210cc29b09a61a5c12c918303c619d407b821905ad0a6e089957484df0a6c0e4826f141e072c51184d3167d0b8e27a84f30d760bbc4a8847311dd09be14d826f0392072c0df82e314da2bec26993c885c70b8caa442ef89ea13cc131847727590bae2238afa85c713bc27890c10bca434a170d43f099e12941129517118e1d641bb83d1092205d404b429b8536292427884f50d36181c49e888b26250a6e1378065148a0a6c5a342d781124bea059c17f035a067c10281bf01650a6e032829b14ee0b5ca1e8b16853701947318ae905362bfc25984d3027d0a6e35084c30fba072c14d83db29d5042e25284cf02150ade2598699164e278c02884890a2e1cbc50c42a3900a202c40c426f84de0a760328b5e84df09bc17186830d4217242fc86ed09de13d437286e30dd613c417082b71252175c2ea818b03f61ee44c4898712e625943c3829d0546148c3b082eb1fc6154c7f242eb8aaa155c8ad42a380ca13c432c915d1fc6011ca76429d80ca13bc278829d0cb2451a14ec4ef0dca) (q (ReplayFast.packedGroup 6 0x40cc30d861d0fb21e7a28ac4af1f09144e7eb9032841312541044505892a3dba255c5bf2065123e0ef84aa88671e641f5c5a5155d0b3e074843285430fac8da40bf9b8e0b3c13d407f80fe02fc09bc63b0b7e0a8205fc48f017e01fc25786990a0a0fa4adb87950f2601bc3f282a30c2e4b7c0df81371eae1e641ce450581c61412283c4d123691416aa4942d02e6106427a91af0d6640cc30e864306464c1c23885b9068a03fc6a444f5895e19b42e3819509ca03c40dc448f817e01fc01d95470a0612264a88473a2fa268496c8f3526e508463cc9566833b551c281946b12a102fe32384af048201fc05f9549235e0adc0cc80e9091e037c071c6830d0a394a06fc69f0d7a1b244a840bf880a12bc120807f2a8e55248d782b7033203a4014848f03be1a7c35e895113422b143ec924880bf307402f8c1680ff067405f807f097a037c7318d3b1a321a145ac8a8c81bf1acc2fc85010d3246bc69d80e9184616ac108958f1a321e643e780df01c64bb41d683b51a1a00fc67c42118a0212f434e84950dee23ec13189310c5a13d201dc63b0075067605f807f1a5d05d687593db21ed01feac1817509121abc282807f235e0334074808b04b603fc0ce8dfd1bf6312c6de85ab0c5a193a03fc4bd0d3a1224abe86af095e0fc434c942d0292171c0f2821107b615bc7ec861b0fca1fcc03f417582ea560c6f8819d8d5e067417c80bb08e6121c9228a5e8a0b1abc26a9183240a079404b417589121abc11283f12a9246bcac1942d083203a40ba8c631c5e38d42e381e5096a1a14316930511a1140e34e81f50d7638a43168c5a8a031a0c3428d3689fb1fbc6a644f78c8a064a27ac1f51a6d02fe23080bf1a5e34ec3428a8d12ba23f468c84f3897a33c2278c299084d13be95c856489d300a432387f50325132e2d392028957075c014448f8b4a574c32280990ac1122625786970c76065408984e488ef022c52f839088e70e4404542f9833a0be205fc405017d0b560ee9248817f55dc242957903ba048405f82d52a810e1634f885514c90b860328467287a2ffc12e84770d660b841c2847318f6397434e86ce88ef0974676447399da035472b425d84ba1096233806485eb20cc0324031881a519450c86f5006109760329629287a50b434c91b92b46097403284a7106611440f88699237256e4b1484752a9250f420c942d1a9a2ffca4b83452736119440187ef243e0bd4158911b19ee356c6b181010849106600c800d03710f3e63d862d1cb90dfe8f9826485c30dfc730425d8d320194267936d2b0602ba0bac02902e605d412e830523690926ac1869926da20cca1e962905c250b40b9936a815f1ac4a0b80ae841b061c3c641f383162782032ce3903e62ffc1068e57097a1aa434888312a160ee46ff8e4b049233b4769888d10e645f447a83cf18f60ddc6a292d901fe11641d08065083204d43d1934c88b3125426d43cf8d1a0f3c1658e5d08321056258940a8493542c6ff88310d2256fcab0953d0f6e397463d84ff0c5e062c12488851f0d083671c81f317fe105472b8de1041a33b4769868d111a45f425c950b1bfe0b2c63d83771e223512106c4b91062542c1068dff1a8a1254220cef11e2110fe3bd859e887b1a1431584ff0d7258d42c442158932085221bc6830d0a393a1fbc0f907ee40420f9c1f31cc110ce078802883e707cc218c82f1c7107ce0f98bff1c7212f42308e5703ea257447e8e390dee37fa1b6d54903460db48d7442387de568c4f1440990fe002a0f9ce611c722ffc0f9841906fe36e477b8e5685d3062c10241f39cc22ffc0f980651c7212f44178bff1cae07d44ae88fd19e2117c6ff41f397fe07cc17484091c6e08bc6758d43105a12ec7988e5488130ba40f98bff1c7220bc20442e9a38e0ba21c2c6870d0a337a174ce611c7207cc5ff882f1bc233b41338e5683e739842118bff06fe07cc71c882f01be351472b8af71bfd037e8d780e92a921a6418883f10f9e56dc73180df25da0d2c15b80572162422485685b90e42148c452944f215d07ce34c8225070a07cc09cc4b109aa089418291e9024604ac3738139006e1f9c078839f056e278c05a804f05d21f2c3ca873883e7089418284d5236a04ac373817903e601d41ca83bb08d50e1626a8305096256dc78c87950f2601bc26a830502561b9c05a92db070910b63ca879300dd108e7308bff06fe108c34c8311216246bc2dc80e90a4610b407183f12b6e398c02b834b056e42bc84490ad0a3648a4390442397fe108c74992ed105a1f3c2168e371bbe3e446a1442d885a38e2211ce61044e0f5471c882f0846134c22491af25da0ccc3e6842f87d650b2216c82f097a0dfc6ff869d092a482c3428e5688472ffc71c8e1f22de23ec49881f51cad102667684091a89106620c8db880cb019471c42f59bc20eac6bf402f89aa0c142578405005e0bd404b80bd24b2460a017c1d3033200ba20cc3b31c7110566f083ad1c710b9e32a82e6881f127411a44099e5e1fb2202c4af29010fde1fb80d701aa32821fbcdaf01a6337a032c3b51afd00563498014805b0194016401780ca005a005c06500150fd603286ee87db019442343e580ca20f21e7c0d50b5218bc76f43cd90a24b621dcc6530da104fe257813e872315c492b438787663aca1c2c37107ca07ca1bfc5ab1cad) (ReplayFast.packedGroup 6 0x19c47a691b50f4a484c2d1413d89621ab4a2f929908d219b433d83d500ae46d49098307013215945938d52826342bc28c90b481eb1acc2dc95d321d61acc2dc95d3003e3c0c86f813118f2115c359807f2ba616e478190df01ea04c425886ad027a1fd42a986150b8a10b440e830d03d504f625884d7027a19b42e285c707de10b47a6881d03d71f2c03741318d6616e4ae9801f0d5a01fc0f081d703ba07ac18281310cf2171499d859907de0e4c8da4131a26604c4315869d0d7a25444a9887317de34dc6948ed3190907ae00f81dd03ae078435985b92ba61ab403f84d7027a171499d83ef213e46d209ed133026218ac34e86bd12a22fbc6a041318d3a1af44a88bef1902344c11d8d3081eb007c7a795d300fe44cc2e78b23003f007c03f8285036e157482f864320a6546c25e869d06f2561407a827b0b4a037c88a81eb067103d64d588fd05f1007e2ae8643003d017e8de91db1c1a09fc8679443213500f6611862d1a81007e03f9133003e55f420f855d0a4606dc35683110bf21fa4a2f9303000a4a642dd866d007a414c762905f209e161c3a580572456415448789130b42251caf686e90dc21e9c34e851920b61af415d881112a2017c82b88ef01ea413201ec005083e148c01e90f721ba161c3a590eb2456243c48991bd128e57b43708e7b0962206c09a90cf0eda510c48690ff21363efc21c8a8f0a3100f6002841f0a460c4402b803d1e0a434c8768eed2456243c48985a1128e1f7c37486e10f4e1a7428c90f3275a0aec408805f21de431407ac5790f1d015e258876d0ff604c201ec587096206fc002841f0a4600f43a5922b122624544a3896b2bda1b843d3876100ad017e2589443164e3b0a02bc7ff21f500f629190d121aa00f48608b270afa1544801824d1f62080409e805f183500f639f803d27661ffc86c401f89621574356807f28be06dc00f905f00ae02c63f2842d0fde205a02bd0dd21ee148c2fc800525321d2c336922b026a243c3b691bd21fe11ac47f82bb219e1464a2187172135007e258855d0d5a01fca2f8523036e17e41bc805720a6413c2c38339254209140f6801f0b8e03d48c68611085a1fac3f8905720b6415438c8519057602c42a48ec2848b3564038806d04890ce62ae807f036e0de4356945f03ca0fbc3fa9051209e3b1c1bc84b10d5a517c29185f9000a1d2c915890f122a476c4b5858304aa165c7a691b520b214d482a8e9b20ae0d2419c8335208e3fdc36e904a86f312c4356945f2066185c33687eb0fca04c6216881c80af1ab403f805706f204c40f685c70fea1842098cd5900e201b4803903502623ed21bcc55d0d5a517c0f283ef0fea07948698f0709621ab4a2f8523062217e4002874b2456243c48a91db12d60de412a809f1e9a14d48768573185643122b9c02b2886011c8478fb50e2e0b349114379a5be01fc89986ad073a460c3cc84b523ed015e2ae86b300fe16143fa805682f7510c28b926306aa0de493d4057a54212c4356945f0a46001494c817b03da015c6ac807500e201b42b992c7122e21842c6876d0ee610b49f18ec28b1b1ab42fc852f2886145c670870f0a3216322b9c573206116162c3807f2266471c2c285cf8fb2165634e86bd12a2268441395050a7916162ae86ad00fe517c0f283ef238e089c2c384b1062216142c1812104aa027c7a685350b2a461c2b29409014e01147738ec30eb610b22cac02b0bf2148c002874b245624544b5891710c2243c8ed92990cda510c593850b008e01bc2b385970eb63dd415d858d12fa252430790971022424a2c6cfb7201208047474583a5be01fc2c145878b56394c3168c708b0b157494c866d25be1ab403f945f03ca0fbc8e382270962160c8e48255013e3d3429a85850aca029c2354585a1aa435c2919443164e142c845900300de3a243ad8fcf215d160e89986ad073a460c2c0c799096a25c22becb270aa215ce80181311f61157603f85730afa15722b9c5730afb187435995d3101605d22b9c07f036e1accae985b921be41440ae862b0c62303c624823b18d515760db8bf120a60a161428b8b16ee061c5eb4245a0463e6c0988ff6834712bc01482cf034609122aac5b92ba6437a293c69f2a5106ae0ef81d70a4d064e2d58e2e80ff00ec0d5861d0a4201fc74b81930a4f0b3c8d7407f80fe06ac29082b70a4e18742aa45218d321f9429081348a4f187434c95b708c20fa43ca879317e210b41b0876d0aca185c22f851f8a4e4f420d5c07f0aba12f45fc8a8712ba23f40d582f889cb0fbc37e890885f31bdc5ed41ab8aba01fc5fc8a8712aa221c3cf87d912a21a7434c84af2b6e11841f4842d035613940bf82a30c2e1b240df820516c906ae25e84af0d5e147c28e82f9035609122aec07f17d9156625e895d11fa09c22abcb9b0c562e7a2aac4f52531154e33693f48a9b145c2b2454b955e14f22a4d3e3274a15922a3c0cb2ad615cc1b04541897a14f626395b488ef07a40458a5f019506ae0d584768a3b03a428e447783d2079423b45398cda171c53445358eda1dc403745218fc21fac290423f89aa08fa299c62b0cb514c662092010f2a1e4c1b0451d81e2022a219c51d1fae10cc99d452fa5be1594a0d451f8fca4cfc28f452781e2149602189e28a4310b450c451f8d661f9430b861d0c8647dc2dc927e8a3b)))) (q (q (ReplayFast.packedGroup 6 0x12421c0c30707210dfe30d87f30c250de62e283f31e9a01ba199c5ab1bad090e1b087b11e9903c6078812d169106ee1f98610835716ac6ba419d8c8a40ca0cac6870c5658ea0bac3db030e0ffa099c18b0c5a0dfc35c40df831618b4402905281471a1cb1940578c5a062c35c83fb11be257200fc01f00ae01a64178bec80af007c02b882d0829015e05183f100ae064c356801f105a1acc1f487cf10da1e043ea850f0f2619b41b086110c860e4c2dc800521ce434486186db0f4e1c7c3ab87510f724284870898500d214a4af840a38146015caa38193003e20b406f869d1be238d47178cd11a5e06ec06a888d0d9e45f463193730c8e06fc04c40df80ae064c00f882d095e1a7434c95170f0a090c06680df1c6a38bc21e8e2681bf14843218e1d253206ac27a40a380ae064c0519547003e20b434e8e351c5e334406a86cf18c6191c0ee809881471ab4359852101461474078861b1c3a19e42e385b9013e166a051c6990329015e417801f81462fb400f83e900ae028c359819301be1e04029850e81bf18740ba407f9c6a18b46314057871a028c5f6807f003e015c89980a30326471c34e86bd12a2254c8be887301be190c1bc81bf26e6118409940df803e118406f41339a5231fc60d8df31a4d015e0518bed003e118403f801f069244cc05180df0c86015c281895122fa2684099819d2a664b6433c82898f323692099c69d2266064c69d8d2918fe21bc60d4057803e0d2406f83e902661fd432183792afa1abc1f484a9253219b4adb81eb00ae10b422f8f7b07aa1d6c2cb9183090e4ae42b2919927a104ce3fa864306f2079494c8c610cda027c02b855f008e159a06fc0a318b2202c02f40a3803e0fa405187810a1e037c029c66d00a5028e00f844b0266471c356801f01be0fa405187930f2a10b41b080b518f2184496f85a300e2171c23081ec814701fc09991c7003e037c23095b70cde0c14051839d02523cf41c0837103da0de2051d5b70ce21ab41f48305095202d43d1828906aa45e46ac83830666474405143e180ea186a099c13301bf190c40580de8267007c2308133003e0f841f487e50a1d0f8609984ef003d04ce3fa838d003e04cc1f483eb07c21acc3568e1d253219b402b81eb0896117c95092ff0a2e4f4429743eb803e0fa41f587e50a16143e216886c8a171fd41f5c01f07d613be94c866d0f010fae277957d003e0fa403f81332b0a12a470e929903d219b43e795b700ae10b422f8f7b07aa1d6c3cc83eb207e22ac9ce8f6d06990fae1f5856689df007c09986af05220f865f8805e8727143c39983e0826704cc1c6c01f06931ab414843398d5e0a4631d83e90b7e4dc48c6842c82670ce41488687026634ec343849910c621cc4a98a8c8673471c1488499097a0ce44a9895d10e623f476984e1075a375a19cc2910d0e007c230869d150e161c35e430d8b56338a148c29112ba23f400f807f003a117c64a429180fe44cc14842f9a94a09ea148c07f151a338a13fc3ad245d09be3438132849b34a468893d718fd091631d85bf0d2a12c43e688c9041f51ec90041df8d0e1a0c66541d78d3a2e8a02dc30500b506ee5a29569032238a20bdc9510681057e2d5838480b34eac216401f803e016431d86ad28be10b4148413d8c7603d609e81dd01e904f631d85bf014a03d62588530814b1f3434a8f2080bf1acc2aa4051970a4f5c5ea401f80a2007c32380a501ea06ec02f809998f205ec819405f9efe12c403f8f1718ba191c356945f037e075c0ef83ef0d3a04f42d2805f01320d847e687a102bd06ee00f80f50c8e02940ee8bbd18f205ee336813481eb029406fc6b32ba63d02052c01f0c8e01fc02886ad01ea037ca2f8c5d09620de434e81bf03ae077c1f7813d0b4a017c3f887e5013256442af842d1f9a166c052926102f5017e356945f25324b7c630866d0cf63f3490981eb016a017a09ed5850d7a04f44a98b7b172a50645cf413d8d3e1af436289511da22f7206fc6b300fe03d400f864700a25614ae985b921be155c09e862b01be2fa209ed5d301be2f9207ac01f0c8e07741bc40a389621fd43ff85530c2a20742e2842c80a3007c323805080cf08a4997405f89ae46d2028c01f2b5e028c07a801f00fe0c442fc813d206638742e3852303f243dc86e907f00ce146c4878913239a18cc02887ef221d014602f85cd20be433c02881ba827b1ab4a2f80a3003e075c0ee83ef1e2e04f43f284b11efe10b41b0830d02bf135c7a6409983ae1ab4a2f856f0ae20d8429a8099091e142c2b2413d803e03d4051807f03ba43740ef81d7037e1ab4a2f8523226617e494c92df000a11a43a5922b122e22e409e85a50b5616646518d3a827b4374002874b0cda3c5c1f781bf0a4604f4182815f1fae04d48da876d071a1d6a0afc359016a1e8c3b8890921fe42ac107867d1f7d04f615883d5215642fc5c786c5049a04040af40a3803e56bc03f80a30b56064c6fd8ce31c2a394c24a93bb27ad028e1bc80f50d5a517c03f9133003e075c1f7813d060a12c412287eb0fca10b4186881d06c219bc33891b50b02168c051838105160d3a122c4b1060a075c356945f253219b433d8057236a07ac05a92f701460e0405284ee83d712c43e5826e827b007c0ee80f50d5a517c0eb83ef03be135c258813d0fd61f94216881d0cde) (ReplayFast.packedGroup 6 0x1a7c35e895112ba23f406084e2842312e434e86bd12ba23f409886f719f2117c68c4127801e049c3429547026e349a093c1210d3a1af44a8917d26e606fc263852701fe233c3ec821112e104860078d2e80971e14478401f8b661672007c01f105e003c00f8121097a1a74abe805f00962ed45e484970c99048609086af063232ca007c01f105e55f4093805f003e003c74c8ee4827b1a143418c6a824f007c3578319024204f409382b98d0a338a093c127194904f600f81210d5e0c6415c9133052204f215cc69d0236273c25c8aaf0d7a18e44a8895d11c223f48b784df06c611bc161842682431a1c34e86cc81eb0e9461d401f803e373a053c685014d007e07a882d00ce03d400f957d0241015617f8054824320b4717868519a2382c6d38221097e0bfc736849f111a21cc4a9869d11d21ae41ed807f242237c200fc0f5105a007c25881210236502caa38cd118c601fc15c86771be10ae6258940b003e1e044a085b308be1a7435c8e351c4e35a44aa8189110e588207ac0f52afa012c5f640f58d5e0c6466880f50d0e369c71790171cd903d60908c63057233440908df112f2187407a807e8573007c08d8c630d5e0a4403f935f0cb62574445812119a21abc14881bf1c6a06241024295aafa003a0dcce6d1d2236320bcd543197904c61d484e2824f125c1d28b2e8243532c00f40a781ba1b3a052c4970f91019e356803b0d325524ac195171a9a1e040dc92710e5a171c033856f06c2186a047c7812b4606e202ac49f04420f6c51b404f8b663f32025c05f009601241e9800f1c5e1a1429e8da71b9e382c06b82ff18de545c6a687850f9e37c41ed849b0ccd012e417805f001e011c77240499b9e0e9c6d340479d320ecc6c44041852a013c02589e280570104292400f801e00ac0bc805f0f9e190c29185f908be20247ba83a3009242d40988713217500ae359800f02f2017c2dc95d32162117c1d1400f905a017c191808f03aa003c97f8e1d063e1f643f89133005616942ca402b863e38743218f250726157c93d8046801f023c3568121001e027c04585c706fd003e02f8323014a05e404781d501f2089c2c98391036e015401591330b4a049c32185230d5a20b423587f50ffe0aec0538611001e15943368c7305f60ae439d8c9107c2207418e84930d3a1af44a8895312ba268443988fd06f6208c26f8c9d10c6367a052c3230c861ab4052920506fe3874792847d0cda1fac3d6881c814b0c8c04781210c86022c2358809014e159a047c3230c861ab441680f10b4a023c1bf8513063e171c3cc942d22661ab44b884330a79023e40483230c86029404786ad2542190c3fa82c50c220e742e3927b23de153202ac7730ab6153ca3a8054814b16fc01d80a4811f017c35683230c86460c23e87f50ffe0b14308839d0cda49ec047881c864705e402f86b30b72574c1ff822503aa0c8a1ffc0f9216240149908c9701a603546d943238d321ab4078859d26760c8c648877e86f71a742a58828858f1fd44058616858b1fd440592de806700cc8d7417987a6017e00f805f02f2525a154cb7901bf18b45fe406daa6a01b202fc01f08ce007ca1e83ff003e0aa402f40818c5a0dea02fc08107fe05e400f8bb30946116c058805f0c864a6433684f516f22ff45ed8819036e037a02fc6b301722fc402f95d30b723ecc40690a1058e4382023c0470a2d01b64e792730589012641687f51012012470e806d244910f69cb92fe87ff119400f43efa7460fba1f9d1df175a0d3a1f7c6ad0b3a250499d877e87c306dc1428f9b246e413a0cec48f033901b6036939c878f1694770401180220a0c27243918d2a49b21bcc6870d9d0b3612c81e5068615c423b42c5939e3de41a141bba68e564a078c6ad0b3a166c96f856f0eaa1e92040c01f02f2525c0dd86470c861acc00f80f102f2119405c863b0946114422d82a3100a06f4058880d0cda19ac40b85b92ba60b3404083e105610206ae986b30b7202e41bc8b2106960b1403e808118ca05747fe8c0a86f302e4ae68fa30d9630ba166c33f21ce43848288fb3211a0fe41668c24855311447bd41bb803e128c0bc80b108ce11947bf943d08a203c40dd82a9253238743368e7f06f10e0e62b8c7728c2312a121cc150c5a33a2058c7e1016106ee00f817909464e5c0bc801f0d66090c0dd85b886f34764950854c83771ab4a2f84a308a2116c27380b106f2139c22d84510d5a128c4079299037619b433d8f4d102656e2121c179048603c4356801f287a0f1c251846705520e44a2f95b910320e0c3c985348707157c1c185668553119c15443798ee21db494c867b06f10e0e023913c8487007c26786af044e05e4251845108b648140f28f7f04864a642678227094619b41c183352b710aa605c86b3287a06f414985b92ba6017c861905105523eca1f5c62d1c8d05e6419801e81e3007c419943d1a9a0adca8b85210f861e4c07886430a6a11942b2851f0c2d03c600f88331a9a201400f883309460fac22884671a9a1f0c29095172c5250f418d822508ca03c418284cd236a0e0c1f786ad02f21852078c0b92ba61acc2dc8f7501e2534c5908d6d2b9a3fa21f5d4f9003d0f5634f889914c90e4e3fb8566858b3f4c7e482c51fd501c693780710c2d0e463369033253225043f492fe871b19b4308438387e6)) (q (ReplayFast.packedGroup 6 0x3ca1e84c70d3a042c41683cb0d5a252c1bf804b18ee31a46118c150b4e2cb435c8195037e254c625887307d21e04736866d18760a4c287404ba87a0f2c228804b0b4e383c6b88cdb1c8e34d414c81c726a611bc1c5404ba87a1a7435c895112a625548be8873123624ac443804b1efa322467c8d3509523502025d43d0c72386c7078e91031213fc6f385d700964052254c1892c41015e5c08b8317162df424d83db04ee015a1f0c3ab0532404a1c2d2d71ef905662639492819303248b58ee2821705646eb810b001e128c18d84a9026e038a085c15918e20f8435684e502b2003c286861d0c5a2fec1c28e53021634ea286cbfb17520c6c69d43e189ca0564007805f07c218b4285d43d1ca5140e3db95c487c31a7435d895317f621cc6d9956319c50e16263869d070a3c442d288a107c113d64fc893b203113be191888c89cb1394273c00f287a038a272c00f1296056469d815918e20564007869d06fe50f46718e530c5a27e4ae089531c2a21cc223942b1bf512a6a1e8500894750f4899447799b60a04ab2824287d716cc77042a98d5a501a0acc2a9001e50f40ac83cb8d66573c31883ea82b3003ca1e82a90d0a05642d395d318d2391c4a5837f0d3a27e469a8cdb12a657040c488731c1e55a42238df682b3003c41982a90d66196c4a9887302b2017c2dc83cb01f240848eb84aa87971ab4184d51719224d1408f4159801e0aa40ac42938fca186a0acc37f094e20cc0ac865b12a20c24149847318450a4e253883302b20a4c1e5845108ed0a4e3428833287a114423b8293094634d4ae08e0e894720cc228865b12a250f42518c8912f2116c68c44a38d0a0304ae08f4b227511de32d895310e61a1425195c106a50c261bf84a710660564342830886ff20cc03343538c7239b46ce430986fe310a145c085085a0d4c1a8830914be0a2c037437f996611dc4bc84471b790aa632186ad28be003c419943d094e139c277837f00be0aa411284e486ff13bc273800f1066190ca1e85b300a6019c07880ff048612a434e827b06fe26943168873285637f2277c4e7001e50f418d894b00be0aa627785ab055113be34e86850d7a254c4398243095655bc92f8c3b031236da273c643001e20cc87b44e5ac521a64a8b8d4d1922047c0a9934502ae19fc0968b290a7112ae5c68e6d178512a626384c91a19128e342869d0d7a124e4a98873090734247368c8882b3133c0ac44779a1a57046e2415982b243aa219c5ab16f1056627681591301109e3188e3c87ff190c07840b1896202c2008c00d0021075e41781d687df18ec255424988ce0922138c4bd04e10dee34389ca80931a6c1bd4047809204bc0234175893a05d21e9c61f1fe506f623381bc863f130c18f43a3905e201a170c05f05c10da63f183688723130c7ec437b8d06163a1b1c4bb1d5d0d5e34e86c88687189cae1431f839627c217cc68f16650a563248e728377127c76d414f83f21b2a090c6870d71003e090882f05f2048400784bd18e2053cae98dd7037600ec19b8e410c6234ec07195c10296385424a844b1bf506ee6eb8c71097a06ec72086311a760d8c67141bbaba631c4113811b139e0a542df863b11921f3434a83910bda15c48f6850d068611f40dd4295a26639043188e1519c61264af2414f801e169432180f1052a00ec15b855f0ac21dcc035814f235d0a5600785a50c8603c409082f918e20a541ab85bf0f9a0c7c34a92991e421fd402943578c8603c407f84bd0d3a09ec4d488a1126209444fc8d36852b0be4090811b00be0f4c1ab8295217d0d8e343849902950d5e0238b9285f30484417812106ae003c17c86850b4e169463483631a6a09f4439837b0c5a391c464803b02fe1b0466d437b9ba257040a58e0f092a112c6fb435785f21a1400785a7024231a4ae98dd109720cdc66d8a9b1e560d5c72342f9801e04841bd84bd0c86169407880ff06fe190c07880ff097a0be41d143e1935209ea1d1c4bd0c861ab4686869d04f626a44d5893111fa27e437b80a51a8234641488d0886ff308c17cc69f05f10dee32185ab0b4a03c408d805f17a22f0c25e80a50d3a0c8c4794363897212ec6864323934209ea18ec6870932098a13ec69f134a226c4a98ac52a664dcc96c86bb0fb21e640df80ff04f90bee17d8d2e858b1324356917d1342094412780ff037e167499d879922f6186a140ca9723ee03fc1404127836e120a090ce2f001e318c090869d0b4a169c3428e271b9e34bc35684c5024e190c0298067058a1ad417dd56500fd0b166f88d2f19a2061c82995df036e382c2df95b280a721b43c08053250a1b6a093c82d2aca190c03f89bb1b8d04860c98e2f0d5e16942d38e2717da046c1f7859d0b361d5432192de801f003c4178dcf001e20bc717800f105a019c0078c63024220b416286310c3a01fc0938e26858b1a7c34284c5165a071c6688e0b2c5a112c6f841278b7e1a543e692111e420c7a007c2c5024e003c17d831d0076374a18ecc4309761a7c35e895d11fa1bdc6de869f0d7a25448be920d0896371217dc2c5001e12ec34f812706321af44a8895d22fa23f417d8f7d0dee41a4653844b19510c66343868519590bee34f8c3d180a1a14366400f824e003c68642c59b9e049e09386830d0a0b0c01d8e5285871a14108c68719c5049e093800f0422) (q (ReplayFast.packedGroup 6 0x305206fc48901bd06ee02b838908660e420bcc40f2ad2053e0c68183002d037e34f8685001e1af435d85a50c3a04746e340c98766125c43a408f92ba23f44a98873011e39b45b183151811023e5b48c0304de30ca03fc3b10651015e02b80df065a015c06f882d00fe1a14007943d094e116c6c38ba10b561a740a7405781be20b403f805f00ae0a442598699235e560caa4940b011d02064178da680af015c2d5869f01be20b403f805f0d0a003ca1e84a71b0e114422d81790b561a7c34281bb01021ae4a8b862d0f0a35ec0648dfc82f336541e88d5480af037c03f80690d3e037c416807f00be015c2d2837f0d5a223418484aa80af01fc02f80df1786003c41684a71b0e13342288057044a545c6a6962919221f2c3e18ab928ca108a02bd43d0d0a03e422d81bd00ae0a14b114033a87a116c01940df80fe037c0bc85ab174105e606f807f00be1a1434e86bd12ba23f45d082811a5e05e46844281801e01fc02f8ba10d0a1a7435e895710e2254c43984831a1212cc4198ebb1b0e33e206fc07f0d0a0e442d285ab2ba61324ab280df05010f460998db687231a1434f84890d790dfe34f85a50589087e063839c82f312f4382410ba2fa3ea49b9407f82f220b40858389001e087c196869f0966502c6a687cb105e01fa10fc17902160e244a8917d065a1a7c9068149105a545c6a687c30f9612cca0586990f02089400784d1299632442178ab882f3042c007817906fe0f441ea8685023a1ab410f83e10b4a169c69a81490c86007c34e879926760e44237819687c31f640eb437f82f20f543f4821f843e1a741bf43d587a2257447e81790216532c6848271892e09c21e8c17907a90f2e0d6819f05f7043c08a802882f3042c1c48685001e1a7c0bc83d10d761af42d28149241a071c260889d11ca0bec779846f08561f641e543d182f21a7c085895122fa48340a441798d3e1a1400781790d761af42d287e90797187408e8c6082f305e425d869f0216003c4a8895d22fa23f412886f701fe0f2c22a844b1b2a4c9c1d78d608797134411284af060a03bc27c41798d3e0e2434284890795042e1c4810b02f20cb64178d2e82f3003c0bc8291905e20b434f86851b4e334424f80dd1cda2234449889122fa231444388d9241a4dcc70581bf0fd211542258d691be209dc0c387b3080611e43db832d0f0a357440a8e350aa658843218e2682f320bc4168f7f082a1a7c0bc807f8d0a01fc35c85a71c4e1ab4321801f28be02d20bcc69f12a245f490692d91c1603fc4f5410b87120a440858d2f09261a7434286bb0d7a18742d28483097a13ba085c6850d3e05e425d83d10d761af4318837b02150f4625d869f12ba23f437b906907a206ea0bcc69f0d0a05e41e5c6bb05f718c417d41798d3e25444a9917d10e648340bc8cd108960f2a1e8c44b2b42125c64c429187120f441f08d2f191212f435686851fc21a741bf82911a310f861e883e1097a32241f4c95d11fa48b21f0c3d107ab0e2469743d187121a7c34284890d761af431885a505f612ec1bd847685f70bec713437b89320decad043cb92ba23f44a988730d0a41a40dc401f823a007a1c9c69f05250e26a8c800e86ff1a1401e86ba837725444a9917d10e648341a94121823a27aa085c5a508ed03c62d58bd0809724ec090400f8096375c025810b001e50f4342882d0d3a310c6ee862d01e2017c5e88d890b56028c35c80d71966254ca8b8d4d2c52246c49587850f6e36f42c5818b1f8903c6078894b1a1903c6621943d1bba18b434e943d1bba310c22d84511b7a58bc6e240c981ae0ec475d88530651012e273804a814716ac06a818906f208c433186611126224448f892d0b1617643c2850280db39b406e8f428097042c416800f0d3a131c025806d00be31c45fd8db3094e50f41d382ff1ca603c469d8227099e1abc18d8ce3093e06ec12180a30f0a0f642d2953b092203244a040f1a87a394c316805f1b661a74078832188a23852149c62d2c5d090e11083892ac501b6025810b0d3a20b40078c71287a394c316806d1b66114470a80f1129634ea078d43d1ca63df4b17889b1bf621ccb14901919c501b6a1e8e5312de114469d8e152c5e014e22d8dfa8097012c232800e8097003c085804b00be1a7441683d100a6133c18d80f9287a1144250806d01e230bc5bc8c572ba20f82078c0810b562f0c5d98be3171a58ac5ed4081810232546748cbb02662e32040c0810c5a029cb258d94810335ec70d8dfd2c5636da029c04b00be003c08584a7098e1a74416943d08a2014c32180f101022de461189af187503c6321805f07a2003c2d280f1087a47841c98e1c81031144a1e82432c5205240408ba1029f33e46a081331a310206040814e848750f40de824319123e946a04243829e18b47d283d51719053e5fe89af1b6d014e34e95d307961ae44a8895312ae45f4439887106a6014c6178b7918d20c8461d40539efa2e8467c8ebb1a11012e00784650d3a042c416800f287a012c321894b06fe16cc02981b708a23dec121814f0d6a0fa46448cf91a820a4c69143e9858a22341f48ce9197658bc31c43e99d2237f46f38d610527062414c9064848731dc6118c1518960b1444693d6829f06dc0a7862d048600f46bd8e1b294637f20a7c69d0d7244bc8358951029e0b1414c8d228097) (ReplayFast.packedGroup 6 0x1d41c791b4802700ec26c8013025e07d44a988731da6003c03286850b56075c3ee82f50c71004e00e803b002604c43428627150e254c439879f0fba112c1a941318026007401d800f026209c447d89311cc60502138c2711b7104c6098827108da3282098c8f510e633b47368db88027007401d800f05ea1a1416686270f3e1f745f186850c4e1e7c3ee84bd23ee1e6400981311a4626fc6e241318d0a189c3cf87dd150e257447e813108be3592166cbff299612f434e86850642187416688f311ea23ec8be89a110e624c441486bd02821e642d28e1f19da1f5c34a920d0d8235140bf811b274e17c2190ca8712ba23f416642f5889600720a0c68502810b362368cec82830f3c543401d80761a140a085ab03ea0e1c4ae88fd09e6365401d814103ea257447e84f30d0a16ac00784d9025e01940eb87dd1bce07d44ae88fd09e61a142d58aaf0f320b34a1d801d1ac10b360fa895d11fa13cc6de81f512ba23f41d684e2851f03342bd828e828300ec0078141059a2f6c34286270f3e1f7400982f51a320c8424b94cf1b150c8634282fd897a1a7413142f5a9960bd424c8cba85eb1a743428627097a098a166cdff028312f434e8685092a13cc0cb826311e623ec3cc862722fa24c45ff86bd0b4a05046a292d901fe16720a0c11b0b39015e24a83af04ee0c9c23c83fa8077003c01d805700ca2fb40fa895113422ab47058057001e0b3417a8140827f134c09f42f589a602ba166c685001e00ec02b80650c4e1a7435d895113422ab45f682cd0896382a166ccd1047637c2057c6992b0602bcaa440578076015c34c800f04ba189c2528833295a43da154c18b068507963ee94fa80af00ec02b41af925621cc31386850b7a062411895570af6175a02bc0570d0a07942d58b8d1fbe25444a989a110e62ab474881af17c5079602b81e50d3a189c34286b712a22684556895310e6114431c80d504623fb2149d43d1bf90796342869d0c4e1adc4a889a1155a2f8c5c6964b035f111c5ed4057801e2ffc17a82e107ed00ee01d800f0d3a015c0d781491c722ab43ee93eb0396269c6f8884f1cc63e0c71a41af80ae003ca6781418d0a34bc0098e3880af00ec4a5800f08a21a140a484c300ae189c09bc7dd11a1015e3428d4500ae570201dc1370076252c313869b0d0a1aec4a889a1155a533c7054137801e38e44a5803b801e1a74342803b002634bc34280130c4e1aec4a889a1155a348c34286270d76254c439801319123a442238d18807738e401d80571a8a1a14ae08e1e80771a7402b803a811f50f46ec4057a87a0f3a01dc6850d76254c4398447028100de08c92d302ed007eac192712a91004e26482fc801f015c63881e5001e04dc0478057097a00ec00f84970025007e02f8db280271a7407182630c5a394a007c00f00ae023c09b82cd002607bc34e801f092e07a468181af052627e46d6401f8d3a015c0478137001e07bc1668013097a00ec154862d0641004e25e844b002607a4071801e802712cc34c84d1044a16fc31d87cd119248041b4819f192256343cb84810ef20f2c1cf82ab006e004c07b8546803f1a740cb82630f32007c21343218d06098a166d4cb011d0aa67088e511a6d07a624b84951b21023e09b882f026e023c02b81e91712017c64f82cd001e0aa48e38c8285531a7c25d8ef3062a32fc47988fb0fd245f449886bf13f206fc1548cdc83d304dc4178057011e04dc007837b238e1a1c02f8b9d1a0612f4767408f811e07964178137826e015c717408f80ae003c1bf8119139e0c841bc84d525de06fc0f281e906ce0b34b0988fb12621a744fc808f19b90d9e65f8305077e02141ca8f97052e468c1b38cb686f30c8424c837f001e135408c92ef00ae1a741bc808f0d8e27e4729437f80ae338c19080571a760dee24c868706f60c245434321801e015c09b8cc90722349c26a8119139e4bbc0f281e90642023c1bf439199921a1c08e86ad072227ac70181c72b821b1430e83c58b4a371a1c8ccc90d0e367c1bf849f0b7e18ec4648bef02fe2332190c3bf06410e267488de886ff332434e8d9f09ea38a21bcc8770f32065a190ce0309861a741828877010a3e5c3cc91a3105237a456389a4861314b44ae42cd892e126464f429392a245f49068e14826f015c09b8c708377190c6e3415790661e0209bc00f238e003c266805702ae1a7409b81bb1a762fec1e0943d08b635d472980e31bf618b40c5813304ca16941628882826f015c34e8d3b026e394c24489f8843f169413e415780ae34ec0078057099a0f140ab81bb8d3a20b42508d3b1bf650f42288e53052638520abc69d00ae055c4a889f90a15055e8be920d0641049e4178c62814f1a745fe80a7171903e624b8495176d037e65291d706f236da02bc00f238e015a047c6af044e16fc31d86950f9a19fc79085ed2b6e1cbca194011a5de07940f48085139e089c25891b5069a00441664057811e015c611408f81be017c047882d00ae003c417843318762de463184a7287a035c6c3845b185e0ec41e680ff0d5a03e46a695170f96055c3cb40f9989631dc61d80f9024e305206fc08f105a015c007882f2952318a047c69f00ae1a140dd80df00be10cc35e808f00be13244b884b30d3246bc0ea8799043e2db2148c4970ab10a16617828188aa315a0decc3b1cda))))) (q (q (q (ReplayFast.packedGroup 6 0x16942d8858909fe31a2036c83506e500feade94b10e5a1e1441a87970ef21dec6388c3b007e310c17f80fb182a127c03683a7296a2de201fcc3b18e252c4ade872d0f2e1df43bc8703192220d42538691099a04cc5bc80d7015e06f4446889322fa21c435491c718464b6407f839b007e0e841e085a50b620534aea8c2e815f02bca394141a936084a099c8352951043605780fb81f651cc35495271e72168a057c225099a526427693751e36267c1cf4015802a30ec6318c71015e30540de888d10e623d408680a3188504368be84bd021a2a945bc410d897a52346119373037e2f1c1d78c2f0502542c6258ecb07b631ec2b1829518ed02be4188c3b18e21a44ab0951718ee1e14057952716f102be25e849701ae0ecc1dc8c690b5213fc2c4892311fa136a049c68d2a9900fe40c881b0e5a1e5c3bc843e802b005401f8c63185e310c25c83a92a1653a43e68c4b18ee125426d88f311ea45f443993d7182a53541788b791e22308a01fc01518c6310c25c950b29d21f3462587b718ee12540868c1529aa0bc45bc8c23075a110200ac4b10d220c14049803f18e2318c6178b79097a0ed4a85883103d64da4625881b092a1e1426d81f711e623d48be88731da6305400a8c2325b203fc05a80ae807f024ca8594e90f9a312c3db8c77021a30541dd83050a2a1a4441881350962206c1dc803f069646ba049c831077e12c4348881b0f0a024c40c87b729aa0c1460a950b2816312c63b8eeb07060f64283410da8c20a02071c40b2705037e3468f2a8167204476a842c815f51bc235403f8f461dbc153803f1399023618284d1054100ce1998bc88027004c019810d011a004c0078e571c2a189c34e84c30fba037c32e88d0811b112c0198013021a02340578133028212f4269862709661a746fd84f3092a23d447b88fb04c62304443893101c62634044920117f61e1409f80b308aa06ac6d989e309f603341944141802638ba099c0131c5e112c0098d3b136637ea086c82f1c5d023605780330896004c108814112a6257443988fd011a13cc6fd40af8026003c72b4053899e02ba019c10d099e014caa491af2b0650f46ab9629167a00cc938815104b1014e007801308a2395c2518e1519c6072c26187dd0472014a086c013001e114472b943d1a76385472980f789920bd206fcaad03960792061c30b005102361c48cc88027004c417808c8147125c25c8aaa811b004c416800f011a028c06f86990966353407b84310f02502c3db86851be238d40c585bd0bb20d0c49489330b56238444b8bed299e0c7c06140df821a028c04680130d0a003c6688e391b4e1a6c3138e6d112221cc44389530d7216ac5f686b10236189c06f847d095a09846f881bf030e0812086c4b10146004c0078cd11c72037e313869b044220b4342940b1c6a16f40c481af12a61ae408682310afe15dc16d40a7911a24d445740a3811a089c009882d099e129c051943f0eb2545c6a69549235e560c39695f50f2e09643be8491086a1032051c00f00260234099943d01ee1a144a580a30d36029c5c68ca50b56475c35c895710e255fc2328c94814f1a6c34280a70b561ae47e580de814f1a6c3428bc317fa12ac08680a6814703dc416868519da2ffc0518e5c8267003c009808d105a25bc17080f7287a119422d869b0d0a06e42d58219197632540998ce8843316ac34280a32c960a4a0dcc69b0d0a2e345ed8bfd2856592c086c88d05d22242075c4a52931030e31c8e911bcd02360078013011a0434075882d1a9a1edc25986990d0a030c1968d3d28160a6a061c013001e04344168d4d0f6e03dc34e8685018658a4a1e81b9044634f444d892b043216f4a7788ea84332274472889b10e637f418f845106a5030e4168d4d0f6e030cb14943d037334646a0945312522384228831f1a45043634c80f70d3a20b4218825d1a8a4db4a54845102fe378470f84c7021903ae0468699001e004c07b868501d606e42d5882d1a9a1edc34c8219065a34f420a829b8f02226c71a8df11256514a10cc82d1a9a1edc34c8e65174258a420a84c917b62ff40c58b14837320b46a687b701860cb4b1484151a320aa46a040eb9cca0972046c00f002603dc34e808d043203ac34281b9065a3224241943d111a22441748d40837320b43428223039234f444d889d10e6213c14d943d242206e4668429b92561a1414d8ce90b7a22bc47587dd0aea18e40c5844b19750a6e4398e6d035e36da10cc69d086235146dc8ced1cda22348be920d08a2387a046c00f002603dc34e882d09620864046832d1912502c2288d411a4616f40d781cb0fba24dc304408d801e004c07b808d043212c4416829b19a2502c69e8e35035e226a14dc00f002608642d280f7039212c441684c92816114414d8ce90c721f7476e429b9a7a22844d4889b09921a140d795bb1c3637f441587810f321b6a10cc0f70d3a10c46a28ced287a11442648e5d1c3e0624086c1c71bf103de313862d086250f472e408d8d3a1a1404680eb81d60cb4a1e8685191235040d7923a81d71a14061c1c91e8d023634e843108a21ae44a8917d1c3e2aec6a2408985360864086808d05ae022423f80eb01ee030ca6d42f58fba352a174c92d04422892166cf8905d109c66a687b7262201220a0c69b0f6904c67658d96807712fc278401d872a) (ReplayFast.packedGroup 6 0x112c00840679c76378c1d48d80808b34b46438d3f097a2a6a008c28d005a013c0338305077e01146f78e2d047a333c34680a313d638241ed80b10a7613543cc839524d2004471b40b1999e34b44bb8f7c8147333c07f81191a5a25dc96c40459c0200b411e804f00ce01141df830503f2028c113811909aa016c1ca801105de05da051ce2107b607e425880a3105a10547bf81b71b624ae40e2904d016200144108cef1a8e397caef85cd1dd5028e24a8e21097a39440514045809e0efc18284b113d613440878115027602348f4808500520a2c1a68045055a0a0c8d6875104563602033c0671c75058e2d983fe80cf3804027823d092a019c6e1802d03f212c40b181c1105a10547bf8e591bc638846a38e5f19de06dc6d8868d07b6046c75e822128c20b2c44687b711d2205c1ae835f06b6409c81292bb14f907066e1826b0059058e11e802d00ce370c0fc804f04e620b420a846b079207046f18223092a38841ed81c705e63df2051cd3904c2321a033c06704f2019c016804f097a08f47008d4704d6125441684151cbe134c67781c32afa06fc0b18e6080cf38ec264802d00ce39647008de319de1a3416583a90145019e02780ef13c605fc01684c903f239647008281105a10546a68e5f0f6e1a2458a80671cc10a0626486f7136623cc2398e6084f3533c6964273899209ae72c8e0119de09863468fe0805b0054233802c847b532c0274239813a02f210dc40d276107ee4c7846c83ef0c7c0e58623059907ce24d88d72a5a210a0e2cab303e2410a0e0c1b70381070e08d8258838336c4825404f8382013c22d8e3a8383013c1468e3a837705644d241ab8b4a059208fc6a10fba2ab47c1882d03ed045e82594772111042e2d981ba809f013c72c41038cfe171405a40dd897a137202bc16f031e005a027c4d9005a36ec0278cef097a015c710911f1b02037422f8e0081bb088424b818701b9015e6dd804f19de12f402b40a388aa360202bc455223e3602027cdbb092e136401681f90d3212cc0278d472a9246bcac1817f019a015c71080a3105a35343c0940b0f6e380493889e102ee03446f140a380ae38840278d4709b200b419b8e610fba4fac0e586a1155a38044d38e63109e3e0c72f4057809e533c6a3404f89661a646dd849709b200b40278e211ca23df4416889b1a9a1e04a0588d70f6e38040f98e5e809f136401684bb09661a641128dbb092e015c41695171a9a52f43c0940b19221edc7008e5f023e062c3be804f1bc6134496a83d9022e0e841d78f2d072d013e34c87811c02136401684b32816397c0c58d4d0f6e12ec3448b151cc2545c3e18c9102a61e14a5e86a5044608946dd810b014623d44958f270d5a013c33f8e4d0b7618bc14788ea80af112c02b407b85fe0294560832680af107c35284bb1b76125c70089b30dee065c1b18e6111e623d447c8799037e1fa48be88c111ae22f496c80ff00f64c5c2228d8107fa0a5c1d782d103f6015c16c840280f71a9424b819709761bdc47989a1158a1d148be92d906c607040e281bf11ea26cc730822316b6378ca20810307de38741ef8e5f1c9a1f7c0c5862f13223c7403d83e482c7188c1c54117a33e1162020c4b30d325484020410b874a36ea06dc211013a042a068c2ff074a236c46b88c511ea0cac0e180a4805b00b472c4037877e0c1401b40938152058a036c117005100b671d801501b6024c0168093299633bc24c868d096212f418283bf238e351c036882d082a3dfc72f92b901a238840d58e610472191c20a8e5f09620644a3080b10f6e2064a61820b0aa506ae0e787dd1d963b74a83889b1c0221cc3e790cb046500b6a658cef093236040978de3075200b46a3823d105a105472f94dd1c4253840d2811b042239840df80ed0d421f742de81ab0436393447386211272182211ed4cf29c2388410a8e60805b36041d4822116b612f4005882d082a397c016823988c23802118cfd70c8e1ab42218512843316cc15a4211929a069424381d303b202f404294f2812712f4108809319dd085625e8b5c842336046dd83af092e46bcaa49197019a05fc70083fd08ae388446183db0f0a0feca8b88d7105a3d4a0b1c3c90217069408d81d303b202140b140fb8d1a085206dc469002903464f5844b01fe3804aaa92d88127360488f8dba80db12646c084bd010e36ec07d8e2123aa3dbc0368e60810f0ebca6c406d91e6191c1ba810a805b1264036400b8752126435284bd09c2030447988f511f2024c568917d134222f406880db26e60944a998ac502de0184016879d0f360dac1b783ed0016215c42182eb0f560fd41f1827905a60b443af8086840b23246a140dd8d1a0374ad8889111b245c41ed83fb08f62f1a0fbd2111c6500de0bb802709aa04640e981d9006e079604280a90786058a0dcc5b3035f195c2b041ab8b6609ca0a6c30729e5043632283ea818f09a413588e8818b51ccade94b10e5a20d434884a716da32443cb80c5018e1de408640f581ea318a0a0c6ab292104ce348814081f73d444ea40c1897a223443980c11ea5035e25e8bae815f0f6c516406da65a4f5a01fc3a507b608f200acc7d002a00fc14f806d18e230540578c4281ab541c61140afa9621e1441a8691296a2de4057889b1e22050461140af81aa1a44439891b168a312c908929318ee)) (q (ReplayFast.packedGroup 6 0x3be0098c6281c7187c60740df8032004c22d8c6281972ab462640938026013e22d81268053189c30f8c768033013c6de80190196013c4178029062632ea014d4dd29c212646fd8dff1bce3aa40148d950126358206ec94d090e06944c994f30471032e02780b18026312a051c59f0bf653c2027c04f014311840098c42812b0ea464a408b875230ba041ce6d187101de1d28ca4809f006426c804f08c2019e0098126809f013c23094cb00ce01d60098c1480cf12642258013001e315c63d802908be30ba027c461009d018e31c8aad19d9013e417804f0f9e004c0078c15089628648d78785019a30ecaa88c7b0c72486445f404f845a12e426c80132ba203d407d8c70808b16ac63840439b6e00b4674403b8fba2ab4a4288ae80530ea410a4019803200ec0148019008611846de404388c2010c1b68cba808720bc1338dfa805300a400c803b88c22f6a014c019005200ec6de402d8d0e00b201dd19719661a1c6c4802d897a20bc76740298032118441784d9005200b40328d9519760294aa488fb034e24c41e98dfc805b00a419d8cba80531a1c8b98d9480372ab45ef40198026312c26c8c71001e10cc342806503ae1f742258c5680231a1c4ef400d897628aa001c0a1012a00a2000c04f0962004400d822700020c141df853b0232135402d8f1908760e541b880ed010a1d5c1528075085a08fc071866b2b49000600d894b009e532c008802d0162019c00092110f021a040018cef0312397a001ce3b097a33bc24c888f09b5000601680b1009e004400d844b00ce1f3ca65882d001a1a5419c80190002388440585f10b86000c041803b05623b9c03a8fd500c641140ff8f9c807707e4830912703fa0804841919b1f8d000e6b38c93008a35f2000c019009e004400d800d06724dc434a81eb0b9220b4058844b00ce1f3ca65824707e20c44097817f034206c401d804305ee020c40588090fea507c0459113207a44ac89687bb0f4e26144cd88690002000c0834019809e004400d800d06724dc434a87cf089600b40fc84b1067e006420e8485101617c4ad486730a21006602784b1005a07e4008801b089600349b8833f00321a5405881a105ee202c404807701170ac47738075011651e42d993fa81174e54339825a80ef013c00d94cb01620044225802d03f220b4006833902fe00ec9b887cf080e1fd492e842d044e0cd420881a109620cfc00c83450d2a022c2f080770302069203bc7f51012006c17b822700ee095c33f81650b221d6a03bc01b05ee013c03b814d0051022e40581a105ee4e543398a030302096a041c2991e7e37346ef804589320852021ce091986037c709403b9ace324c06f8d7280331a543e781b111921074509848510164adc902400d905a00b40fc80b1009e004400d844b00ce1f3ca6584b10106131c085803b001a0064a21851703d61e54335834f090e028a00cc04f002202c422587cf00ce00b4a65882d0106131c0858045053200ec1f880190826010c159875305623b9c03a8cf310160b1c2b28fd51c92188c7224043a256448c830880b10121fd48939129225a14fc3ed88488033013c25880110162006c22587cf00ce00b4a65882d0106131c0858045053200ec0068019083a122c40588090fea0d3406680431dce33cc2b28cd91c7e03ec7124043a22644ac8919061224e44a4896853f02a900660fc80fd036a0064158912b2246420c40587f50396449c45485cd1cb5003600680ed050e0ac41a6848b10121074021911a807700b4027801b299602c40fc8011089620b43e784b101de56dc33586810276043ca21880b101200eca6f8ee70aca06cc5a18cd91c8a38940c48f2a8077013c258802d03f2004400d94cb0f9e03bcadb866b0276043c19e80b1089620b40418045098e042c19894430d02104c76b82271dde202c13a866f0cda0a640338115037e0954065808b02a201e416888bb117a2684470893511f200ec23780dd023e38da0a8c1f9214612340a882011f55054656c8f2b19cd043e0a880fd083a12141f3810f1dad0546902848706aa054412d413b802203bcadb866b0cda00b4027801b03f2112c25880ed050e0d54243920510161fd43088a1281df013c00d80110f9e0cfc25880ef083a12144a640ef809e00b400d94cb03f203bc008804f067e00b4a6580b1089620b404184c702162024006804305623382085c10b1acd04560be82e281470d447c780ed0145043e92280848217324c54d8d7881df03f40d240a381fa4812041cdcd1962376c6e18a9a808b38246e1810e8037006c22d80108037013c008801b008a028c18283bf0106484425887d5257200b43e7878110da1e4c6a386810cd607e426480ef199e382471981c703121a946fc861d091a0d841c640ef99de388424c80ef02fe0e1411940ef838e126472f96070715020e07786991a9a468c21440458022028c00d823d105a117c6a3804f002200b404180451c1247541a48e36808b01147104083822a333c7048e331ace06248ea930b1c6e020c712811d02150456264810f008b1e44728401b8146004401680b10f9e006c6a68d4700ce13247108e3b19de12649ac84da803702c4033802d014620b411e801b1a5a321c69c8d21008a1a3424c8f2b042a05fc102401b80ce388471d86a50035043e6618a9b1c3102c622f80108147) (q (ReplayFast.packedGroup 6 0x1a7c01386bd0b4a33a430f8dc719d9053e5a584990d0e12ec34f83592b4223cc47a917d10e61afc1288233029e08d2004c0610b5e2494434887d0011071624c8308804f257447e85050136009a0ddc01b027a34640d98d4127ae21cc47a8d090a0a026c67c84551a4506ce00d8c8881a312f477c81911a8102de05b91330c3a006c09e8d2f0d3e1aec4a9887301a204dc6d081aba7ae363209bce6d036a38a40c88de881a3334405bc61d01a244cc34f80df0c3a44cc35d895310e604f403180b71b2903ce0528d0c81bf12ec34f81ca81a31874047c01b07463222031c13d1975009e25d802708a618e2013c19d1915006e233801b00c6009c032863d0b7e1abc0ee861280c7006ca8980630d62471c8c98019011e088411d8db31bae071470a408fa38e006435891930c72074c2338cd080c71ac401391c7232600645c6822117862f440e28be2804f115c0138d9d004e018c00d8457011e0276a1e8e0a811f115c8e38dc51d523852031c4570c71009e00d80d1004e018ca1e94e11b45018e031809d1b71018e00d80f329c23282013c0d10d3a06cc261801b0ca2018c1108027238e023c0ac89a5104e1f649db943d1c71023e2e494e1011e372a013c6870442130c34e809d007e519c5d786c7019a375435e8119004e06aa031c0d1003603cc031943d29c23332031c0d1083e006c07991c701be029447989a129c2018a06fc0f329c232ba068c0d106b2006455689ab11fa037c282894b1b4d037e00d80f301a212fc1ac801907b62ab44d294410442126c0e6894b19a1034655689ab11fa06cc28291c701bd02de7368dfa80ab125410a403189aa089caa48699016e12cc5b6830b0062124200dc01b2a920664ac1820b0175010e17f83a5092a034405289e111ea1edc46087831431006e09b81d700362fcc8e380550d3a010c6d08dc92ae655bcab884c7111a169430e832280ab075c8e3801900362fcc110813700aa2f2c5df8be9007e115c5ef401b83ae04dc00d91c70376119c00c849d0d0e37246d084c705fe090c1ed84571c0906ee8e3801903ae088409b805517962ffc0dd8bbe8037075c09b805509b201940ec8019003600b40e984571b35006e0ec801903ae088409b805517962efc22b801a83b3075c09b813d03b200b46c981d303b6366a0ecc13700aa04f45eb81d303b62f7a0ebcce9026f015434181370d3a06cc9eb888d10e626844a983d316a21af430e85a5238e10945f981dd04f6185c3f48540826f4bac0eb813717e6334209bc1d7238e01542338683197a01942a0861f026d075e34e91c7003212f424a84d900aa2e3464b84e111e626840eb80650d06072c905861d0b4a09ea0ebc6830d36187c0e5c49504c5070e5568cbc80ab533c0e591c700aa252ca7081c2813b1a74abb84b5090a0774abc86871e560c740bf861d2a82027410e41c3844200640e18e171b6a376401f8e30838708840e181d31b3637047548e1083a72ab48bb85048397471c00c8055299e33040e594e119c9072e55689ab11fa14140e940558d06471c00c81cb27ae127443988f52c26015204ec09d05ed072e4a591c729c2533c0e58cec8387471ca678dc91c0a070c8f141d39296332a0e6c3a5042901564a5813d039a074c8e3894d29c2533c25a8e2b1b46372c02a8e0683a700647a78dec839b088434d861f0b7a06cc0c894cf034a06fc01d8e031b2e08dc446889110e623bc49689530aea1ada0e5c1b3034a06fc0e588f30076326c24d8cd10f9232ca0e5c5f91342018a0ddd2eb00372f7c0dd801a838b05648f141c39b420564702407780ee32ca0d9d1c70031040e35681030739067699383af192906063828ba082ef12ec24b869f04c505ae6a0861f1a89056e4a9961b00ad041e343826f0976041c13482ea818733340618cc6827b11840274131843e38e207ec1311b45030e2d98dc6817b4dcc00b92d881530ed41d98c8a8127073c1b1402782ee07640e985450cea009c08c84d5013a02a405e815b0185013e009804f0896004c0d981bd02fa308a045c0930896004c02281b301fa116c170869b0386398c09e81810d7a187c4a8917d011606740b58c188387011434d81c118461af40d0895081fb116c03381b3001e004c07e844b02a205248ea8c2281fb004c0d9845b037a308c63880fd18c630ec60a888d097645f40438ecb185e112462b417da3aa315a041c00f02fa020c60841c18d0e1a1460641bd8026003c63d40c381863e5a0dac49f0d0e08ca022c433008a2dd20d9c3f1238e002e22d800a8303060460f41b1a3aa3132005c013024e002a045cc1b1d963132005c01901420554009808b18c6308c1118a05182a09bc63891d500160a12045c6991ed6398c61184c518c631dc34183d30c3e0cbc4ae81cf11fa0524224808b09c506868be819d9d96315a0c0d1d518a105f60098c6c82cb13140a54155827611840a8c01318f504ee230800e823f004c62f41118b7e1ab42d980ab0ac214240ce85710222166a050c0a11b7903c61a3888c806703c401941158c562a1a02bc68709761a7c4a8895322fa21cc02b410f8c02378202bc6bf04a21b0402b954c820f1a7c8be86bf04a2519c79581cd006a005a001c00302cd037e4a58dce8033041c06f801908ce37c2085c5ab1bf5041e06f80b081fb06f463840fb955a382a06fc46101bd) (ReplayFast.packedGroup 6 0x7a46d68daf0d06187c13140918d3a00fc00d8d0301362e442d5813d19f61a1404886bc8137002400d803f1a06026c683801b2a2655248d78d0502fe0334072821700460364680409b803604f467d95131a0a0f4c048c95d11fa141422b8cfc80c702440dc403f81ae03c4031803f001204f40648bdb0c8e032434284bb0d3e026c47988fb22fa24c435f82510d7a06fc07f83c68137026c2828bb308aa0522078c06301ae006c25e818111f624c40fa8ba081c3169c29940638012035c01f80e10d0a125c25d869f2a9246bc10b80e5025e17e40fc813d08ae03641b195a111e623d447d89310d7a169c6fb917d04a221cc111835302b2018a070c0092a9246bc10b803f01ca544c06b801b027a0382011c6850b4e13fc31580f112a61adc3318661004503c648d892b0cc90386aa4817f0d0a125c2348457097a036426f88f511f6235c49880e101e2169caae40f19a3a33d41ed953881c3345c08a8d1281b355240cc958309ee13a427e40d7807e035c32384972b420d5c47940d7803634ea063c4b709b900fe063801b001204bc032803f097a1c1447d893103ea34ea063c0d9018e019434e849701c22fe406b806117f9035e5fc80d681c3006c09e8b9503a6115c5cb40c7818e0366a89800880c312ec11183d30b7a187c4a888ef029611c48fb879f065e15ac2b680610e8a0422063c0c700121a7415b9549235e085c048802d086e395c72e80d90d7a132c2d281af1c9503664ae88fd013611a46bf402da3aa00b206bc0d707a6394a06bc951029e05da063c01b0a021a74148816b0d75030e09e80f90ab102a622b8d8a808f12ec27083a1076a011c6aa80e11b3900fe18a88f322fa3b2c016c4570291002601f802d001203fc00d80c7023a34bc34f8dcf098a094444d8873018501de342815e807f3344016c03f005a1a7c03b8008807f006c684803f005a1a1c00d84bd1d9e2e8201fc02d001200fc34f807781fe12ec128917d11e641a201fc01b1a12006c004802d023a03cc47a88731cda34ea016c00901fe04f401681b30d3e12ec128917d11e600fc5bf8c99092a14142708c9b0742325c07080a8807f125cad0402d83661a7c00480ff097609448be88f3027a32ec24a84e1023a01da004c01b001200b401f80c79b4e34bc34f8bed032655ba060c9a51136254c08386ba817b3b2c047c4571c1500fe668802d811e00fc00d802d04de342201fc0bd011e00245e1813d17b600fc06083af1766114c5f140c189761a7c24c868704424a3c77c84e1018204c205ec01b00122e82047c01b011e32246528497076621d467140a58c020192047c0091719009ea9595e306ca2aba004c009004e023c34f80a519a2369c6e78e2f0d0e1314736888d10e645f44d08953049e1aec35e861d0b4e389c08882dd1c710296047869f004e00240528687017a18746d38e2f1cda2234439917d1342254c35e85a71c4e04440838e388187369c7368e2e817b0294343808f0d3e1aec4a9887312a245f41ac8027025e04f49b992d9017a2a740bc8d8c817b25448be937312a621cc343849f036a56c406c816f22fa088c26480c7017902960138cd0811f006c69780278012023c0618027014a035c343869f0c3a36cc0828db902220d1c0bd8daa81af002404780c3004e029409e861d01ae375c736888d22fa26841a386bf021e3c0206bcea9018237ea052ccb3194a0294479917d0d7e268430e83471e02180467640278186023c0048027020a187409b835901ae115c70a8e1f01e20d4a09bc6870d3e04f46fd81c51bfe1af42d381111bed041634f8499026d009e061869f011e1874004813d194a32ec67180270d0a1af42d38cdb022233b424b84bb0d3e475431c8455033a23cc4d0810506c504de1b1860103f504c647988f5031a060c8be88730d7e0944aa6961b002d04163008f008187006c09e8d191a12322469d8e6d10e623d404d850519f2114c691408f8586030c04740df8c7a0442061c69f0d76037c09e81c5197502de1628dec8013002471a8009016e030c315861f1c72058c71340c38012077c00d813d1a5e1a7c35d895310e604dc66840b7801202dc00d81051c6a077c09e861f018604dc43989531a5e1a7c09886bc8187187c31580c318fd04de09b81aa829f45f44d0810785ba4dca082c3590012077c097801b027a0414083869f0d7625444a9917d10e6053c6f58b0d1b42103cab480d9030602f20a7c00903be04f400d81070d3e1aec4a9887312a245f40828359025e4f5c6c68ad5036a56c40c2818f0179041e694824d10e61a744a98b50820b002466840cf8d0e064479540c1807e126434384bb0d3e088c05283a5018223cc77c823522fa2684063818d0306033c35f8251104e18040828409263900fe111803f01af1264282810711e5018e4d08061044620a4413874501ae23a403182eb07be220206bc30106060422031c22305d623a41ee81d0801306ec34f80b72266018c0e580091b6636dc9eb888d10e645f44a986bf07a6132c0df8db907d636aa004c0b7037644cc03181cb025e00247298ea9029e3772004c4bb00c644cc0e581911df20e949eb887311ea141434f89530d7a22348be86bf03f204bc35d862b07a6094406b8008839704f46ca869f027a071435d86bd0b4a37ec6fe8e6d0c3e21cc13e8dfe80c73294899806301be)))) (q (q (ReplayFast.packedGroup 6 0x30e40218c52806b005ca8480ef0112004c62180f500aa315a00ec30513d60072013c00b0032305a00bc467001200d41df811d008e009c00b80370d3e02543438121007602ac32b85b302ce033407680b7007e1aec23080b2816f123c77040b38d3e1a1c4a8895310e6103c6f291d5016d027671a81951be1009e00480350242009c2e48017006e02748ea80e4807f38d430f8e38806b00fc00b80370d3e02543438457006a1aec059888d1c6a0f4c9eb81551be102ce239814f1c7100d64a889a108e600d201fc03b007e0022036d1d51c0500fe2d98657015612c4900879301ae06a40cd806d0b3a2eec2b3403b806e132400b869f012a1a1c00484b100c21af44b8803b12a21e6432386ad17de45f401f866d0b8a04d42168a5080c338bc2d38e268077005c01b869f012a1a1c35e89511342115c01ac0fb1c71009e00b80370012091471c91d5011d005e01b8017004e00241df80350012048404a84990d0e00ec08e8359012a126434f8687025e018432380b3078a1af2059c4bb093208840ad406180c238548ea8e5680c31a7c0308e4b0ab2038201dc69f1ca6391c2ac8340804f005c01b8009077e009c01ac5b30075009e00483bf0165005e01b84bb012a126434f8687002e00d40648657004e0e849478ef909c223cc47a917d10e61afc128954d037e03fc1f5814f019e15dc72b40cf829e555c2e58e5c8193126434380c9019e05940aa861f0c4a391a067c4990d0e03240b280cf0b4e18ac72940cf9c8e033c6fb40c98142033c6ee4035802e169425d809509321a7c32887cd0d2a00d41d08ef909c205fc47985f122fa256499d4035802e009e2d2803a802f0254097869f0d0e1af44a988730d82553401a895122fa1afc0b7952b0932009c5658016807712ec04a84990d3e1a1ca8f955f28cd00de01b8d2f01920e8404a8499001200dc25e84e111f624c477c817f00761694079865701ae034406e8155027605ac50b40d78f9a1a542f985f10a12170c036933a8077025406483a11e1d00de00480c90742025401b94cf034a0364a7081bf0b4a035c06d8e391c1600ec71a40dba9c2025406483a100120f241df8037299e25340d280d90b4a035c0b085b32a4a11f43289201082a202419f8d691c4e38e43128d0a81af12743438b2e819303e408e821901ce002406d8d2701f21a7469280d71a52132c4a889a10242346cad684c3019234aa06bc00901f202ce08e8651060a12c43e684150d2a48041f980d701661e8c7eb40e781f2039c34e80f901e20254343800901b603cc35e812108c234644ae88fd12a621cc9eb85051a3d03c634e800901f2036c07880e7812a1a1c05580e7001103c604a8009060a1a1c07986bd12a621cc360817f01e103e607c800901b634ba07cc69d0012036c07c80fd020a16cc32b80950d0e1aec08380dd027605aa083c4bd1a8205ac27793d6820b025434380f32aba03f625e80950932257447e84e112a621cc0048d0d1a820ea49eb8cf908ba037207cc095093200243e68695097a03e47b085b301561944343954d0d8203340bf81672c0a17c428485c300d903e600480db097a0254343869d07d21af4079cd3b0b4e34d2078c4b10f9a0fccb0240e7877e16cc08e8167097a0a72072ce3501be38e206ec0371a31036610880ed01b9006e34e86870035035e34a820f0be102fe24a83a9245d01b6023806c812b119c00494cb19a2036464480d70572002425d869f092a0394659802702ca169430e8095017e33b204ac49502ca12ec34f8093029e18e447984e108aa0252072c69f092a156435d86bd0c3a169408e81210c72371c0498cec81b3035ca6794e10c72074c67640d788c232ea064c11d00120efc4138a430fb21e6474b839904620a940f2407b874a01ea063c00f023d030e24a80c6808b011400a40a980260702046c2290119016e113805a813720cc099400b87e2002a023c0e70299004e0fc8012807f1f941294037806e0062011c5710739006ea0e8a3c8013119c01f801b001233fc34f8d9f0d0a008c5dc85ab0d7a25448be86b3099225c4467937325b2115c3cc87d9037e03fc06480fc801304f400d803f008e008c0048d2f0d3a12cc34c868517da16ac35e895112a6235c0548785103a37c404d87b709360f6c18b82ea8153006c01f800900461a74023868501520194a888d2f17da16ac35e8953123625444d0917d0b1615a496c82892a6502a601f801b1a5e475404dc03f011d008e02380092a9246bc10b817f2a260adc066803f1c6a018c0118e268123126c13b8c12808f38bc01fc0d70152026c048869f007e030c4ae88fd0a0a011a061c6850d7a16ac5e1404792ba23f405484950136024401f80470185035e01f8db28153026c04884bb0d3e00fc09e86b31b222edc34285ab2a561af407f895122fa268435f8a431e0206fc3cc87d901520194064c6471c3a16e418740a981221a7c09e803f1b221a1404d8bb70b561af44a8917d0d7e073c054409b8012024434f803f027a544caa491af02fe085c06680e50136115c06c80d70d0a03c424a95a111f624c406486bc81e304f46c980231b1d035e0f48dad1b3236a4341862b2bc9026e00491af2a92085ca8982b700c6026a064c5a71b55026e004803f013646bc066954902fe544c6db80231b55026e0049513027a024425d869f007e) (q (ReplayFast.packedGroup 6 0x640058c15010f08ec638407780ee00444a58b790103119c03bc08f00ee023c028812f0016002417080110032025404381d311f624c40fa8080812b004400c80918016334411d8e2e811f023c005800300d1023e005801700120b84008801917da074c22b8be280a30044029801100a2017c03bc12f0d3a004400c8c63008a01dc045c68518e101460108011001601440344077801612e410440118042004203ac69f00160302008c0750082004468684c71a8a34ec342800b00ee00d446787dd08ae348a043c49504fd01de5d08075827a01d403b8dd701420104005823b010e097465740878026310c00581f512a2053c050808b08ce021a045c00b0d0a022624a82fc810f002c8ea84571b7d01de0208101001601dc0098e951cae31c43ee808188ae385203acbd100d201d403fc46717d901d65fd800b00822ffc34291d517b612540b2814f11e602fc5f18455176501a60098b7880cf18e45f18e0b1da63852031c00b0c72348c5f1826f1c1501861d98d0880bf002c028c36d0011012e6598ed31bad0126655849d1789011e65e8b451c05010e5bc83b318750106005800f00be002201ec00b001230ccab88c08804f01445f440218006002e4178027001600846f884610115009e22d846701620086417882d0042002c020808100be10c434d803d082a011c30f8193008609c4013404380964f5a020c02100ce11a4010804307e20c44020803d00160f5c417837d1ad1011e010882f1c69010e010802700860644234803d062200841f8800b07ae20bc6b482770762045a021c4690042009c01e957311262314069882d105e38d46b48d5d0f0a01fa01ec021001601a2010c0130042011c233800b00ea30ec341805f1aae31ec34e80450022187c35c895108a20682010c4650016119c02380430492008424d882d1a9a1edca1e804919f200f46a0827700fa062c1038889080501260218047287a01246bd839308a20522024c043105a011c6a687b7045a114431c8abb271e0242021c46508ce30bc03a8683004220b402395170f0a35343db800b001e011463d869d0c3e012435c817f12a6278c46080cd00fd0086031846700c250f4021818b0d0620b40238d4d0f6e002c01088dd1242514c5ff831b17420e4c042c45117c5011e23280470026119c0058c150d0e01d49eb887312a630ec170869d0c3e011435c4075a87a119c63b40478026011a026c4a70099011e24d8075287a119c4168c1501a655cc4498891118a236461783b1008e064463b407588ce004c030406388ca002c5d9406180162de2026c3f1062209dc9fb9046808f09dc03f83250f0a11e420095c48087002c5fe40378d2e308201ac5ab1a75007624a83b509b5002e005801d001d002e005801d02a1008624d827708050076233882f003a019c2308df0803b019c0108647105a00740138035082a38d4a70832d0d3a4f5c446917d006e026201fc66d206500de0df81e1049e130470540358042191c41680350d2a1f346ae85bf01be51f201ac0371c5e0074013808100423d3c34e832d023a39b4446917d07e24dcc0df810d00c200d201bc081003a38bc010864707e220b46688037065a1324736888d22fa1a7412880ff02c6018401a86950f9a51fc6ae4037a9c2008200ec021105a089434c8d4d2a2e560caa4816d0f961f0c0a9819908ae007417d81028043002c218401d844a00842598d4d2a2e46bcaa484d70435002e416800b2952019c00e8461105e37c200ec82f105a002c01b8415238e0cb4040801d004e38bc736888d22fa02f201bc01d004e00dc196882f1c6a541c0474037a38e002a01ac09d1c4d009e4178cd0801700d40058027006e028400c845118960a4c68c8de7098e0bd201bc02708a2009ca1e8013003a00d401b802718ae31dc4a580d4806f18e460a81f719d100d62338027905e03bc417808f003a33441108dcf105a12fc0138d2f1d96073c44d889d109e1f744578e35242210546f894931b4d009e00e8cd1105a00643ee894d034a11f40df940b1c6a029c9eb401d905a009c34c95170f0a0074a6591b926da004c066817f006a11942288c57001602c461d8c2f2a8a310a01ac467003b019c4168d4d0f6e12cca8991af2a9201340bf821700c620bc00e4027905e20b4a8b8d4d0f6e12cc34c801301d6049c12091af2a922a2c0bf821700c6007603080491c69000e0018013002e06f40be8451002e004c6318017002631c400b804f0026312c00b800f002631ec24a86850006007424a89d5000500760a782fc8007005c0098c231296005c0098c23238e005c0098027000600d401b4003802e004c0018c228023004c6114003802e013c00980031896005c0098c63002e003c0098c7b002e004403a801318e2005c0098c3b097a074c043828480230efc26a8119044e005c007801d0dcd000e0098017004e318c00b80130006004407a8c428007005c0098c6300060e84008c0170026125460a822101521a740de8025097a046c35885a509c2004447989a11e0200fc41440038026005c0de8c63002e02a434d8013002e074c0218c710b4a011c08d85a718ae000c6344043892a1b0a01fc7990145000e269825903ce078c04280028077074c6034037802e002c00795490832046c91e81a4806b005ca8480ef0112003c00991af2a9203340bf8035187e) (ReplayFast.packedGroup 6 0x1874103400b800600b470086932936000c016800b189638043498dff039212cca058dfd0c4612cc00f82a320ed002e0018e010d2600a46ff800b0062531a014c0031c021a9c17380288063000c7008837005100be00188371c0100b600188311c0100a6014801b17b500a6001929d1c01009e418948a804b000c20b4019825e0062011c6931d81000600180008043000ca7b80008037006c005825d0c8e1a642d680088037002c12e864705ca0064001800b04ba0754abc84bd09661a64117801b105a23cc5b689a100461e64a998d468037000c117882d0e0a36ea00cc00b04ba1484005825d0036101409180188037002c12e85210016097416a801b0c8e01c48d7401b8016097420283810033123c924400ba32e002ca6888310017000c70084670012002c22b801b0062000c00b822f105a006403080551a41006600180188037000c005802f1a8e000c00484570033005c117882d092a1a840498e20802f000c600400baa02002c8cb801380063802005c00b0bf2004c8d784b30d323c6cabd93752a920664ac191e70175004e1b6800a8023192ca5b400b80165404007c0031bc5002ea8080030016351c00186a1092a3004001822f105a39e2005c00b2976002c00183f10519002ea8080099c76000e09e800b0006003c05880190022005c34d800b0d0e004c007810b0d7a25444d08009155a379a008c00f17b5002600580090022006c0ed8026803712c400884d113420c140058ac500864bf2009c00f002637f4007862d0c3e005c62540138026006c0078c4a80370064343800b0d3a1aec0088009060a009426683bd0036002c0088017001e471c4a889a1155a0082012c00f00321a1c005869d0d7625444d08017155a379c00881db001e002c013802517ae09bc6f54027801e3462012c00f00220d64005802504de270402b4025801e37c200cc00f003232ea007c00b0006009c4198011094e361c012802d287a00cc00c81b7001e00a417086b30ba631ec0c3862d009a36d2019c027287a00b401280190066189c071403380260104608402d805a009e0058003006a009c0128033009e00cc005862703a6315a019c00b002e074c01980370476385201bc00b03a62f8a01ac027004a00dc06380110016189c8e38034806f009401380370022005c8e3800b007608ec036804a80772f748ea8b98806f00645c2803b1812189c01b403b8032002c00b81c3135224c40fa8cc8804f002c001802708ae00ec343800b097a3f8424e869d008a1b0a01dc457004a031c3138c62804f002c0018026806f003c6664027804e005c0274027804a00643138457182900960058003004a50f4013869d0032002c02480370d0e1aec4a8895312ba268443988fd285600ecab8823b008e00f42828c30808f002c1708aad189d00ee5b8850516dd00de0138049008e00dc31c803b009f003c032403b80164fac34e80190016301c0e9803c806f0b8402780190016004c01d8036809f00640098b628093002c00b8049009e285c11d895113422ab470a404f8092005c0058019061a196c4a88953134221cc55680668093002c00b869d0032561435d895113422ab45c183a317b9009e012943d08ae002c0098027010e01a2013c019002602a40138c08808f0064ac280271709010e3ec82ad0f9a016490040338016074c31c4027892a002c17e4025803244cc0058089003244cc005869d0d76254c43980250026006400b82e10105009600c913300161a7435d895310e625444d08013155a0094013802d180e2dbc11d8c4e805b129c00884cd001600241de9444804f011c013402588a20064899800b0d3a1aec4a988730122009a00cc013003100862288d0e80330084097804104ba012400c804f00160114012802d0d0a311c0e98c4e805b12f400588cf0fba315a012c019004204bc0228049009e00b40218c4b01160092016c02d0032008409780450082097402484bd009e004400580510086312c24a802509c21a140198c1c80a346bc268808d059e50b415587cd25da3e2c6114049804204bc020825d0032002c6388c6303ea25444d08aad08a2315a01bc00b0196012462d40358362306a016c13900210066010802d0032014401b84bd0022002c004802f006a017c3428501137a345202fc011001600240178017119e1f742308d0e80a300dc26c80170022002c004802f025e074c00c80628097002c69395ad009347d40fa40378022002c004802f009200d400c803680931a142808a891a4d00de00b869b0022002c004802f0d7a25444d084672b5900ce00588f311f6053c5d2401980320042016c017001600b200cc699001600240f58018804300845bc801100160024019802f002e1a640f58461172a475400c8bd280670fc4008800b001212bc00b869908ce07ac03f81d300661f340d380370ca21f9c900960501d24a543c98475068a4d1c2e185c100de14d40d18469055e115c9128ba68067002c0048017002200bc0e9803300322e5a019c017001600240088bf900ea21cc0e980670033048c34c8305095e0894268808d23d246d40d180b5055604a40b840178016002400b82e08023004c0288c4308ce017c03b8051063204bc34e80510022006400580330d7a254c439804b009101de028800b00062f4202fc0510022017c62140518026020403b80510022))) (q (ReplayFast.packedGroup 6 0x2425e802508ae010c000800d00ba01643fa844b08aa004401b8495003a01f447b8887001600c40c3957d000a3c7405282028017009401a84510002003402c87ff143212cc0048457008612f422a80370896004400e88f7110e01f424a880b0fea0174012822700ca1a840228197005e1e645b3800b00560c143f3808d012e51ba015c009001a00dc1da83d700be44647e0908100564f42005c001001a114400484570086115401b84bd0896004400e88f7110e0194022802f00ba01643ff8a190f0a0094007813f00a2002a012c04f00961a942288009025e016402e802508ae0044021849513660d8c03281bf058d014602f807a809307c40ae8d33208501160c5862304c900ee34982c916d900d601a9549007500d601d8051007e00d4022805910161fd4454942c808b00ec31d86af035a067c04f869702262daa01dc05100c600ec03f80488077014402c882d006a000c01d957d008a04ac02a800900ae0984018405580c60142022c03100a2016401d86af006a20b40019183096a0984038403baafa014402c882d106600fc01d8051238e011402b8f3080a3000403b404f80020032023c00100b900fe0008025001900d60ee92490fea191c0ee8035007e52fa01ad5790fea1f642348f4f08c2115ca708bf301fe0164027804700a2015401a83a9084223cc02e80c281030fe400840758b6a0002019c69102ad005e019950b00fe38bc25380330d22004400b800308a2009c03a8e151cae07dc729407f80fe395c0308ce3002e000c01980831a76542cab080110046394a03fc03300c2338c349802680c300cc80f807f097a395c00b800301020034019950b002202146d980d307660182042c0332a16004400b8003082a53a472987b70c463f6a040c081002e000c01980851a7618fc3248e571ca6008c03640858102187400b80030066020c6718499034a06fc1c586491ca5020e178803281034b94019407f906200ca030c4990419005ea738032801b005c0068ba100c20bc45c64061802e00345d0807f0bf2084c5f6806117fa1a2c25e85bd2a160ddc0088b7903ee188c1658be31aee1edca74808480ff01dc5ff40759062502a030c0171062018400b8691001a58245d040618c92005a006c0171062005c3488075001a2f8c0578060801b003422b8b78801b005c3488027010e2f8c03a83db010201fc5f684bb092a088c5ff9139001a020c44d84b103e62f0a043c07500fe2fb424a807717fe003404184b1010b1154af3408380fe2fb403a89b3004620b4a058bfc80ff01dc5ff8075287a01fa040c17f030e55245c6407f97fa07dc0424077a03e005a03ac0112a16005a038c83110660022033cbf71ba20eb471340418d221b4a013c8312935002e00594e50081008e3118066801736e4020861d0caa192461d8db7004e002c6844015906e549a005c015194a0104038817f0316008c005407180e2106c6d3407188a203dc6ce4015808208b400a806c804f010401382f11949009e020802700db542c00840278082195461d822d002b329400a80411a12009c03684c900e236e4add868d1b6501c634785ac80db329402080151a12009c0c383f103f206dc6db905327ae188c4468db922fa01b47be8d9c80db4dcc0df9302804f127430e863f0c9236e46db81c90715005602080150c3a3294013948d1b661a34038806d1b6e36e4317957d1b563ddc2db85411b4e1b644168fe080e31aac0c3948b028220b47958da6804f1aac0138071002a187403682df00c901c635580150c3a54da036c6231b6d0056652801500da010404d86910c921aac0c3849d07e207e44068805054601bc82a803908fa11aca919205208e06fc21c838b20920b046a8406f8d5620c434886d70c7e1154151847d04be164c288406d802a0fc40fc81b70c92010200acca5030e0fc40fc9053036e00540204069838e092a033c18b0835018e419805880c3526c5ff405d905a016400b40139f5a04bc84e822b057e42249f293e3025a354a008c01300223464010809b1be100860088d19002600841bb8c4a804300846fe80130d22004468c86ab05e220c4a4d8cbb0daa37fc30e86530b7a37dc15e84ff1bf5008600980111a32005635580268023004c41880130022407c6ff4011802237c400a91391d96312c22b8de6802b00446f8801517b6002c65d889b10e63b4c6fd4015802237c425d800b1976004c0108c4b002a37fc4d6889b10e64b8c02e8dfc802b312c65d80130c6e37f40db81890c7e004c36c90530b6e18bc6fb401180260044a5a8bda8007000c00a405f80060ff202cc003045d015e0018dc280ab000c5f0405180062f3a027c00317d501360018e608097000c6a34049800638b2023c00317b101160018dee8087000c63e4041800636ea01ec00319b100ee0018cb8806f000c6c0403580062ec2019c0031cb100c60018cee805f000c72f402d80063882014c00317e900460018e010052312c017868f005a0042017c031005e36f2018c0311bfe00a46258f110202227c44e88cb11ca118c2278d611bce0a641d581cf0fba0492017c029189637f40058cbb006237fc017868b292e3654ab1888d22fa3b2c2278de68063000c70080290c82312a014c00b197650f46fe8189005222348be8f7d08a2379a014d25f1bf5007ea399495019a05fc0a385a50db2) (q (ReplayFast.packedGroup 5 0x20340038001100a004e7648018800f000c00a800b01721154003400f88324c1a004c01300110036009800d001d00260208008803300e400440178c92002200ac63f0011004e3548008802320c4004400f8daa0022006c6910011002e32a80088007194c004400180023ebc7db80031f61000600090c700164352000c00d2182150c000400d8a6e0002005c52b0001000e2948001801a000404d80010026004400a8003106a1a44a1e81b708a2526c0244003802a004c62280130022002c00193d7287a319a001c0010006003c04d80151a25003e001888d22fa004c00a8c45001e4dca00ac0330001000e2288e0f00020044005889111b2004c001826d02e9004ea62800880230044006c00d1c4d00460088053001212943498d3517ee005400983111e363e4c6e884cd295d004e0048dab00260a7c6e84013801251cc6d580e9002a00445fb80531a6a5254252800d1e22040444f889d10e2221c00982bb089a00647078c69038e005c41b801e802f040400b8f11114226a41ac8693044a01e40a1801b1a9240a40b981f103da46dc81880ad205a0edc2c895330c1a553a00dd26f007601cc83a907320de165c1db9078802f40bc01d90708027014c69a801117ee0024788889f10e204041ac801528e603346b883ab205e0514937806b00fa01cc634954b002500560088bf700a634d40049473019a1a4c1d080151b560ef46e88101079a16942759292802b002400883110189004600a8008800300040318028801b002400694e700050036006806d002e0044723901f1a6a008c725401780da00344188691097a353417887b71a6a01fc723868903162c540138e4a8023004404d8e26802320c472394b30016018434483770006542c010809b097a0b2c8d2806729d23ba402d400f838e1144707400b807a1a44a858831196a00340078b870016320435581690daa302c0db880500de00e4a748c8f2a4602e403e8fba801700f4348800d106252e4005400f938e00f2006c8310f9a19246ae82f928f2571a005cc0b007a1a440138cd72a1632d466a800b0046331a005c03d2a1606dc6058691004e114410980488013007400880170086002c0168025001e006c0068009008e4fac0f7804c8013012c0088009092a005c021800b005a011c728401b8022002424a800b005a005c0218059105a006c728804a8037005c021800b005a004402c882d003500960088009001600b400b804300560094025402b8022002c0168017008601a41d6804e804b011c00dd3eb006a0132008c03f0021005e2338001001a0164416800b005a002425b801b00623cc400b401d8002018c006400b88a2) (ReplayFast.packedGroup 2 0x11001a002403a880d00060014003942f0001001e001800b002e02e422f800e800b1fe40028075100a000c00a800b000e004c05c845f08ca0bb403280190c06413c86c808121150066821907b010241b2009c805101a000c00b80130001001e03a80170006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37784 : (runProg 6 (evenMask 217) (s37784,get4 s37784 0) p37784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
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
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h16 h56 h63 h80 h92 h99 h102 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s37784 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3092 124),(R (R Z6934 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z580,Z4100,Z580,Z580⟩,⟨Z1332,(R (R Z4894 u56 56) u120 120),Z1332,Z1332⟩,⟨Z2199,(R (R Z5643 u56 56) u120 120),Z2199,Z2199⟩⟩,⟨⟨Z160,Z3430,Z7308,Z160⟩,⟨Z920,Z4256,Z920,Z920⟩,⟨(R u93 Z1486 93),Z5063,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,Z6018,Z2329,Z2329⟩⟩,⟨⟨Z308,Z3632,(R (R Z7479 u16 16) u80 80),Z308⟩,⟨(R u29 Z1050 29),(R (R Z4498 u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1733,Z5212,Z1733,Z1733⟩,⟨(R u113 Z2514 113),(R (R (R Z6314 u16 16) u80 80) u99 99),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z460,Z3825,Z460,Z460⟩,⟨Z1182,Z4755,Z1182,Z1182⟩,⟨Z1940,(R (R Z5408 u56 56) u120 120),Z1940,Z1940⟩,⟨(R u113 Z2720 113),Z6654,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3217 63),Z7015,(R u65 Z29 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4142,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1374,Z4932,Z1374,Z1374⟩,⟨Z2244,(R (R Z5698 u56 56) u120 120),Z2244,Z2244⟩⟩,⟨⟨Z180,Z3465,(R (R Z7415 u16 16) u80 80),Z180⟩,⟨Z962,Z4327,Z962,Z962⟩,⟨(R u93 Z1527 93),Z5096,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6086,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨(R u103 Z341 103),Z3677,Z7556,(R u103 Z341 103)⟩,⟨Z1113,(R Z4556 u102 102),Z1113,Z1113⟩,⟨(R Z1791 u39 39),Z5253,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2531 49),Z6374,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z495,Z3880,Z495,Z495⟩,⟨Z1201,(R (R Z4780 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5457,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨(R u103 Z2829 103),(R Z6755 u99 99),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3321,Z7116,(R u65 Z62 65)⟩,⟨(R Z720 u80 80),Z4168,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1403,Z4974,Z1403,Z1403⟩,⟨Z2275,(R (R (R Z5757 u56 56) u102 102) u120 120),Z2275,Z2275⟩⟩,⟨⟨(R u1 Z200 1),Z3528,(R (R (R Z7444 u16 16) u80 80) u99 99),(R u1 Z200 1)⟩,⟨Z993,Z4384,Z993,Z993⟩,⟨(R u29 Z1565 29),Z5131,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2461 u16 16),Z6158,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z369,Z3729,Z7662,Z369⟩,⟨Z1135,Z4651,Z1135,Z1135⟩,⟨Z1833,(R (R Z5294 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u49 Z2578 49),Z6442,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z513,Z3997,Z513,Z513⟩,⟨Z1232,Z4807,Z1232,Z1232⟩,⟨(R u109 Z2115 109),Z5525,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2972 u60 60) u62 62),Z6794,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3359,Z7215,(R u1 Z99 1)⟩,⟨Z776,Z4215,Z776,Z776⟩,⟨(R u124 (R u92 Z1455 92) 124),Z5007,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 Z2302 45),(R (R Z5853 u56 56) u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z269,Z3572,(R (R Z7462 u16 16) u80 80),Z269⟩,⟨(R u92 Z1023 92),Z4443,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R Z1630 u16 16),(R Z5160 u102 102),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2492 49),Z6238,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z398,Z3773,Z7799,Z398⟩,⟨Z1154,(R (R Z4696 u56 56) u120 120),Z1154,Z1154⟩,⟨(R Z1866 u99 99),(R (R Z5348 u56 56) u120 120),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6546,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z548,Z4066,Z548,Z548⟩,⟨(R u29 Z1273 29),Z4844,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2171,(R (R Z5573 u56 56) u120 120),Z2171,Z2171⟩,⟨(R u124 Z3028 124),(R Z6848 u99 99),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 (R u92 Z3096 92) 124),(R (R Z6940 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z593,(R (R Z4107 u56 56) u120 120),Z593,Z593⟩,⟨Z1341,Z4910,Z1341,Z1341⟩,⟨Z2212,Z5658,Z2212,Z2212⟩⟩,⟨⟨Z164,Z3437,(R (R Z7399 u16 16) u80 80),Z164⟩,⟨Z927,Z4276,Z927,Z927⟩,⟨(R u93 Z1491 93),(R (R Z5069 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),Z6034,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z323 u39 39),Z3639,(R (R Z7484 u16 16) u80 80),(R Z323 u39 39)⟩,⟨(R u93 Z1077 93),(R Z4519 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1753,(R (R Z5218 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u113 Z2518 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z472,Z3845,Z472,Z472⟩,⟨Z1187,(R Z4759 u102 102),Z1187,Z1187⟩,⟨Z1947,(R (R Z5427 u56 56) u120 120),Z1947,Z1947⟩,⟨(R (R Z2756 u56 56) u62 62),Z6674,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 (R Z3235 u61 61) 63),(R (R Z7053 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4147,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1382 u28 28),Z4945,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2251,(R Z5718 u102 102),Z2251,Z2251⟩⟩,⟨⟨Z184,Z3491,(R (R Z7421 u16 16) u80 80),Z184⟩,⟨Z972,(R Z4336 u102 102),Z972,Z972⟩,⟨(R u93 Z1531 93),Z5103,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6106,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u103 Z345 103),Z3707,Z7572,(R u103 Z345 103)⟩,⟨Z1118,Z4568,Z1118,Z1118⟩,⟨Z1821,Z5261,Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z6390,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z500,Z3885,Z500,Z500⟩,⟨Z1206,Z4788,Z1206,Z1206⟩,⟨Z2043,(R Z5464 u102 102),Z2043,Z2043⟩,⟨(R u49 Z2902 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3326,(R (R Z7189 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z741,(R (R Z4175 u56 56) u120 120),Z741,Z741⟩,⟨(R u92 Z1441 92),Z4984,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u124 Z2280 124),Z5774,(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3536,(R (R Z7449 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1001,Z4402,Z1001,Z1001⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5139 u102 102),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2472,Z6178,Z2472,Z2472⟩⟩,⟨⟨(R Z377 u16 16),Z3738,(R Z7735 u99 99),(R Z377 u16 16)⟩,⟨Z1139,Z4656,Z1139,Z1139⟩,⟨Z1837,Z5313,Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z6462,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z519,Z4012,Z519,Z519⟩,⟨Z1239,(R Z4817 u102 102),Z1239,Z1239⟩,⟨Z2136,Z5535,Z2136,Z2136⟩,⟨(R u126 Z2979 126),Z6810,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3382,Z7231,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4220 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u124 (R u92 Z1459 92) 124),(R (R Z5017 u56 56) u120 120),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5966,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z281,Z3589,(R (R Z7466 u16 16) u80 80),Z281⟩,⟨Z1027,Z4451,Z1027,Z1027⟩,⟨(R u92 Z1643 92),(R (R Z5174 u56 56) u120 120),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u49 Z2499 49),(R Z6258 u99 99),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3797,Z7811,(R Z403 u80 80)⟩,⟨Z1161,Z4736,Z1161,Z1161⟩,⟨Z1871,(R (R Z5369 u56 56) u120 120),Z1871,Z1871⟩,⟨(R (R Z2653 u56 56) u60 60),Z6562,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z556,Z4075,Z556,Z556⟩,⟨(R u93 Z1287 93),Z4852,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2180,(R Z5599 u102 102),Z2180,Z2180⟩,⟨(R u124 Z3035 124),Z6856,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 Z3195 126),(R (R Z6945 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z600,Z4124,Z600,Z600⟩,⟨(R u92 Z1345 92),Z4915,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R Z2236 u99 99),(R Z5673 u102 102),(R Z2236 u99 99),(R Z2236 u99 99)⟩⟩,⟨⟨Z172,Z3454,(R (R Z7405 u16 16) u80 80),Z172⟩,⟨Z932,(R (R Z4298 u56 56) u120 120),Z932,Z932⟩,⟨(R (R u93 Z1499 93) u125 125),Z5081,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6050,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u103 Z330 103),Z3645,(R (R Z7488 u16 16) u80 80),(R u103 Z330 103)⟩,⟨Z1095,Z4528,Z1095,Z1095⟩,⟨(R Z1760 u102 102),Z5236,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2523 49),(R (R Z6338 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z478,Z3852,Z478,Z478⟩,⟨Z1193,Z4769,Z1193,Z1193⟩,⟨(R u103 Z2006 103),(R Z5434 u102 102),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R (R Z2760 u56 56) u62 62),Z6719,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u126 (R u124 Z3302 124) 126),(R (R (R Z7073 u16 16) u80 80) u99 99),(R u1 Z38 1)⟩,⟨(R Z693 u16 16),Z4152,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1386,Z4954,Z1386,Z1386⟩,⟨Z2260,Z5732,Z2260,Z2260⟩⟩,⟨⟨Z188,Z3498,(R (R Z7426 u16 16) u80 80),Z188⟩,⟨Z983,Z4350,Z983,Z983⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5110,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6122,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z354,Z3713,Z7607,Z354⟩,⟨Z1122,(R Z4595 u102 102),Z1122,Z1122⟩,⟨Z1825,(R Z5268 u102 102),Z1825,Z1825⟩,⟨(R u113 Z2555 113),Z6410,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z505,(R (R Z3959 u56 56) u120 120),Z505,Z505⟩,⟨Z1213,Z4794,Z1213,Z1213⟩,⟨(R u103 Z2061 103),(R Z5476 u102 102),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u113 Z2934 113),(R (R (R Z6784 u16 16) u80 80) u99 99),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3335,(R (R Z7194 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z748 u16 16),Z4202,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u124 (R u92 Z1446 92) 124),Z4995,(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R u124 Z2284 124),(R Z5797 u102 102),(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z256,Z3547,(R (R (R Z7453 u16 16) u80 80) u99 99),Z256⟩,⟨(R Z1010 u28 28),Z4422,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R u93 Z1590 93),(R (R Z5144 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2482,(R Z6198 u99 99),Z2482,Z2482⟩⟩,⟨⟨Z382,Z3758,Z7744,Z382⟩,⟨Z1144,(R (R Z4660 u56 56) u120 120),Z1144,Z1144⟩,⟨Z1857,Z5320,Z1857,Z1857⟩,⟨(R u113 Z2602 113),Z6478,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z536,(R (R Z4034 u56 56) u120 120),Z536,Z536⟩,⟨(R Z1250 u120 120),(R (R Z4822 u56 56) u120 120),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2152,(R (R Z5547 u56 56) u120 120),Z2152,Z2152⟩,⟨(R u124 Z2988 124),(R Z6820 u99 99),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3395,(R (R Z7295 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4231,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1470 29),(R (R (R Z5025 u56 56) u102 102) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),Z5982,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z290,Z3613,(R (R Z7470 u16 16) u80 80),Z290⟩,⟨Z1031,Z4470,Z1031,Z1031⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5194,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),Z6282,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3811,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1169,Z4740,Z1169,Z1169⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5378 u56 56) u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z2668 124),(R Z6582 u99 99),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z561,Z4082,Z561,Z561⟩,⟨Z1307,Z4861,Z1307,Z1307⟩,⟨Z2185,(R (R Z5604 u56 56) u120 120),Z2185,Z2185⟩,⟨(R u124 Z3083 124),(R (R Z6886 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 (R Z3207 u125 125) 126),(R Z7001 u99 99),(R u65 Z25 65)⟩,⟨(R u92 Z607 92),Z4134,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1350,Z4925,Z1350,Z1350⟩,⟨(R Z2240 u99 99),Z5688,(R Z2240 u99 99),(R Z2240 u99 99)⟩⟩,⟨⟨Z176,Z3460,(R (R Z7409 u16 16) u80 80),Z176⟩,⟨Z941,Z4318,Z941,Z941⟩,⟨(R u29 Z1503 29),Z5089,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6070,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z334,Z3671,Z7505,Z334⟩,⟨Z1107,(R (R Z4538 u56 56) u120 120),Z1107,Z1107⟩,⟨(R Z1786 u39 39),(R (R Z5243 u56 56) u120 120),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2527 49),Z6350,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z486,Z3861,Z486,Z486⟩,⟨Z1197,Z4773,Z1197,Z1197⟩,⟨(R u103 (R Z2024 u99 99) 103),(R Z5445 u102 102),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2787,Z6740,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3317,(R (R Z7080 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z714,Z4163,Z714,Z714⟩,⟨(R u92 Z1394 92),Z4960,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2270,(R (R Z5739 u56 56) u120 120),Z2270,Z2270⟩⟩,⟨⟨Z192,Z3506,(R (R Z7430 u16 16) u80 80),Z192⟩,⟨Z988,(R (R Z4356 u56 56) u120 120),Z988,Z988⟩,⟨(R u29 Z1555 29),Z5122,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2457 u16 16),Z6142,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z360,Z3719,Z7646,Z360⟩,⟨Z1131,(R (R (R Z4606 u56 56) u102 102) u120 120),Z1131,Z1131⟩,⟨Z1829,(R Z5280 u102 102),Z1829,Z1829⟩,⟨Z2574,Z6426,Z2574,Z2574⟩⟩,⟨⟨Z509,Z3980,Z509,Z509⟩,⟨(R Z1224 u56 56),Z4802,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z5495 u56 56) u120 120),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z6789 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3352,(R (R Z7198 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z771 u80 80),Z4207,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u92 Z1451 92),Z5002,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨Z2290,(R (R (R Z5807 u56 56) u102 102) u120 120),Z2290,Z2290⟩⟩,⟨⟨Z264,Z3566,(R (R (R Z7458 u16 16) u80 80) u99 99),Z264⟩,⟨Z1019,Z4430,Z1019,Z1019⟩,⟨Z1606,Z5152,Z1606,Z1606⟩,⟨(R Z2486 u80 80),Z6218,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z389,Z3762,(R Z7771 u99 99),Z389⟩,⟨Z1148,(R (R Z4680 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1862,Z5330,Z1862,Z1862⟩,⟨(R u113 Z2616 113),(R Z6534 u99 99),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z543,Z4051,Z543,Z543⟩,⟨Z1254,Z4833,Z1254,Z1254⟩,⟨Z2159,Z5566,Z2159,Z2159⟩,⟨Z2999,(R Z6839 u99 99),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z141,Z3413,(R (R Z7303 u16 16) u80 80),Z141⟩,⟨Z898,(R (R Z4238 u56 56) u120 120),Z898,Z898⟩,⟨(R u29 Z1477 29),Z5042,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z6002,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z297 u102 102),Z3617,(R (R Z7475 u16 16) u80 80),(R Z297 u102 102)⟩,⟨(R u92 Z1035 92),Z4486,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5204 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z6302 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3818,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1178,(R (R Z4747 u56 56) u120 120),Z1178,Z1178⟩,⟨Z1930,Z5398,Z1930,Z1930⟩,⟨(R u113 Z2708 113),Z6606,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z565,Z4094,Z565,Z565⟩,⟨Z1327,(R Z4869 u102 102),Z1327,Z1327⟩,⟨Z2189,(R Z5618 u102 102),Z2189,Z2189⟩,⟨(R u124 (R u92 Z3088 92) 124),Z6903,(R u124 (R u92 Z3088 92) 124),(R u124 (R u92 Z3088 92) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 (R u92 Z3093 92) 124),(R (R (R Z6937 u16 16) u80 80) u99 99),(R u1 Z4 1)⟩,⟨(R (R Z586 u16 16) u28 28),Z4102,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1333 u28 28),Z4906,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2209,(R Z5654 u102 102),Z2209,Z2209⟩⟩,⟨⟨Z161,Z3432,Z7320,Z161⟩,⟨Z921,Z4258,Z921,Z921⟩,⟨(R u93 Z1487 93),(R Z5064 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),Z6022,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z314,Z3633,(R (R Z7481 u16 16) u80 80),Z314⟩,⟨(R u29 Z1051 29),(R (R Z4500 u56 56) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1735,(R Z5213 u102 102),Z1735,Z1735⟩,⟨(R u113 Z2515 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z465,Z3830,Z465,Z465⟩,⟨Z1183,Z4756,Z1183,Z1183⟩,⟨Z1943,Z5420,Z1943,Z1943⟩,⟨(R Z2731 u125 125),Z6658,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3229 63),(R (R Z7038 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4143,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1376,(R (R Z4933 u56 56) u120 120),Z1376,Z1376⟩,⟨Z2246,Z5710,Z2246,Z2246⟩⟩,⟨⟨Z181,Z3467,(R (R Z7416 u16 16) u80 80),Z181⟩,⟨Z967,Z4330,Z967,Z967⟩,⟨(R u93 Z1528 93),Z5097,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),Z6090,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u103 Z342 103),Z3679,Z7568,(R u103 Z342 103)⟩,⟨Z1114,Z4562,Z1114,Z1114⟩,⟨Z1818,(R (R Z5254 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u49 Z2532 49),Z6378,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z496,Z3881,Z496,Z496⟩,⟨Z1202,Z4784,Z1202,Z1202⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5458,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u103 Z2832 103),Z6756,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3323,(R (R Z7173 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z721 u80 80),Z4170,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1406,(R (R Z4975 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u124 Z2276 124),Z5768,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3530,(R (R Z7445 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z995,(R Z4386 u102 102),Z995,Z995⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5133,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2466,Z6170,Z2466,Z2466⟩⟩,⟨⟨Z372,Z3733,Z7663,Z372⟩,⟨Z1136,Z4652,Z1136,Z1136⟩,⟨Z1834,Z5298,Z1834,Z1834⟩,⟨(R u49 Z2579 49),Z6446,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z515,Z3998,Z515,Z515⟩,⟨Z1233,(R (R Z4809 u56 56) u120 120),Z1233,Z1233⟩,⟨(R u109 Z2116 109),Z5527,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u126 (R u124 Z2973 124) 126),Z6799,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3373,Z7217,(R u1 Z100 1)⟩,⟨Z830,Z4216,Z830,Z830⟩,⟨(R u92 Z1456 92),(R (R Z5008 u56 56) u120 120),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u45 Z2303 45),Z5954,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z270,Z3574,(R (R Z7463 u16 16) u80 80),Z270⟩,⟨(R u92 Z1024 92),Z4447,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R (R Z1631 u16 16) u28 28),(R (R (R Z5161 u56 56) u102 102) u120 120),(R (R Z1631 u16 16) u28 28),(R (R Z1631 u16 16) u28 28)⟩,⟨(R u49 Z2493 49),Z6242,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3793,Z7801,(R Z400 u80 80)⟩,⟨Z1155,Z4733,Z1155,Z1155⟩,⟨(R Z1867 u99 99),Z5357,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R Z2650 u56 56) u60 60),Z6550,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z550,Z4070,Z550,Z550⟩,⟨Z1278,(R (R Z4845 u56 56) u120 120),Z1278,Z1278⟩,⟨Z2176,(R (R Z5577 u56 56) u120 120),Z2176,Z2176⟩,⟨(R u124 Z3029 124),(R Z6849 u99 99),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 (R u92 Z3097 92) 124),(R (R Z6941 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u92 Z594 92),(R (R Z4108 u56 56) u120 120),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1342,Z4911,Z1342,Z1342⟩,⟨Z2215,(R (R Z5659 u56 56) u120 120),Z2215,Z2215⟩⟩,⟨⟨Z165,Z3439,(R (R (R Z7402 u16 16) u80 80) u99 99),Z165⟩,⟨Z928,(R Z4278 u102 102),Z928,Z928⟩,⟨(R u93 Z1493 93),Z5073,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),Z6038,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z325 u39 39),Z3641,(R (R Z7485 u16 16) u80 80),(R Z325 u39 39)⟩,⟨(R u93 Z1082 93),(R Z4520 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1754,Z5224,Z1754,Z1754⟩,⟨(R u113 Z2519 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z475,Z3847,Z475,Z475⟩,⟨Z1190,Z4761,Z1190,Z1190⟩,⟨Z1948,Z5431,Z1948,Z1948⟩,⟨(R Z2757 u56 56),Z6678,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨Z35,(R u63 (R Z3237 u61 61) 63),Z7056,Z35⟩,⟨(R u109 (R u93 Z664 93) 109),Z4148,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1383 u28 28),Z4946,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2253,(R Z5719 u102 102),Z2253,Z2253⟩⟩,⟨⟨Z185,Z3493,(R (R Z7422 u16 16) u80 80),Z185⟩,⟨Z979,Z4342,Z979,Z979⟩,⟨(R u93 Z1532 93),Z5104,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2412 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3708,Z7575,(R u103 Z346 103)⟩,⟨Z1119,(R (R Z4575 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1822,Z5262,Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z6394,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z502,Z3886,Z502,Z502⟩,⟨Z1207,Z4789,Z1207,Z1207⟩,⟨Z2045,(R (R Z5469 u56 56) u120 120),Z2045,Z2045⟩,⟨(R u49 Z2908 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3327,(R (R Z7190 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z745 u16 16),(R (R Z4176 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R Z4987 u56 56) u120 120),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨Z2281,(R (R Z5775 u56 56) u120 120),Z2281,Z2281⟩⟩,⟨⟨Z244,Z3540,(R (R Z7450 u16 16) u80 80),Z244⟩,⟨Z1002,(R (R Z4405 u56 56) u120 120),Z1002,Z1002⟩,⟨(R u93 Z1580 93),Z5141,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2473,Z6182,Z2473,Z2473⟩⟩,⟨⟨(R Z378 u16 16),Z3739,Z7741,(R Z378 u16 16)⟩,⟨Z1140,(R (R Z4657 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1838,Z5316,Z1838,Z1838⟩,⟨(R u49 Z2589 49),Z6466,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z522,(R Z4016 u102 102),Z522,Z522⟩,⟨Z1241,Z4819,Z1241,Z1241⟩,⟨Z2140,Z5536,Z2140,Z2140⟩,⟨(R u126 (R u124 Z2983 124) 126),Z6811,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3384,Z7265,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4226,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u92 Z1460 92),(R Z5022 u102 102),(R u92 Z1460 92),(R u92 Z1460 92)⟩,⟨(R u109 Z2313 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z284,Z3591,(R (R Z7467 u16 16) u80 80),Z284⟩,⟨Z1028,(R (R Z4454 u56 56) u120 120),Z1028,Z1028⟩,⟨(R u92 Z1650 92),Z5178,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u49 Z2500 49),Z6262,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3799,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1164,Z4737,Z1164,Z1164⟩,⟨(R u45 Z1879 45),(R Z5373 u102 102),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6570 u99 99),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z557,Z4078,Z557,Z557⟩,⟨(R u93 Z1292 93),Z4854,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2182,Z5601,Z2182,Z2182⟩,⟨(R u124 Z3079 124),Z6857,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z3202 126),Z6959,(R u65 Z22 65)⟩,⟨(R u92 Z601 92),Z4126,(R u92 Z601 92),(R u92 Z601 92)⟩,⟨(R u92 Z1347 92),Z4916,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R Z2237 u99 99),(R Z5675 u102 102),(R Z2237 u99 99),(R Z2237 u99 99)⟩⟩,⟨⟨Z173,Z3455,(R (R Z7406 u16 16) u80 80),Z173⟩,⟨Z933,(R (R Z4300 u56 56) u120 120),Z933,Z933⟩,⟨Z1500,Z5083,Z1500,Z1500⟩,⟨(R u109 Z2359 109),Z6054,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z331,Z3647,Z7489,Z331⟩,⟨Z1096,Z4531,Z1096,Z1096⟩,⟨(R Z1761 u102 102),Z5237,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2524 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z482,Z3854,Z482,Z482⟩,⟨Z1194,Z4770,Z1194,Z1194⟩,⟨(R u103 Z2007 103),Z5436,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u126 Z2769 126),Z6723,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u126 (R u124 Z3303 124) 126),(R (R Z7074 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z694 u16 16),(R Z4155 u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u92 Z1388 92),Z4955,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R Z2266 u60 60),Z5733,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z189,Z3500,(R (R Z7427 u16 16) u80 80),Z189⟩,⟨Z984,Z4352,Z984,Z984⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5111 u56 56) u120 120),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2435,Z6130,Z2435,Z2435⟩⟩,⟨⟨Z356,Z3715,Z7612,Z356⟩,⟨Z1124,(R Z4596 u102 102),Z1124,Z1124⟩,⟨Z1826,Z5271,Z1826,Z1826⟩,⟨(R u113 Z2556 113),(R Z6414 u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z506,Z3974,Z506,Z506⟩,⟨Z1215,(R (R Z4795 u56 56) u120 120),Z1215,Z1215⟩,⟨(R u103 Z2063 103),(R (R (R Z5477 u56 56) u102 102) u120 120),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u113 Z2939 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3337,(R (R Z7195 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z750,Z4203,Z750,Z750⟩,⟨(R u92 Z1447 92),Z4996,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u124 Z2285 124),(R (R (R Z5798 u56 56) u102 102) u120 120),(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z261,Z3550,(R (R (R Z7454 u16 16) u80 80) u99 99),Z261⟩,⟨(R Z1011 u28 28),Z4424,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u93 Z1591 93),(R Z5148 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2483 u80 80),Z6206,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z383,Z3759,Z7747,Z383⟩,⟨Z1145,Z4676,Z1145,Z1145⟩,⟨Z1858,Z5322,Z1858,Z1858⟩,⟨(R u113 Z2605 113),Z6482,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z539,(R (R Z4035 u56 56) u120 120),Z539,Z539⟩,⟨(R Z1251 u120 120),Z4826,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2156,(R Z5552 u102 102),Z2156,Z2156⟩,⟨(R u126 Z2989 126),Z6821,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3397,(R (R (R Z7298 u16 16) u80 80) u99 99),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4232,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1471 29),Z5036,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2318 109),Z5990,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z294,Z3614,(R (R Z7471 u16 16) u80 80),Z294⟩,⟨(R u92 Z1032 92),Z4471,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5197,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),Z6286,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1172,Z4741,Z1172,Z1172⟩,⟨(R u109 Z1917 109),(R Z5385 u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u124 Z2674 124),(R Z6586 u99 99),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z562,Z4083,Z562,Z562⟩,⟨Z1315,Z4862,Z1315,Z1315⟩,⟨Z2186,(R Z5608 u102 102),Z2186,Z2186⟩,⟨(R u124 Z3084 124),Z6889,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u126 (R Z3208 u125 125) 126),Z7010,(R u65 Z26 65)⟩,⟨(R u92 Z611 92),Z4136,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1353,Z4926,Z1353,Z1353⟩,⟨(R Z2241 u99 99),(R (R Z5689 u56 56) u120 120),(R Z2241 u99 99),(R Z2241 u99 99)⟩⟩,⟨⟨Z177,Z3462,(R (R Z7410 u16 16) u80 80),Z177⟩,⟨Z957,Z4322,Z957,Z957⟩,⟨(R u29 Z1505 29),Z5090,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z6074,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u103 Z335 103),Z3672,Z7506,(R u103 Z335 103)⟩,⟨Z1108,(R (R Z4539 u56 56) u120 120),Z1108,Z1108⟩,⟨(R Z1787 u39 39),Z5247,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2528 49),Z6354,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z489,Z3866,Z489,Z489⟩,⟨Z1198,Z4774,Z1198,Z1198⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5447,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R u63 Z2802 63),(R (R Z6749 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3318,(R (R Z7081 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z715,Z4164,Z715,Z715⟩,⟨(R u92 Z1395 92),(R (R Z4962 u56 56) u120 120),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u124 Z2271 124),(R (R Z5743 u56 56) u120 120),(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨Z193,Z3508,(R (R Z7431 u16 16) u80 80),Z193⟩,⟨Z989,Z4370,Z989,Z989⟩,⟨(R u29 Z1556 29),(R (R Z5123 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2458 u16 16),Z6146,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z363,Z3722,Z7651,Z363⟩,⟨Z1132,(R (R (R Z4607 u56 56) u102 102) u120 120),Z1132,Z1132⟩,⟨Z1830,(R (R (R Z5281 u56 56) u102 102) u120 120),Z1830,Z1830⟩,⟨Z2575,Z6430,Z2575,Z2575⟩⟩,⟨⟨Z510,Z3984,Z510,Z510⟩,⟨Z1228,Z4803,Z1228,Z1228⟩,⟨Z2083,(R (R Z5499 u56 56) u120 120),Z2083,Z2083⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z6790 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3353,(R (R Z7199 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R Z772 u80 80),Z4210,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u124 (R u92 Z1452 92) 124),(R Z5003 u102 102),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u45 Z2297 45),Z5838,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z265,Z3568,(R (R (R Z7459 u16 16) u80 80) u99 99),Z265⟩,⟨(R u92 Z1020 92),(R Z4434 u102 102),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R Z5153 u56 56) u120 120),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R Z2487 u80 80),Z6222,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z391,Z3763,(R Z7776 u99 99),Z391⟩,⟨Z1149,(R (R Z4693 u56 56) u120 120),Z1149,Z1149⟩,⟨Z1863,Z5334,Z1863,Z1863⟩,⟨(R Z2626 u99 99),Z6538,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z544,Z4052,Z544,Z544⟩,⟨(R u29 Z1255 29),(R (R Z4834 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2160,Z5567,Z2160,Z2160⟩,⟨(R u63 Z3012 63),Z6840,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩,⟨⟨⟨Z156,Z3417,(R (R Z7304 u16 16) u80 80),Z156⟩,⟨Z906,(R (R Z4239 u56 56) u120 120),Z906,Z906⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5043 u56 56) u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2324 109),Z6006,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z298 u102 102),Z3618,(R (R Z7476 u16 16) u80 80),(R Z298 u102 102)⟩,⟨Z1038,Z4487,Z1038,Z1038⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5209,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3821,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1179,Z4751,Z1179,Z1179⟩,⟨Z1931,(R (R Z5399 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u113 Z2713 113),Z6610,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z567,Z4095,Z567,Z567⟩,⟨(R Z1328 u28 28),(R (R (R Z4872 u56 56) u102 102) u120 120),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2192,(R (R (R Z5621 u56 56) u102 102) u120 120),Z2192,Z2192⟩,⟨(R u124 Z3089 124),Z6905,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 (R u92 Z3094 92) 124),(R (R Z6938 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R (R Z588 u16 16) u28 28),(R (R Z4105 u56 56) u120 120),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1335 92),Z4907,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2210,Z5656,Z2210,Z2210⟩⟩,⟨⟨Z162,Z3433,Z7336,Z162⟩,⟨Z923,Z4270,Z923,Z923⟩,⟨(R u93 Z1489 93),Z5066,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),Z6026,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z317,Z3635,(R (R Z7482 u16 16) u80 80),Z317⟩,⟨(R u93 Z1070 93),Z4516,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1736,Z5215,Z1736,Z1736⟩,⟨(R u113 Z2516 113),(R (R Z6321 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z466,Z3842,Z466,Z466⟩,⟨Z1184,Z4757,Z1184,Z1184⟩,⟨Z1945,(R Z5422 u102 102),Z1945,Z1945⟩,⟨Z2734,Z6662,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 (R Z3233 u61 61) 63),Z7040,(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4144,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1380,Z4939,Z1380,Z1380⟩,⟨Z2247,Z5712,Z2247,Z2247⟩⟩,⟨⟨Z182,Z3488,(R (R Z7417 u16 16) u80 80),Z182⟩,⟨Z968,Z4332,Z968,Z968⟩,⟨(R u93 Z1529 93),(R (R Z5098 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6094,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z343,Z3689,Z7570,Z343⟩,⟨Z1116,Z4563,Z1116,Z1116⟩,⟨Z1819,Z5258,Z1819,Z1819⟩,⟨(R u113 Z2549 113),Z6382,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z497,Z3882,Z497,Z497⟩,⟨Z1203,Z4785,Z1203,Z1203⟩,⟨Z2030,Z5459,Z2030,Z2030⟩,⟨(R (R Z2835 u120 120) u127 127),Z6758,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3324,Z7176,(R u65 Z64 65)⟩,⟨Z722,Z4171,Z722,Z722⟩,⟨Z1412,Z4981,Z1412,Z1412⟩,⟨Z2277,Z5769,Z2277,Z2277⟩⟩,⟨⟨(R u65 Z226 65),Z3531,(R (R Z7446 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z996,(R Z4388 u102 102),Z996,Z996⟩,⟨(R u29 Z1567 29),(R (R Z5134 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2467,(R (R Z6173 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R Z374 u16 16),Z3735,(R Z7733 u99 99),(R Z374 u16 16)⟩,⟨Z1137,Z4654,Z1137,Z1137⟩,⟨Z1835,(R (R Z5299 u56 56) u120 120),Z1835,Z1835⟩,⟨(R u49 Z2586 49),Z6454,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z517,Z4008,Z517,Z517⟩,⟨Z1235,Z4815,Z1235,Z1235⟩,⟨(R u109 Z2121 109),(R (R Z5528 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2976 124),Z6805,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3375,Z7220,(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4218 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u124 (R u92 Z1457 92) 124),(R Z5012 u102 102),(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,⟨(R u45 Z2306 45),Z5958,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z275,Z3575,(R (R Z7464 u16 16) u80 80),Z275⟩,⟨Z1025,Z4448,Z1025,Z1025⟩,⟨(R (R Z1632 u16 16) u28 28),Z5172,(R (R Z1632 u16 16) u28 28),(R (R Z1632 u16 16) u28 28)⟩,⟨(R u49 Z2497 49),Z6246,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3794,Z7803,(R Z401 u80 80)⟩,⟨Z1158,Z4734,Z1158,Z1158⟩,⟨(R Z1868 u99 99),(R (R Z5359 u56 56) u120 120),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R Z2651 u56 56),Z6554,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z551,Z4071,Z551,Z551⟩,⟨(R u93 Z1281 93),Z4849,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2177,Z5587,Z2177,Z2177⟩,⟨(R u124 Z3033 124),(R Z6850 u99 99),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 (R u92 Z3098 92) 124),(R (R Z6942 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z595,Z4122,Z595,Z595⟩,⟨Z1343,(R Z4912 u102 102),Z1343,Z1343⟩,⟨Z2219,Z5666,Z2219,Z2219⟩⟩,⟨⟨Z166,Z3451,(R (R Z7403 u16 16) u80 80),Z166⟩,⟨Z930,(R Z4280 u102 102),Z930,Z930⟩,⟨(R u93 Z1494 93),Z5075,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z328,Z3642,(R (R Z7486 u16 16) u80 80),Z328⟩,⟨(R u93 Z1083 93),Z4525,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1758,(R (R Z5231 u56 56) u120 120),Z1758,Z1758⟩,⟨(R u113 Z2521 113),(R (R Z6333 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z476,Z3848,Z476,Z476⟩,⟨Z1191,(R (R Z4764 u56 56) u120 120),Z1191,Z1191⟩,⟨Z1949,Z5432,Z1949,Z1949⟩,⟨(R (R Z2758 u56 56) u62 62),Z6713,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3264,(R (R Z7069 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z671,Z4150,Z671,Z671⟩,⟨(R Z1384 u28 28),Z4947,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2255,(R Z5720 u102 102),Z2255,Z2255⟩⟩,⟨⟨Z186,Z3495,(R (R Z7424 u16 16) u80 80),Z186⟩,⟨Z980,Z4345,Z980,Z980⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5106 u102 102),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6114,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z347,Z3710,Z7576,Z347⟩,⟨Z1120,(R (R Z4576 u56 56) u120 120),Z1120,Z1120⟩,⟨Z1823,Z5263,Z1823,Z1823⟩,⟨(R u113 Z2553 113),Z6398,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z503,Z3922,Z503,Z503⟩,⟨Z1209,(R Z4790 u102 102),Z1209,Z1209⟩,⟨Z2048,(R Z5474 u102 102),Z2048,Z2048⟩,⟨(R u113 Z2921 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3328,(R (R Z7192 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z746 u16 16),Z4194,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 Z1444 92),Z4991,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u124 Z2282 124),(R (R Z5779 u56 56) u120 120),(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨Z247,Z3545,(R (R Z7451 u16 16) u80 80),Z247⟩,⟨Z1005,(R (R Z4406 u56 56) u120 120),Z1005,Z1005⟩,⟨(R u93 Z1581 93),Z5142,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2475,Z6186,Z2475,Z2475⟩⟩,⟨⟨(R Z379 u16 16),Z3741,Z7742,(R Z379 u16 16)⟩,⟨Z1142,(R (R Z4658 u56 56) u120 120),Z1142,Z1142⟩,⟨Z1855,Z5317,Z1855,Z1855⟩,⟨(R u49 Z2590 49),Z6470,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z524,Z4022,Z524,Z524⟩,⟨Z1244,Z4820,Z1244,Z1244⟩,⟨Z2150,Z5537,Z2150,Z2150⟩,⟨(R u126 (R u124 Z2984 124) 126),Z6817,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3385,(R (R Z7293 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4227,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1468 29),(R Z5023 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z5974,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z285,Z3594,(R (R Z7468 u16 16) u80 80),Z285⟩,⟨(R u92 Z1029 92),(R (R Z4455 u56 56) u120 120),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R Z1656 u80 80),(R (R Z5179 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2502 49),Z6266,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3800,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1166,Z4738,Z1166,Z1166⟩,⟨(R u45 Z1880 45),Z5375,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u124 Z2662 124),(R Z6574 u99 99),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z559,Z4079,Z559,Z559⟩,⟨(R u93 Z1293 93),(R (R Z4855 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2183,Z5602,Z2183,Z2183⟩,⟨(R u124 Z3080 124),Z6863,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 (R Z3205 u125 125) 126),Z6963,(R u65 Z23 65)⟩,⟨(R u92 Z605 92),Z4130,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1348 92),(R (R Z4917 u56 56) u120 120),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2238,(R (R (R Z5676 u56 56) u102 102) u120 120),Z2238,Z2238⟩⟩,⟨⟨Z174,Z3456,(R (R Z7407 u16 16) u80 80),Z174⟩,⟨Z934,Z4314,Z934,Z934⟩,⟨(R u29 Z1501 29),(R (R Z5084 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6062,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z332,Z3649,Z7494,Z332⟩,⟨Z1101,Z4532,Z1101,Z1101⟩,⟨Z1762,(R Z5238 u102 102),Z1762,Z1762⟩,⟨(R u49 Z2525 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z483,Z3855,Z483,Z483⟩,⟨Z1195,Z4771,Z1195,Z1195⟩,⟨(R u103 Z2011 103),(R (R Z5439 u56 56) u120 120),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u126 Z2778 126),(R (R Z6733 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u126 Z3306 126),(R (R Z7075 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z695 u16 16),(R Z4156 u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u92 Z1389 92),(R Z4957 u102 102),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R Z2268 u60 60),(R (R Z5734 u56 56) u120 120),(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z190,Z3501,(R (R Z7428 u16 16) u80 80),Z190⟩,⟨Z985,(R (R Z4354 u56 56) u120 120),Z985,Z985⟩,⟨Z1553,Z5117,Z1553,Z1553⟩,⟨Z2452,(R Z6134 u99 99),Z2452,Z2452⟩⟩,⟨⟨Z357,Z3716,Z7622,Z357⟩,⟨Z1125,(R Z4599 u102 102),Z1125,Z1125⟩,⟨Z1827,(R (R Z5273 u56 56) u120 120),Z1827,Z1827⟩,⟨(R u113 Z2557 113),Z6418,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z507,Z3978,Z507,Z507⟩,⟨Z1218,Z4799,Z1218,Z1218⟩,⟨(R u103 Z2065 103),Z5488,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2942 u125 125),(R (R Z6786 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨Z87,Z3339,(R (R Z7196 u16 16) u80 80),Z87⟩,⟨Z767,Z4204,Z767,Z767⟩,⟨(R u124 (R u92 Z1448 92) 124),Z4997,(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨(R u124 Z2287 124),(R Z5802 u102 102),(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z262,Z3559,(R (R (R Z7455 u16 16) u80 80) u99 99),Z262⟩,⟨(R u92 Z1017 92),Z4425,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u93 Z1593 93),Z5150,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2484 u80 80),Z6210,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z385,Z3760,Z7748,Z385⟩,⟨Z1146,(R (R Z4678 u56 56) u120 120),Z1146,Z1146⟩,⟨Z1859,(R (R Z5323 u56 56) u120 120),Z1859,Z1859⟩,⟨(R u113 Z2612 113),Z6486,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z541,(R (R Z4036 u56 56) u120 120),Z541,Z541⟩,⟨(R Z1252 u120 120),Z4827,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2157,(R Z5553 u102 102),Z2157,Z2157⟩,⟨(R u126 Z2990 126),Z6822,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3399,(R (R Z7299 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z883,Z4234,Z883,Z883⟩,⟨(R u29 Z1473 29),Z5037,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),(R Z5994 u99 99),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z295 u102 102),Z3615,(R (R Z7472 u16 16) u80 80),(R Z295 u102 102)⟩,⟨(R u92 Z1033 92),Z4475,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5198,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3816,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1175,(R Z4742 u102 102),Z1175,Z1175⟩,⟨Z1925,(R (R (R Z5386 u56 56) u102 102) u120 120),Z1925,Z1925⟩,⟨(R Z2677 u120 120),(R Z6590 u99 99),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z563,Z4084,Z563,Z563⟩,⟨Z1316,Z4863,Z1316,Z1316⟩,⟨Z2187,Z5610,Z2187,Z2187⟩,⟨(R u124 (R u92 Z3085 92) 124),Z6893,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u126 (R Z3209 u125 125) 126),Z7011,(R u65 Z27 65)⟩,⟨(R Z613 u80 80),Z4138,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1358,(R Z4928 u102 102),Z1358,Z1358⟩,⟨Z2242,Z5693,Z2242,Z2242⟩⟩,⟨⟨Z178,Z3463,(R (R Z7411 u16 16) u80 80),Z178⟩,⟨Z959,Z4325,Z959,Z959⟩,⟨(R u29 Z1506 29),Z5091,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6078,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨(R u103 Z336 103),Z3674,Z7510,(R u103 Z336 103)⟩,⟨Z1111,(R (R Z4540 u56 56) u120 120),Z1111,Z1111⟩,⟨(R Z1788 u39 39),Z5248,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2529 49),Z6362,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z491,Z3868,Z491,Z491⟩,⟨Z1199,(R Z4775 u102 102),Z1199,Z1199⟩,⟨(R u103 (R Z2026 u99 99) 103),(R (R Z5450 u56 56) u120 120),(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R u63 Z2805 63),Z6752,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3319,Z7095,(R u1 Z44 1)⟩,⟨(R Z718 u80 80),Z4165,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u92 Z1396 92),(R Z4970 u102 102),(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨Z2272,(R Z5754 u102 102),Z2272,Z2272⟩⟩,⟨⟨Z194,Z3512,(R (R Z7432 u16 16) u80 80),Z194⟩,⟨Z990,Z4374,Z990,Z990⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5127,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2459 u16 16),Z6150,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z365,Z3724,(R Z7654 u99 99),Z365⟩,⟨Z1133,(R (R (R Z4608 u56 56) u102 102) u120 120),Z1133,Z1133⟩,⟨Z1831,Z5292,Z1831,Z1831⟩,⟨(R u49 Z2576 49),Z6434,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z511,Z3990,Z511,Z511⟩,⟨Z1229,(R Z4804 u102 102),Z1229,Z1229⟩,⟨(R u45 Z2084 45),(R (R Z5517 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2970 u60 60),(R (R Z6791 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3355,(R (R Z7200 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R Z773 u80 80),Z4211,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u92 Z1453 92),Z5005,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u45 Z2298 45),(R (R Z5839 u56 56) u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z267,Z3569,(R (R (R Z7460 u16 16) u80 80) u99 99),Z267⟩,⟨Z1021,(R Z4435 u102 102),Z1021,Z1021⟩,⟨(R Z1628 u28 28),(R Z5158 u102 102),(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u49 Z2490 49),Z6226,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z392,Z3764,(R Z7777 u99 99),Z392⟩,⟨Z1151,(R (R Z4694 u56 56) u120 120),Z1151,Z1151⟩,⟨Z1864,Z5335,Z1864,Z1864⟩,⟨Z2628,Z6541,Z2628,Z2628⟩⟩,⟨⟨Z545,Z4055,Z545,Z545⟩,⟨(R u29 Z1260 29),Z4838,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2161,(R (R Z5568 u56 56) u120 120),Z2161,Z2161⟩,⟨(R u63 Z3018 63),Z6841,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨Z158,Z3422,(R (R Z7305 u16 16) u80 80),Z158⟩,⟨Z907,(R (R Z4240 u56 56) u120 120),Z907,Z907⟩,⟨(R u93 Z1484 93),(R (R Z5047 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z6010,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z299 u102 102),Z3619,(R (R Z7477 u16 16) u80 80),(R Z299 u102 102)⟩,⟨Z1042,Z4494,Z1042,Z1042⟩,⟨Z1712,Z5210,Z1712,Z1712⟩,⟨(R u113 Z2512 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z455,Z3823,Z455,Z455⟩,⟨Z1180,Z4752,Z1180,Z1180⟩,⟨Z1936,Z5403,Z1936,Z1936⟩,⟨(R u113 Z2714 113),Z6630,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z569,Z4096,Z569,Z569⟩,⟨(R Z1329 u28 28),(R (R Z4885 u56 56) u120 120),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2197,(R (R Z5634 u56 56) u120 120),Z2197,Z2197⟩,⟨(R u124 Z3090 124),Z6909,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3095 124),(R (R Z6939 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R (R Z591 u16 16) u28 28),(R (R Z4106 u56 56) u120 120),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1336 92),Z4909,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2211,Z5657,Z2211,Z2211⟩⟩,⟨⟨Z163,Z3434,(R (R Z7398 u16 16) u80 80),Z163⟩,⟨Z926,Z4274,Z926,Z926⟩,⟨(R u93 Z1490 93),Z5068,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),Z6030,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z322 u39 39),Z3637,(R (R Z7483 u16 16) u80 80),(R Z322 u39 39)⟩,⟨(R u93 Z1076 93),(R Z4518 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1737,Z5216,Z1737,Z1737⟩,⟨(R u113 Z2517 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z471,Z3843,Z471,Z471⟩,⟨Z1186,Z4758,Z1186,Z1186⟩,⟨Z1946,Z5426,Z1946,Z1946⟩,⟨(R (R Z2755 u56 56) u62 62),Z6666,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 (R Z3234 u61 61) 63),Z7049,(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4146,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1381 u28 28),Z4942,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2249,(R (R Z5713 u56 56) u120 120),Z2249,Z2249⟩⟩,⟨⟨Z183,Z3489,(R (R Z7419 u16 16) u80 80),Z183⟩,⟨Z969,(R Z4334 u102 102),Z969,Z969⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5102,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2409 109),Z6102,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3690,Z7571,(R u103 Z344 103)⟩,⟨Z1117,Z4564,Z1117,Z1117⟩,⟨Z1820,(R Z5259 u102 102),Z1820,Z1820⟩,⟨(R u113 Z2550 113),Z6386,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z498,Z3883,Z498,Z498⟩,⟨Z1204,Z4787,Z1204,Z1204⟩,⟨Z2041,(R (R Z5460 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u49 Z2895 49),Z6767,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3325,(R (R Z7188 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z724,(R (R Z4174 u56 56) u120 120),Z724,Z724⟩,⟨(R u92 Z1440 92),(R Z4982 u102 102),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u124 Z2278 124),(R (R Z5770 u56 56) u120 120),(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3533,(R (R Z7447 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z999,Z4394,Z999,Z999⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5138,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2469,(R (R Z6174 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R Z375 u16 16),Z3737,(R Z7734 u99 99),(R Z375 u16 16)⟩,⟨Z1138,Z4655,Z1138,Z1138⟩,⟨Z1836,(R (R Z5303 u56 56) u120 120),Z1836,Z1836⟩,⟨(R u49 Z2587 49),(R Z6458 u99 99),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z518,Z4010,Z518,Z518⟩,⟨Z1238,Z4816,Z1238,Z1238⟩,⟨(R u109 Z2122 109),(R Z5533 u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u126 Z2978 126),Z6806,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3378,Z7224,(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4219 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u124 (R u92 Z1458 92) 124),Z5014,(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u45 Z2310 45),Z5962,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z276,Z3578,(R (R Z7465 u16 16) u80 80),Z276⟩,⟨(R u92 Z1026 92),Z4450,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u92 Z1637 92),Z5173,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u49 Z2498 49),Z6254,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z402,Z3795,Z7808,Z402⟩,⟨Z1160,Z4735,Z1160,Z1160⟩,⟨(R Z1869 u99 99),Z5368,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R Z2652 u60 60),Z6558,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z555,Z4072,Z555,Z555⟩,⟨(R u93 Z1286 93),(R Z4850 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2178,(R (R Z5594 u56 56) u120 120),Z2178,Z2178⟩,⟨(R u124 Z3034 124),(R Z6853 u99 99),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3099 124),(R (R Z6944 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u92 Z599 92),Z4123,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1344 92),Z4914,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2222,(R (R Z5668 u56 56) u120 120),Z2222,Z2222⟩⟩,⟨⟨Z167,Z3452,(R (R Z7404 u16 16) u80 80),Z167⟩,⟨Z931,Z4292,Z931,Z931⟩,⟨(R u93 Z1496 93),Z5078,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),Z6046,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z329,Z3644,(R (R Z7487 u16 16) u80 80),Z329⟩,⟨Z1091,Z4527,Z1091,Z1091⟩,⟨(R Z1759 u102 102),Z5235,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2522,(R (R Z6334 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z477,Z3849,Z477,Z477⟩,⟨Z1192,Z4768,Z1192,Z1192⟩,⟨Z1950,Z5433,Z1950,Z1950⟩,⟨(R Z2759 u62 62),(R (R Z6716 u16 16) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 Z3274 63),(R (R Z7070 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z692 u16 16),Z4151,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1385 u28 28),(R (R Z4948 u56 56) u120 120),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2257,(R (R (R Z5721 u56 56) u102 102) u120 120),Z2257,Z2257⟩⟩,⟨⟨Z187,Z3496,(R (R (R Z7425 u16 16) u80 80) u99 99),Z187⟩,⟨Z981,Z4348,Z981,Z981⟩,⟨(R u93 Z1534 93),Z5109,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2421 109),Z6118,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z353,Z3712,Z7605,Z353⟩,⟨Z1121,(R Z4594 u102 102),Z1121,Z1121⟩,⟨Z1824,(R (R Z5264 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2554 113),Z6402,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z504,Z3923,Z504,Z504⟩,⟨Z1212,Z4793,Z1212,Z1212⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z5475 u102 102),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u113 Z2928 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3333,(R (R (R Z7193 u16 16) u80 80) u99 99),(R u65 Z69 65)⟩,⟨(R Z747 u16 16),Z4198,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u92 Z1445 92),(R Z4993 u102 102),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2283,(R Z5796 u102 102),Z2283,Z2283⟩⟩,⟨⟨Z255,Z3546,(R (R Z7452 u16 16) u80 80),Z255⟩,⟨Z1008,(R (R Z4408 u56 56) u120 120),Z1008,Z1008⟩,⟨(R u93 Z1582 93),Z5143,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2478,Z6194,Z2478,Z2478⟩⟩,⟨⟨Z380,Z3756,Z7743,Z380⟩,⟨Z1143,(R (R Z4659 u56 56) u120 120),Z1143,Z1143⟩,⟨Z1856,(R Z5318 u102 102),Z1856,Z1856⟩,⟨(R u49 Z2591 49),Z6474,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z531,(R (R Z4033 u56 56) u120 120),Z531,Z531⟩,⟨(R Z1249 u120 120),Z4821,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2151,(R (R Z5538 u56 56) u120 120),Z2151,Z2151⟩,⟨(R u126 (R u124 Z2985 124) 126),Z6819,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3390,(R (R Z7294 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4229,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1469 29),(R Z5024 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z5978,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z287,Z3595,(R (R Z7469 u16 16) u80 80),Z287⟩,⟨(R u92 Z1030 92),(R (R Z4456 u56 56) u120 120),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5183 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),Z6270,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3810,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1167,Z4739,Z1167,Z1167⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5376,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2663 124),(R Z6578 u99 99),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z560,Z4080,Z560,Z560⟩,⟨Z1304,(R Z4859 u102 102),Z1304,Z1304⟩,⟨Z2184,Z5603,Z2184,Z2184⟩,⟨(R u124 (R u92 Z3082 92) 124),Z6873,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u126 (R Z3206 u125 125) 126),Z6974,(R u65 Z24 65)⟩,⟨Z606,Z4132,Z606,Z606⟩,⟨(R u92 Z1349 92),Z4924,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R Z2239 u99 99),Z5687,(R Z2239 u99 99),(R Z2239 u99 99)⟩⟩,⟨⟨Z175,Z3458,(R (R Z7408 u16 16) u80 80),Z175⟩,⟨Z936,Z4316,Z936,Z936⟩,⟨(R u29 Z1502 29),Z5088,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2362 109),(R Z6066 u99 99),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u103 Z333 103),Z3651,Z7500,(R u103 Z333 103)⟩,⟨Z1102,Z4535,Z1102,Z1102⟩,⟨(R Z1763 u102 102),Z5240,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2526 49),(R (R Z6346 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z485,Z3857,Z485,Z485⟩,⟨Z1196,Z4772,Z1196,Z1196⟩,⟨(R u103 Z2013 103),Z5443,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R Z2783 u102 102) u120 120),Z6736,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3309 124),(R (R Z7078 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z696,Z4162,Z696,Z696⟩,⟨(R u92 Z1391 92),Z4959,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2269,Z5738,Z2269,Z2269⟩⟩,⟨⟨Z191,Z3505,(R (R Z7429 u16 16) u80 80),Z191⟩,⟨Z986,(R (R Z4355 u56 56) u120 120),Z986,Z986⟩,⟨(R u29 Z1554 29),(R Z5118 u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2456,Z6138,Z2456,Z2456⟩⟩,⟨⟨Z359,Z3718,(R Z7643 u99 99),Z359⟩,⟨Z1128,(R Z4603 u102 102),Z1128,Z1128⟩,⟨Z1828,(R Z5278 u102 102),Z1828,Z1828⟩,⟨(R u113 Z2558 113),Z6422,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z508,Z3979,Z508,Z508⟩,⟨(R Z1223 u56 56),Z4800,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2074,(R (R Z5490 u56 56) u120 120),Z2074,Z2074⟩,⟨Z2946,(R (R Z6787 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z88,Z3351,(R (R Z7197 u16 16) u80 80),Z88⟩,⟨Z769,Z4206,Z769,Z769⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R Z4998 u56 56) u120 120),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u124 Z2288 124),(R (R (R Z5803 u56 56) u102 102) u120 120),(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z263,Z3564,(R (R (R Z7457 u16 16) u80 80) u99 99),Z263⟩,⟨Z1018,Z4426,Z1018,Z1018⟩,⟨(R Z1604 u127 127),Z5151,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2485 u80 80),Z6214,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z386,Z3761,(R Z7769 u99 99),Z386⟩,⟨Z1147,(R (R Z4679 u56 56) u120 120),Z1147,Z1147⟩,⟨Z1860,Z5329,Z1860,Z1860⟩,⟨(R u113 Z2614 113),Z6490,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z542,Z4050,Z542,Z542⟩,⟨(R Z1253 u120 120),Z4831,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2158,(R (R (R Z5555 u56 56) u102 102) u120 120),Z2158,Z2158⟩,⟨(R u126 Z2991 126),Z6823,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3412,(R (R Z7300 u16 16) u80 80),(R Z139 u99 99)⟩,⟨Z894,Z4235,Z894,Z894⟩,⟨(R u29 Z1475 29),(R (R Z5038 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2321 109),Z5998,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z296 u102 102),Z3616,(R (R Z7473 u16 16) u80 80),(R Z296 u102 102)⟩,⟨Z1034,(R Z4478 u102 102),Z1034,Z1034⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5202,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3817,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1177,Z4744,Z1177,Z1177⟩,⟨Z1928,Z5397,Z1928,Z1928⟩,⟨(R u49 Z2682 49),Z6602,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z564,(R Z4087 u102 102),Z564,Z564⟩,⟨Z1325,(R (R Z4864 u56 56) u120 120),Z1325,Z1325⟩,⟨Z2188,(R (R Z5613 u56 56) u120 120),Z2188,Z2188⟩,⟨(R u124 (R u92 Z3087 92) 124),(R (R Z6902 u16 16) u80 80),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u63 Z3216 63),Z7012,(R u65 Z28 65)⟩,⟨Z618,Z4139,Z618,Z618⟩,⟨Z1360,Z4930,Z1360,Z1360⟩,⟨Z2243,(R (R Z5694 u56 56) u120 120),Z2243,Z2243⟩⟩,⟨⟨Z179,Z3464,(R (R (R Z7414 u16 16) u80 80) u99 99),Z179⟩,⟨Z960,Z4326,Z960,Z960⟩,⟨(R u29 Z1508 29),(R Z5093 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2386 45),Z6082,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z340,Z3675,Z7546,Z340⟩,⟨Z1112,(R Z4555 u102 102),Z1112,Z1112⟩,⟨Z1789,Z5251,Z1789,Z1789⟩,⟨(R u49 Z2530 49),(R Z6366 u99 99),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z492,Z3875,Z492,Z492⟩,⟨Z1200,Z4777,Z1200,Z1200⟩,⟨(R u103 Z2027 103),(R Z5455 u102 102),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6754,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3320,Z7110,(R u1 Z45 1)⟩,⟨(R Z719 u80 80),Z4167,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1400,Z4973,Z1400,Z1400⟩,⟨(R u124 Z2274 124),(R Z5756 u102 102),(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3527,(R (R Z7433 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z992,Z4378,Z992,Z992⟩,⟨(R u29 Z1564 29),(R Z5129 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2460 u16 16),Z6154,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨Z366,Z3726,Z7661,Z366⟩,⟨Z1134,Z4649,Z1134,Z1134⟩,⟨Z1832,Z5293,Z1832,Z1832⟩,⟨(R u49 Z2577 49),Z6438,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z512,Z3992,Z512,Z512⟩,⟨Z1230,Z4806,Z1230,Z1230⟩,⟨(R u109 Z2110 109),Z5521,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2971 u62 62),(R (R Z6792 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3357,(R (R Z7201 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R Z774 u80 80),Z4212,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u124 (R u92 Z1454 92) 124),Z5006,(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u45 Z2299 45),(R (R Z5843 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z268,Z3570,(R (R Z7461 u16 16) u80 80),Z268⟩,⟨Z1022,Z4442,Z1022,Z1022⟩,⟨(R (R Z1629 u16 16) u28 28),(R Z5159 u102 102),(R (R Z1629 u16 16) u28 28),(R (R Z1629 u16 16) u28 28)⟩,⟨(R u49 Z2491 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z395,Z3765,Z7797,Z395⟩,⟨Z1152,(R (R Z4695 u56 56) u120 120),Z1152,Z1152⟩,⟨(R Z1865 u99 99),Z5345,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2644,Z6542,Z2644,Z2644⟩⟩,⟨⟨Z547,Z4062,Z547,Z547⟩,⟨(R u29 Z1261 29),Z4842,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2162,Z5572,Z2162,Z2162⟩,⟨(R Z3023 u60 60),Z6842,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨Z159,Z3427,(R (R Z7306 u16 16) u80 80),Z159⟩,⟨Z908,Z4254,Z908,Z908⟩,⟨(R u93 Z1485 93),Z5062,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6014,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z300,Z3620,(R (R Z7478 u16 16) u80 80),Z300⟩,⟨(R u29 Z1044 29),Z4495,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1723,Z5211,Z1723,Z1723⟩,⟨(R u113 Z2513 113),(R (R (R Z6313 u16 16) u80 80) u99 99),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z459,Z3824,Z459,Z459⟩,⟨Z1181,Z4753,Z1181,Z1181⟩,⟨Z1937,(R (R Z5404 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u113 Z2719 113),Z6642,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z574,Z4099,Z574,Z574⟩,⟨(R Z1330 u28 28),(R (R Z4890 u56 56) u120 120),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2198,(R (R Z5639 u56 56) u120 120),Z2198,Z2198⟩,⟨(R u124 (R u92 Z3091 92) 124),(R (R Z6932 u16 16) u80 80),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37784 ok37784)
