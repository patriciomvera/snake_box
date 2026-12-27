import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s39382 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 9002839860469435924516) (lf 57349)) (node (lf 59926403964965) (lf 112155286855744) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333745161) (lf 1144008871808335916) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781959) (lf 101166881923128) (lf 16577781959) (lf 16577781959))) (node (node (lf 1122313) (lf 3547567) (lf 1044936280431722552) (lf 1122313)) (node (lf 16308936883) (lf 1144031961552699459) (lf 16308936883) (lf 16308936883)) (node (lf 1504262754050588742) (lf 98962489475124) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 9298240007367613317292) (lf 1130537662861443182) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1543675923) (lf 3408249) (lf 1153035866970128452) (lf 1543675923)) (node (lf 35737953558581) (lf 963870381587218448) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 1080980466318344256) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 1062946278478807052) (lf 16443662515) (lf 16443662515))) (node (node (lf 319523) (lf 13086752808) (lf 319523) (lf 319523)) (node (lf 175926223028284) (lf 1144014369366392872) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401323098192) (lf 1130531058946473992) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 7047159865) (lf 1153056754067488782) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1335435) (lf 3490065) (lf 1098968476817227812) (lf 1335435)) (node (lf 103915728511117) (lf 138549404860480) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044949476249747592) (lf 9298239971626505338924) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 128108541542600) (lf 138001058037816) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5033287691) (lf 3457359) (lf 114361021169744) (lf 5033287691)) (node (lf 101716973740181) (lf 94560953106448) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535388905489) (lf 963869282746941492) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203773485231) (lf 8560027915313891016712) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14295408787) (lf 3408255) (lf 1098992666073038928) (lf 14295408787)) (node (lf 1007677) (lf 109957605818384) (lf 1007677) (lf 1007677)) (node (lf 135804116066455) (lf 9371864833728054919240) (lf 135804116066455) (lf 135804116066455)) (node (lf 134706483601589) (lf 6789077437138304417806) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 125906229502117) (lf 954857689941966892) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 954875276826345512) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990887) (lf 1130533258238197772) (lf 1990887) (lf 1990887)) (node (lf 68727329366077) (lf 1153055654958497812) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 9463472261) (lf 3309861) (lf 7674674288259443916838) (lf 9463472261)) (node (lf 11142328850567594852366) (lf 954875276826345507) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535388872717) (lf 1080959575597252654) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478797) (lf 140754334285892) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 81000834017446539126980612) (lf 3539291) (lf 140753864360052) (lf 81000834017446539126980612)) (node (lf 9002857884217955877012) (lf 900814488306286608) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 1144014369366474806) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792527921232) (lf 7674674271766769500168) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 5838659591) (lf 4496818192) (lf 140753863868504) (lf 5838659591)) (node (lf 1126004373065187498) (lf 1080981565829988368) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 761931) (lf 9371909871923351961676) (lf 761931) (lf 761931)) (node (lf 8523800663) (lf 9076545759876487626766) (lf 8523800663) (lf 8523800663))) (node (node (lf 127005338427527) (lf 95668451147822) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630279) (lf 1144052852273938472) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 140754333843470) (lf 7315693605) (lf 7315693605)) (node (lf 1720444884832075838) (lf 891809493309505558) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1543626759) (lf 3391797) (lf 9002947947960004640806) (lf 1543626759)) (node (lf 8781442908838841073806) (lf 1144026463994478659) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323533) (lf 9298122879135705120814) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 140754334384208) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 122891) (lf 3342697) (lf 1107986671322464312) (lf 122891)) (node (lf 105015777091751) (lf 1080959575597105168) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632900) (lf 1144014369366736950) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057660081) (lf 1153035862943596552) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1220745) (lf 13087014928) (lf 1220745) (lf 1220745)) (node (lf 4362592303) (lf 954858784151683112) (lf 4362592303) (lf 4362592303)) (node (lf 6510321749) (lf 1144031961552781398) (lf 6510321749) (lf 6510321749)) (node (lf 135805189939383) (lf 8781478919489890746382) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 57728185999369) (lf 1135006073083625524) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 8855247897879028072492) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 1130531059885998102) (lf 7449944167) (lf 7449944167)) (node (lf 141304291885296) (lf 792724804888477732) (lf 141304291885296) (lf 141304291885296))))) (node (node (node (node (lf 548871) (lf 3178761) (lf 7674737337554715590692) (lf 548871)) (node (lf 11068316684945203691532) (lf 116553870237760) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 110514274869385) (lf 7896125292435443646508) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 138002669371472) (lf 1908841) (lf 1908841))) (node (node (lf 40134926016521) (lf 3260741) (lf 1107986675215024184) (lf 40134926016521)) (node (lf 1482805) (lf 131954482479200) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 7822320306140008218676) (lf 1712209) (lf 1712209)) (node (lf 69826572574767) (lf 140753863925876) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013723795) (lf 3539321) (lf 1153049061109858372) (lf 12013723795)) (node (lf 4362543159) (lf 1144014369366392848) (lf 4362543159) (lf 4362543159)) (node (lf 47834326425623) (lf 1080981565829988416) (lf 47834326425623) (lf 47834326425623)) (node (lf 9224480056519836713138) (lf 9002839847275296391180) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1368227) (lf 112163272884264) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 117653516058664) (lf 581699) (lf 581699)) (node (lf 843877) (lf 1130538755527983112) (lf 843877) (lf 843877)) (node (lf 13872483031964266987576) (lf 828759098391986196) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 1153055656032239652) (lf 7158066364012550996100)) (node (lf 6936768500368374268044) (lf 139646432993344) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5167996939) (lf 9297969756748374245422) (lf 5167996939) (lf 5167996939)) (node (lf 7449960523) (lf 1130537659237564472) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624254603) (lf 3391829) (lf 1107999869354557520) (lf 13624254603)) (node (lf 103916265447589) (lf 109955994943504) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192777) (lf 1135006070466150452) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317913796782) (lf 7674593206973476683784) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1482901) (lf 3539327) (lf 9076843033735778336848) (lf 1482901)) (node (lf 417835) (lf 954875276826345488) (lf 417835) (lf 417835)) (node (lf 1108003719927611542) (lf 1080973869248675912) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 134705544077493) (lf 675618015336906766) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1026919682161262724) (lf 94564442988588) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747322053) (lf 1135019264605519912) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 140754333827084) (lf 1925315) (lf 1925315)) (node (lf 14020088513050138345532) (lf 6789149499130388987926) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 10000375941) (lf 3309863) (lf 9076626837863919976486) (lf 10000375941)) (node (lf 105015240155303) (lf 963882476215304259) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114947140) (lf 9298059828740921819182) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930637) (lf 1130533262130511942) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552835723) (lf 3440993) (lf 882806687940509752) (lf 112711552835723)) (node (lf 31339772698647) (lf 94564442800144) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309199059) (lf 7822338321638029361206) (lf 16309199059) (lf 16309199059)) (node (lf 132507192107185) (lf 1153022668803866632) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14429642899) (lf 112161125400592) (lf 1153055660595642472) (lf 14429642899)) (node (lf 8389140541) (lf 138546787385360) (lf 8389140541) (lf 8389140541)) (node (lf 1827037) (lf 9372026965513663807564) (lf 1827037) (lf 1827037)) (node (lf 7986667575) (lf 891809492772634638) (lf 7986667575) (lf 7986667575))) (node (node (lf 1035923583015338118) (lf 1144009973803499566) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118210990497927) (lf 7822203208151649861676) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906709733) (lf 1130512368053829652) (lf 15906709733) (lf 15906709733)) (node (lf 141304358887647) (lf 1071953478404653078) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4765048839) (lf 3522871) (lf 1062940778773020710) (lf 4765048839)) (node (lf 132503030849709) (lf 116554675683395) (lf 132503030849709) (lf 132503030849709)) (node (lf 8117504253868195217548) (lf 9298239972726016966702) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091597) (lf 138005084799064) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9597698182) (lf 3309933) (lf 9076861034940148318264) (lf 9597698182)) (node (lf 135802102669463) (lf 98960341893136) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400518164) (lf 963880277192015936) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141303419117745) (lf 9076861008551869251592) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 101165137297544) (lf 138546786885648) (lf 101165137297544) (lf 101165137297544)) (node (lf 516151) (lf 98960341893160) (lf 516151) (lf 516151)) (node (lf 8389369941) (lf 1144052852273938528) (lf 8389369941) (lf 8389369941)) (node (lf 1112522164304265398) (lf 8560181040999756775438) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3154485291) (lf 107214598045750) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745223) (lf 7379517379178834346028) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927751) (lf 138000521805862) (lf 7449927751) (lf 7449927751)) (node (lf 17249042672) (lf 8560036937906308562980) (lf 17249042672) (lf 17249042672))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 8560226089090658467876) (lf 1204357)) (node (lf 11068532865973856010252) (lf 117660831105088) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107132035269) (lf 9298113870836938735660) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584161833) (lf 138004682637422) (lf 7584161833) (lf 7584161833))) (node (node (lf 9740205152082650513412) (lf 3211591) (lf 1044942877501489220) (lf 9740205152082650513412)) (node (lf 64325255864341) (lf 139648916504672) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223433) (lf 918833286473154612) (lf 6510223433) (lf 6510223433)) (node (lf 7449960495) (lf 5534662808028219293704) (lf 7449960495) (lf 7449960495))) (node (node (lf 46732801122309) (lf 3391869) (lf 8560226107782356140102) (lf 46732801122309)) (node (lf 3825639465) (lf 117653516058640) (lf 3825639465) (lf 3825639465)) (node (lf 12617969311018801217558) (lf 138546787385408) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 8389566549) (lf 1098955282677694476) (lf 8389566549) (lf 8389566549))) (node (node (lf 29140078370853) (lf 131954482479144) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 139646432968744) (lf 1630403) (lf 1630403)) (node (lf 843811) (lf 1130494775330652172) (lf 843811) (lf 843811)) (node (lf 1040507) (lf 1098975076034707476) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483101701) (lf 3359007) (lf 936845490657034278) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 954873085252239432) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 819750796135940142) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 1130517868833275972) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 3359063) (lf 134152230699096) (lf 1155085)) (node (lf 134702591025301) (lf 6442778640) (lf 134702591025301) (lf 134702591025301)) (node (lf 101553901350691461164236816) (lf 9372080995515052818484) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1974385) (lf 828759097586679816) (lf 1974385) (lf 1974385))) (node (node (lf 14295670933) (lf 94562496643088) (lf 1153052360450097232) (lf 14295670933)) (node (lf 1548459) (lf 1135019264605519888) (lf 1548459) (lf 1548459)) (node (lf 53332287348809) (lf 7896161338824648720460) (lf 53332287348809) (lf 53332287348809)) (node (lf 1103514964915290292) (lf 7674584203072756809742) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 30239724216359) (lf 1144021519279570988) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111478853765) (lf 1080980466318344232) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 1130511268139532302) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304224653533) (lf 747680007421476886) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13221666949) (lf 3375405) (lf 8560172046994641551398) (lf 13221666949)) (node (lf 131404458762415) (lf 1080976068271767587) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939109294114897932) (lf 8855355985369596788782) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 140754334302278) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891447050372) (lf 3539297) (lf 8560181064089500958776) (lf 918828891447050372)) (node (lf 65424633258007) (lf 810743593928343568) (lf 65424633258007) (lf 65424633258007)) (node (lf 16309182611) (lf 9298077847537477845046) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363537) (lf 8560172030501967134728) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 118209782145171) (lf 116553870237712) (lf 1153056760912593012) (lf 118209782145171)) (node (lf 12685058221) (lf 1144052852273938448) (lf 12685058221) (lf 12685058221)) (node (lf 1827027) (lf 1080980466318442580) (lf 1827027) (lf 1827027)) (node (lf 69826975162455) (lf 1062946278613024782) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 22542605918217) (lf 107214463828020) (lf 22542605918217) (lf 22542605918217)) (node (lf 963880284776317062) (lf 9297942734051098345516) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443613413) (lf 1130533258775068692) (lf 16443613413) (lf 16443613413)) (node (lf 140204310388927) (lf 7674737329858134196246) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13355786375) (lf 3506491) (lf 9076843010646034153510) (lf 13355786375)) (node (lf 131953275027628) (lf 1135023667417153620) (lf 131953275027628) (lf 131953275027628)) (node (lf 8707854109071898083468) (lf 7379517383576880857140) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590573) (lf 1130534363923857512) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9346855575561) (lf 3375473) (lf 1153055657374416952) (lf 9346855575561)) (node (lf 135801968320663) (lf 98962489376784) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 954875276826345536) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445818464107209818288) (lf 792716007184711692) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1810573) (lf 139646432731152) (lf 1810573) (lf 1810573)) (node (lf 1040447) (lf 98962489376808) (lf 1040447) (lf 1040447)) (node (lf 1810645) (lf 1130484879457419272) (lf 1810645) (lf 1810645)) (node (lf 7986913369) (lf 8560226076996030562318) (lf 7986913369) (lf 7986913369))) (node (node (lf 11611234443) (lf 100062001127478) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 819749696624312364) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 1130517866820010022) (lf 6912794663) (lf 6912794663)) (node (lf 3219847) (lf 936845490522816548) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 3375377) (lf 9076734923155465437220) (lf 1204359)) (node (lf 130303739125901) (lf 13087014976) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044949476249747652) (lf 9371909854331165917228) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132506789388489) (lf 1130511270958104632) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13490004101) (lf 3490121) (lf 1044943977013116998) (lf 13490004101)) (node (lf 93091568025198314593337364) (lf 1144046257687216240) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223377) (lf 954862083492184116) (lf 6510223377) (lf 6510223377)) (node (lf 132507192090799) (lf 792723703497785352) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10182981059645083369476) (lf 3506557) (lf 9076861042636729712710) (lf 10182981059645083369476)) (node (lf 12416630964) (lf 139646432968720) (lf 12416630964) (lf 12416630964)) (node (lf 135804116164759) (lf 1144052852273938496) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329300533) (lf 1153055654421626892) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 88255274378863047984037892) (lf 139651063988264) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 109957605818408) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 1130512367516958732) (lf 1990885) (lf 1990885)) (node (lf 2089211) (lf 9002839851673342902292) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 1107982276497424422) (lf 4630618117)) (node (lf 61026049777679) (lf 1135017065582231619) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921925) (lf 918829986595995694) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 1130533261996294212) (lf 1941613) (lf 1941613))) (node (node (lf 24740152582149) (lf 3359067) (lf 1108013063494090856) (lf 24740152582149)) (node (lf 6936804533563976614036) (lf 783720896249823248) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16107839692) (lf 963870381587300406) (lf 16107839692) (lf 16107839692)) (node (lf 62129722695761) (lf 1098975075229401096) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1237015) (lf 98960543219728) (lf 1108015258624950360) (lf 1237015)) (node (lf 2056383) (lf 1080980466318344208) (lf 2056383) (lf 2056383)) (node (lf 5973385289) (lf 9371900864724097204300) (lf 5973385289) (lf 5973385289)) (node (lf 8523800691) (lf 7305658328797149446158) (lf 8523800691) (lf 8523800691))) (node (node (lf 88859811120682653817520134) (lf 95668450885678) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172896167502018) (lf 1080981565829988392) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 1130531059349127182) (lf 7047258181) (lf 7047258181)) (node (lf 9445872513899808129212) (lf 9076545764274534137878) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1006706695) (lf 3457327) (lf 9076689888258703278118) (lf 1006706695)) (node (lf 105015105872015) (lf 1135019267223158860) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871693) (lf 954858784957300782) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873101) (lf 1130533262801600592) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3154255887) (lf 3309923) (lf 9076734934150581715000) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 918829986595848208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133264076821) (lf 9371900852629469298742) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507057856721) (lf 8560181037701221892104) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12416376981) (lf 117660831105040) (lf 12416376981) (lf 12416376981)) (node (lf 16980091053) (lf 94564442800168) (lf 16980091053) (lf 16980091053)) (node (lf 2056403) (lf 9372026969911710318676) (lf 2056403) (lf 2056403)) (node (lf 135805995245751) (lf 140749300678670) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 57727112241161) (lf 963869282075697204) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 7527082324569524437036) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 1130494776001740822) (lf 16443547813) (lf 16443547813)) (node (lf 9445881521099197104318) (lf 140747555405846) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11208417415) (lf 3440961) (lf 882806693846089784) (lf 11208417415)) (node (lf 3691421747) (lf 1080981565829988419) (lf 3691421747) (lf 3691421747)) (node (lf 7449747471) (lf 900818886352961588) (lf 7449747471) (lf 7449747471)) (node (lf 9298240007368016167084) (lf 1130534364192292972) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1224988445433233416) (lf 3539313) (lf 8560181070686570725444) (lf 1224988445433233416)) (node (lf 9076626847213796245654) (lf 100059853537296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653364884) (lf 1135019264605519936) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986913395) (lf 6789149493632830849036) (lf 7986913395) (lf 7986913395))) (node (node (lf 19193643030) (lf 94568939094056) (lf 19193643030) (lf 19193643030)) (node (lf 139650796011694) (lf 918834384642424872) (lf 139650796011694) (lf 139650796011694)) (node (lf 17114587351) (lf 1130511267736879112) (lf 17114587351) (lf 17114587351)) (node (lf 7986683961) (lf 1153049057485979662) (lf 7986683961) (lf 7986683961))) (node (node (lf 15771984011) (lf 1144014369366499382) (lf 15771984011) (lf 15771984011)) (node (lf 57729259970569) (lf 963864884029161516) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 1130534359494672422) (lf 15638257831) (lf 15638257831)) (node (lf 3293443) (lf 140749300858916) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 1153022670682914852) (lf 155653)) (node (lf 59926403964941) (lf 112163272884288) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754527527676485877768) (lf 900814489917128748) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 138001058758712) (lf 16577781927) (lf 16577781927))) (node (node (lf 22541129293831) (lf 3178821) (lf 1062950678941237304) (lf 22541129293831)) (node (lf 12282388627) (lf 1144031966183538774) (lf 12282388627) (lf 12282388627)) (node (lf 1504246260973486094) (lf 1080962874132135988) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 1957999) (lf 1130538762373087342) (lf 1957999) (lf 1957999))) (node (node (lf 3422740499) (lf 3424633) (lf 1044942872669519940) (lf 3422740499)) (node (lf 31339772813353) (lf 100062001020944) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426915254343) (lf 1135023662652096576) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880275) (lf 140749300662284) (lf 16577880275) (lf 16577880275))) (node (node (lf 352291) (lf 109964249595944) (lf 352291) (lf 352291)) (node (lf 175926223028280) (lf 109955995140136) (lf 175926223028280) (lf 175926223028280)) (node (lf 193520556802136) (lf 1130533257969762312) (lf 193520556802136) (lf 193520556802136)) (node (lf 1693418338862825560) (lf 792716007721582612) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1597579) (lf 3522833) (lf 140748494929956) (lf 1597579)) (node (lf 130304007577741) (lf 138546787147840) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044949476249731208) (lf 810743594733699118) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131957033582792) (lf 1130531062167699512) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 9814001136676590682123) (lf 3539279) (lf 1044949474571255888) (lf 9814001136676590682123)) (node (lf 134702591025331) (lf 98959536488464) (lf 134702591025331) (lf 134702591025331)) (node (lf 62128917192781) (lf 9298122882434240004148) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773452463) (lf 1153011673687425032) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295408787) (lf 3441023) (lf 1107999865461997648) (lf 14295408787)) (node (lf 516147) (lf 1080973869248479248) (lf 516147) (lf 516147)) (node (lf 1108007568553951430) (lf 954873078608461896) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664461525) (lf 7231799294908138962958) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 810742502000967812) (lf 954857684640227372) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681079912863791333380) (lf 963882476215304232) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 1130534357749841932) (lf 1892547) (lf 1892547)) (node (lf 14020088513050675347548) (lf 792723704437309462) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10000343173) (lf 3162407) (lf 828753596807315494) (lf 10000343173)) (node (lf 11142328850567594819598) (lf 954875282128011340) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928820162573) (lf 1135002771931004974) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478765) (lf 1130517868967493702) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9887797121270128132100) (lf 3318163) (lf 140753998577782) (lf 9887797121270128132100)) (node (lf 9002857885867424645268) (lf 918828887084204048) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7718215763) (lf 900819987475267638) (lf 7718215763) (lf 7718215763)) (node (lf 132507192107241) (lf 828737104132898824) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838921751) (lf 13086752784) (lf 140753998102616) (lf 5838921751)) (node (lf 1548349) (lf 1135024762163740688) (lf 1548349) (lf 1548349)) (node (lf 1007709) (lf 1080976068271931468) (lf 1007709) (lf 1007709)) (node (lf 8523800631) (lf 1153012773601722382) (lf 8523800631) (lf 8523800631))) (node (node (lf 127005875298439) (lf 107214061436974) (lf 127005875298439) (lf 127005875298439)) (node (lf 5839069255) (lf 6641611587432091074604) (lf 5839069255) (lf 5839069255)) (node (lf 7852564549) (lf 1130494775867523092) (lf 7852564549) (lf 7852564549)) (node (lf 14093884496544902529086) (lf 936845489583292438) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 2617368583) (lf 3424565) (lf 9076734924254977064998) (lf 2617368583)) (node (lf 8781505959783715651726) (lf 1144026468625399884) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121509793800333) (lf 1080959575597514798) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091621) (lf 138004279394392) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 122887) (lf 3391851) (lf 140749837107256) (lf 122887)) (node (lf 135802505339063) (lf 1135002771930857488) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762089264516544363790356) (lf 9298239977124063477814) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419314385) (lf 1044909887320686600) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1515669) (lf 131952334995472) (lf 1515669) (lf 1515669)) (node (lf 532543) (lf 95663954444328) (lf 532543) (lf 532543)) (node (lf 6510321741) (lf 9298239994716249522262) (lf 6510321741) (lf 6510321741)) (node (lf 1144050111280365782) (lf 1153022669206519822) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10920940896786378440740) (lf 1144013272338382900) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 48933703852103) (lf 9297969755648862617644) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274567) (lf 1130537656955863062) (lf 7047274567) (lf 7047274567)) (node (lf 17249059068) (lf 6789149506826970382372) (lf 17249059068) (lf 17249059068))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 891802892078989348) (lf 77978150488493595035746308)) (node (lf 11068532865973856059428) (lf 116561319460928) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035271) (lf 9298077842039919706156) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584161893) (lf 16845766744) (lf 7584161893) (lf 7584161893))) (node (node (lf 9740061023700435124228) (lf 3293509) (lf 140749837828152) (lf 9740061023700435124228)) (node (lf 29140480991253) (lf 138549404860512) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510223437) (lf 900818887963639860) (lf 6510223437) (lf 6510223437)) (node (lf 7584210991) (lf 140754334679156) (lf 7584210991) (lf 7584210991))) (node (node (lf 945853788350218387) (lf 3187075) (lf 9076861041537218084932) (lf 945853788350218387)) (node (lf 3825655849) (lf 109955995140112) (lf 3825655849) (lf 3825655849)) (node (lf 65426781003799) (lf 1135024762163740736) (lf 65426781003799) (lf 65426781003799)) (node (lf 2007157) (lf 1153022669072302092) (lf 2007157) (lf 2007157))) (node (node (lf 1400995) (lf 116561319460904) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 6442975272) (lf 614467) (lf 614467)) (node (lf 827459) (lf 140754333794312) (lf 827459) (lf 827459)) (node (lf 1693418338057388088) (lf 891809493175287828) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 1089541) (lf 3162391) (lf 828759099599945766) (lf 1089541)) (node (lf 8707709976289488486564) (lf 139651063988288) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 876619) (lf 819750793988456494) (lf 876619) (lf 876619)) (node (lf 109412288176133265261412394) (lf 1130538758749208632) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 11476787339) (lf 3424597) (lf 140751448440912) (lf 11476787339)) (node (lf 134702859493557) (lf 112155286634512) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750363153) (lf 1144013269855109172) (lf 53331750363153) (lf 53331750363153)) (node (lf 1144046262788374702) (lf 747672310840082440) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1745045) (lf 10939072528) (lf 1153049061915164752) (lf 1745045)) (node (lf 11585104751533025017898) (lf 963882476215304208) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1108007568553853078) (lf 1135017065582428232) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1135041812513980628) (lf 8559964868217642598414) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8412526040113556504708) (lf 107213927219244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 1144026463994478632) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 1130494775464869902) (lf 1925283) (lf 1925283)) (node (lf 114852565098911132447113276) (lf 7231871356900223533078) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074117765) (lf 3326247) (lf 1153022670817132582) (lf 11074117765)) (node (lf 97318524477583) (lf 112161125564492) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344237589254090412032012) (lf 7822338317239982850094) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930605) (lf 1130534361642156102) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11610988677) (lf 3473761) (lf 8560172056890246201400) (lf 11610988677)) (node (lf 65424767508519) (lf 1080958476085461008) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916691) (lf 7896125297933001785398) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363561) (lf 7305793433487435923464) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12282159239) (lf 112155286855696) (lf 9076870070726705397868) (lf 12282159239)) (node (lf 4094074925) (lf 139646433230864) (lf 4094074925) (lf 4094074925)) (node (lf 1810643) (lf 9372081008709192351820) (lf 1810643) (lf 1810643)) (node (lf 69826975260759) (lf 936845489046421518) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1035927981061849222) (lf 819754099167117364) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127007083520135) (lf 7895990184446622285868) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443580645) (lf 1130517865612050452) (lf 16443580645) (lf 16443580645)) (node (lf 141304358887615) (lf 1098975076168925206) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 9597689991) (lf 3277113) (lf 1107976775717814310) (lf 9597689991)) (node (lf 11879694508) (lf 116561319559252) (lf 11879694508) (lf 11879694508)) (node (lf 8707800064226900869260) (lf 9372026949020989390894) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091565) (lf 138005219033176) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95667109314694) (lf 3211631) (lf 1153051259327840312) (lf 95667109314694)) (node (lf 135801968418983) (lf 918833285130780688) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470319301) (lf 109957605818432) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445818464107210014928) (lf 1153055654153191432) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1220749) (lf 138549404860432) (lf 1220749) (lf 1220749)) (node (lf 8523341879) (lf 900818886352863272) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 9372081028500401651824) (lf 8389369933) (lf 8389369933)) (node (lf 1144050110474928310) (lf 9002902898769591320590) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 3020251147) (lf 900827140072210486) (lf 3020251147) (lf 3020251147)) (node (lf 48933166964745) (lf 7527091331768779194412) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927719) (lf 1130504672680280102) (lf 7449927719) (lf 7449927719)) (node (lf 3162371) (lf 1153012775078117412) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3522827) (lf 8707800041680603316260) (lf 1335429)) (node (lf 97318390292645) (lf 6442975267) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 9371900847131911159852) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047028777) (lf 138005085290612) (lf 7047028777) (lf 7047028777))) (node (node (lf 9740205152083120300038) (lf 3260743) (lf 140750643134532) (lf 9740205152083120300038)) (node (lf 64324987297813) (lf 139646433230915) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965257) (lf 8855355988668131672116) (lf 7583965257) (lf 7583965257)) (node (lf 8523735087) (lf 792711608869699592) (lf 8523735087) (lf 8523735087))) (node (node (lf 1243022085866012676) (lf 3416479) (lf 1153035867104346182) (lf 1243022085866012676)) (node (lf 4362543145) (lf 6442975248) (lf 4362543145) (lf 4362543145)) (node (lf 12618104419557713788950) (lf 139646433230912) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8389566517) (lf 140746884317196) (lf 8389566517) (lf 8389566517))) (node (node (lf 29140078338053) (lf 138549404860456) (lf 29140078338053) (lf 29140078338053)) (node (lf 1663171) (lf 918844280247222312) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 138000521592844) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007731) (lf 140749300727828) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4630585349) (lf 3408159) (lf 96768164036646) (lf 4630585349)) (node (lf 8707709976289488437388) (lf 963880277192015939) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15772246155) (lf 8855256906177794457646) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 107760394633284) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740152582155) (lf 3424599) (lf 135251742343256) (lf 24740152582155)) (node (lf 103915996881045) (lf 131948911853584) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178579145) (lf 900819985864589366) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946281) (lf 936845488643768328) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12147925125) (lf 107213926793232) (lf 1153055658985029712) (lf 12147925125)) (node (lf 2056381) (lf 1144026463994478608) (lf 2056381) (lf 2056381)) (node (lf 6510288983) (lf 954875277631717452) (lf 6510288983) (lf 6510288983)) (node (lf 9298262528114529304756) (lf 1153011674090078222) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 56628540153895) (lf 810743601377476654) (lf 56628540153895) (lf 56628540153895)) (node (lf 125907571875973) (lf 1135023662652096552) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 1130512367651176462) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345131228) (lf 8560036930209727168534) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221798021) (lf 3391789) (lf 7674737338654227218470) (lf 13221798021)) (node (lf 131403519221903) (lf 1080976071694614604) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082885) (lf 9298077843139431333934) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016824881924623630630988) (lf 114357464399952) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1171471) (lf 3162467) (lf 936849883469054008) (lf 1171471)) (node (lf 65424633159703) (lf 819750793317302288) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 954863183003811894) (lf 1744981) (lf 1744981)) (node (lf 141303419363505) (lf 1153029265873731592) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 963870385950048390) (lf 116561319460880) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548469) (lf 94562295316520) (lf 1548469) (lf 1548469)) (node (lf 1827019) (lf 1135023662652194900) (lf 1827019) (lf 1827019)) (node (lf 69826975031351) (lf 1071953477867782158) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 57727112241189) (lf 918833290969448500) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035937878814244998) (lf 9371729710346070769708) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676933) (lf 1130534358286712852) (lf 15906676933) (lf 15906676933)) (node (lf 9445881521099734106334) (lf 1153030366324899862) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 1153049059096592422) (lf 10134610055)) (node (lf 16107577518) (lf 1144030864524427348) (lf 16107577518) (lf 16107577518)) (node (lf 5436432399) (lf 7527091336166825705524) (lf 5436432399) (lf 5436432399)) (node (lf 130307497500845) (lf 1130537662458789992) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44531361898509) (lf 3408241) (lf 1153056756886061112) (lf 44531361898509)) (node (lf 7010591510958326464662) (lf 1080962874132037648) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 963882476215304256) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818464106941382832) (lf 792723703766220812) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 120958896734348) (lf 139648916504592) (lf 120958896734348) (lf 120958896734348)) (node (lf 12819292335) (lf 1080962874132037672) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 1130494775062216712) (lf 16980353229) (lf 16980353229)) (node (lf 7986913337) (lf 9002947934765865107470) (lf 7986913337) (lf 7986913337))) (node (node (lf 15772000427) (lf 1080971125167358006) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 900814488306450476) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 137999850078246) (lf 16040927463) (lf 16040927463)) (node (lf 3252619) (lf 96768029818916) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335431) (lf 3408145) (lf 1153035864822644772) (lf 1335431)) (node (lf 103915728511141) (lf 131952334995520) (lf 103915728511141) (lf 103915728511141)) (node (lf 936859236700815496) (lf 1080958476085887020) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1080992019110461640) (lf 1130512370469748792) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 109960357789828) (lf 3391821) (lf 1098987172541661254) (lf 109960357789828)) (node (lf 93091568025196665124454420) (lf 1144046259834699888) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7583965201) (lf 8855392017465150701620) (lf 7583965201) (lf 7583965201)) (node (lf 140203907735783) (lf 6789140484234552836104) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1243039680132456452) (lf 3539325) (lf 1153056757825585222) (lf 1243039680132456452)) (node (lf 516157) (lf 918844280247222288) (lf 516157) (lf 516157)) (node (lf 135804653068487) (lf 7822338331533634011208) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329169461) (lf 792714907807285262) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88255274414891845003001860) (lf 810742501865848876) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042086981) (lf 1080973869248479272) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876163) (lf 1130517865075179532) (lf 1876163) (lf 1876163)) (node (lf 2056435) (lf 1153035863748902932) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 140749300875302) (lf 2483200005)) (node (lf 11142112669538808283150) (lf 1135017070347386952) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928551710789) (lf 954858784151830574) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930667) (lf 1130534361507938372) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 42332338626565) (lf 3391835) (lf 140753059053672) (lf 42332338626565)) (node (lf 9002857885867424759972) (lf 810742494416699408) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16107839688) (lf 100062001102902) (lf 16107839688) (lf 16107839688)) (node (lf 1657386792662171752) (lf 140749300629512) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3691175955) (lf 100066497314832) (lf 140753326932056) (lf 3691175955)) (node (lf 1466539) (lf 1135023662652096528) (lf 1466539) (lf 1466539)) (node (lf 6510288969) (lf 963882476886474828) (lf 6510288969) (lf 6510288969)) (node (lf 7986896983) (lf 7674593210272011567118) (lf 7986896983) (lf 7986896983))) (node (node (lf 88859811120685952352403462) (lf 107214061174830) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 131948912312360) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 1130533258372415502) (lf 7047258149) (lf 7047258149)) (node (lf 9335178535360133824700) (lf 1153012774138593302) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1543577607) (lf 3506479) (lf 1153030367398641702) (lf 1543577607)) (node (lf 131403384938639) (lf 1135019264605519939) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510062301381) (lf 8855392014166615818286) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057873069) (lf 1130534362313244752) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 139279) (lf 3178857) (lf 1153035866164822072) (lf 139279)) (node (lf 93696104730988573316399126) (lf 954858784151683088) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64327403610181) (lf 9298122883533751631926) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507057856689) (lf 1153030365385375752) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1237129) (lf 6442737680) (lf 1237129) (lf 1237129)) (node (lf 2072765) (lf 1080958476085461032) (lf 2072765) (lf 2072765)) (node (lf 2056395) (lf 9372081013107238862932) (lf 2056395) (lf 2056395)) (node (lf 140204310323415) (lf 7305739393590442262542) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 31338833158153) (lf 98966986031156) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 7822230229749414133804) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 138000521674774) (lf 15369543845) (lf 15369543845)) (node (lf 9408965512754617893054) (lf 9076861016248450646038) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355901063) (lf 3473729) (lf 891813893100847160) (lf 13355901063)) (node (lf 7717969971) (lf 1080981571400237142) (lf 7717969971) (lf 7717969971)) (node (lf 7449698375) (lf 918833285130879028) (lf 7449698375) (lf 7449698375)) (node (lf 8855504637150434525356) (lf 1130537662727225452) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1225023080250851340) (lf 3506547) (lf 1153030369411907652) (lf 1225023080250851340)) (node (lf 9076653869361651826838) (lf 900819985864507408) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098995421161226388) (lf 1144026463994478656) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 111830139851395719213236274) (lf 828759097855115276) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 19193643022) (lf 98966985670696) (lf 19193643022) (lf 19193643022)) (node (lf 1441187619047702584) (lf 100062001020968) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17047478486) (lf 1130512367248523272) (lf 17047478486) (lf 17047478486)) (node (lf 7852597337) (lf 9076861011850404134926) (lf 7852597337) (lf 7852597337))) (node (node (lf 8633859947400709554314) (lf 109955995164736) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 94564442964012) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577847527) (lf 1130537658029604902) (lf 16577847527) (lf 16577847527)) (node (lf 3326211) (lf 7674674287159932289060) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 7674728330355460833316) (lf 90119)) (node (lf 33538124849165) (lf 116553870213155) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912455614661) (lf 9298059827641410191404) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 138001864065092) (lf 15503777959) (lf 15503777959))) (node (node (lf 40133315338247) (lf 3195205) (lf 1071957878195994680) (lf 40133315338247)) (node (lf 16308953267) (lf 131952334995552) (lf 16308953267) (lf 16308953267)) (node (lf 1504262754050588686) (lf 1135006070465888308) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 7584211047) (lf 140754334629998) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570224147) (lf 3449251) (lf 1098986069003272260) (lf 5570224147)) (node (lf 3825655861) (lf 1080963973643681808) (lf 3825655861) (lf 3825655861)) (node (lf 48934106488855) (lf 1144030862041055296) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880243) (lf 7674674273965792755724) (lf 16577880243) (lf 16577880243))) (node (node (lf 417827) (lf 112155286634531) (lf 417827) (lf 417827)) (node (lf 175926223011896) (lf 112155286831144) (lf 175926223011896) (lf 175926223011896)) (node (lf 193520556802128) (lf 1130534357481406472) (lf 193520556802128) (lf 193520556802128)) (node (lf 1693418338862825528) (lf 7674584206371291693076) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1335443) (lf 3178773) (lf 1153049058962374692) (lf 1335443)) (node (lf 103915460010125) (lf 138551552344128) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 7822230230848925761582) (lf 1663051) (lf 1663051)) (node (lf 131957033566408) (lf 1130533261190987832) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 9597722763) (lf 3244369) (lf 1062963873080770640) (lf 9597722763)) (node (lf 99517816152213) (lf 100059182333968) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395921) (lf 9371909858729212428340) (lf 53331750395921) (lf 53331750395921)) (node (lf 1144046262788374758) (lf 792724803009429512) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 117110136283283) (lf 3473791) (lf 140751447720016) (lf 117110136283283)) (node (lf 516139) (lf 1135017065582231568) (lf 516139) (lf 516139)) (node (lf 999917328870719638) (lf 8855392028460266979400) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664461493) (lf 7305586271203111387150) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1026919682631049378) (lf 963864884029186092) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681115941660810297348) (lf 112156629106728) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 1130537656284774412) (lf 1892515) (lf 1892515)) (node (lf 14020088513050675347516) (lf 7674584207470803320854) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11074084997) (lf 3211559) (lf 8560118003799113007142) (lf 11074084997)) (node (lf 97318524510375) (lf 954875276826345539) (lf 97318524510375) (lf 97318524510375)) (node (lf 51132458639373) (lf 1144009971319963694) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722662989) (lf 138001997561926) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 11610988683) (lf 3375457) (lf 7305793459875714990136) (lf 11610988683)) (node (lf 1499191) (lf 954857684640038928) (lf 1499191) (lf 1499191)) (node (lf 5704933395) (lf 8855337975369133785142) (lf 5704933395) (lf 5704933395)) (node (lf 141303419363565) (lf 8560117987306438590472) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10256777044238822162438) (lf 109955995164688) (lf 9076861061328427384936) (lf 10256777044238822162438)) (node (lf 4362575925) (lf 1144031961552699408) (lf 4362575925) (lf 4362575925)) (node (lf 680011) (lf 1144026463994642508) (lf 680011) (lf 680011)) (node (lf 7986798679) (lf 828759097989333006) (lf 7986798679) (lf 7986798679))) (node (node (lf 819750800901554310) (lf 1080959579020197934) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821732469624815622) (lf 6715398563727063498796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 1130504671472320532) (lf 7852564517) (lf 7852564517)) (node (lf 141304358953199) (lf 96767090294806) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2617434119) (lf 3359031) (lf 1153035864956862502) (lf 2617434119)) (node (lf 8781505959783715618958) (lf 963886874261880899) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886822541) (lf 1135002771931267118) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823949) (lf 138004547862616) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 385039) (lf 3178861) (lf 9003056044246666379320) (lf 385039)) (node (lf 101717107859607) (lf 1144009971319816208) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 918844280247222336) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419314353) (lf 140746615881736) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12416360585) (lf 131948912074768) (lf 12416360585) (lf 12416360585)) (node (lf 8523358271) (lf 1080959575597105192) (lf 8523358271) (lf 8523358271)) (node (lf 8389402717) (lf 9372081014206750490710) (lf 8389402717) (lf 8389402717)) (node (lf 1144050111280365750) (lf 7674737325460087685134) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10920940896786378424328) (lf 100059853537315) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729796874311) (lf 9371756731943835041836) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 1130517866685792292) (lf 7047274535) (lf 7047274535)) (node (lf 141304291885296) (lf 7674593222366639472676) (lf 141304291885296) (lf 141304291885296))))) (node (node (node (node (lf 1106053) (lf 3260681) (lf 8560181053094384680996) (lf 1106053)) (node (lf 11068532857727317475340) (lf 117653516058659) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912455614601) (lf 7896161321232462676012) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258185) (lf 138004279984232) (lf 7047258185) (lf 7047258185))) (node (node (lf 9740205138888510980100) (lf 3342661) (lf 936856486444400708) (lf 9740205138888510980100)) (node (lf 64324987412517) (lf 138546787385411) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965261) (lf 7822338320538517733428) (lf 7583965261) (lf 7583965261)) (node (lf 8523735147) (lf 140754334695542) (lf 8523735147) (lf 8523735147))) (node (node (lf 1220629) (lf 3219847) (lf 1153055658179723332) (lf 1220629)) (node (lf 35737953542185) (lf 112155286831120) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426780905495) (lf 1144031961552699456) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389566579) (lf 936825694213242892) (lf 8389566579) (lf 8389566579))) (node (node (lf 1466531) (lf 117660831105064) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 131948912050216) (lf 680003) (lf 680003)) (node (lf 827427) (lf 1130481581190922252) (lf 827427) (lf 827427)) (node (lf 1693417238545760312) (lf 936845489449074708) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 872488965) (lf 3211543) (lf 882802295128490022) (lf 872488965)) (node (lf 8707655931444491223180) (lf 918844280247222307) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 614411) (lf 7527091332868290822190) (lf 614411) (lf 614411)) (node (lf 16040960235) (lf 140754334187576) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 3490133) (lf 127555160834136) (lf 13624270987)) (node (lf 101716973625493) (lf 116553870016528) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843385361) (lf 9298239976024551850036) (lf 62127843385361) (lf 62127843385361)) (node (lf 1144046262788341934) (lf 8560036922513145774088) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12147925125) (lf 13086556176) (lf 9076861048134287851600) (lf 12147925125)) (node (lf 1564861) (lf 112156629106704) (lf 1564861) (lf 1564861)) (node (lf 53332287348821) (lf 1144024264971386952) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041812513980596) (lf 9076473702282449567758) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1026919682631049348) (lf 1135001675037114412) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 112713432342661) (lf 963886874261880872) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 138000521609230) (lf 1990851) (lf 1990851)) (node (lf 141304224719085) (lf 7305658333195195957270) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221601413) (lf 3457321) (lf 7305793449980110340134) (lf 13221601413)) (node (lf 131403519221927) (lf 112156629106755) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827885064449117683724) (lf 7896125293534955274286) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129722466349) (lf 1130537660177088582) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13758472325) (lf 3490145) (lf 9002893914660080746552) (lf 13758472325)) (node (lf 65424767508503) (lf 1135001672419213328) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309215443) (lf 918834385984782390) (lf 16309215443) (lf 16309215443)) (node (lf 132507192074449) (lf 7674728314962298044424) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14429642887) (lf 112163272884240) (lf 9076897092324469669996) (lf 14429642887)) (node (lf 8389107765) (lf 1135039055815114768) (lf 8389107765) (lf 8389107765)) (node (lf 1810635) (lf 9298122900026426048596) (lf 1810635) (lf 1810635)) (node (lf 69826975260727) (lf 96766553423886) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 8486322024707295297670) (lf 98960341893155) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023044231) (lf 783720899605282860) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241477) (lf 137998642118676) (lf 15638241477) (lf 15638241477)) (node (lf 141304358756543) (lf 1107982275423682582) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 140748629147686) (lf 10134560903)) (node (lf 131953275027628) (lf 1135023665269669972) (lf 131953275027628) (lf 131953275027628)) (node (lf 8707854109071898132620) (lf 9372080992216517935150) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057627309) (lf 17181925464) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11678113930) (lf 3285391) (lf 9003083065844430651448) (lf 11678113930)) (node (lf 135801968418967) (lf 954862082686615568) (lf 135801968418967) (lf 135801968418967)) (node (lf 117112149942421) (lf 1135017065582231616) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445818464107210014896) (lf 792711609138135052) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1548437) (lf 138546787147792) (lf 1548437) (lf 1548437)) (node (lf 516143) (lf 918833285130780712) (lf 516143) (lf 516143)) (node (lf 14832804045) (lf 1130480481410842632) (lf 14832804045) (lf 14832804045)) (node (lf 9372058511608756486326) (lf 9076689875064563744782) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7181017131) (lf 954863187500105782) (lf 7181017131) (lf 7181017131)) (node (lf 57729259986953) (lf 7822239236948668891180) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 1130511269750145062) (lf 7986798663) (lf 7986798663)) (node (lf 3187075) (lf 828759099465728036) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 8781587017975575740452) (lf 1597573)) (node (lf 97318390292621) (lf 10939531328) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595131529) (lf 8855401020266358947884) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 138005219508342) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9740205152083120300036) (lf 3293511) (lf 936857585956028486) (lf 9740205152083120300036)) (node (lf 93089501971846011145191444) (lf 139651063988320) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436416017) (lf 9298077846437966217268) (lf 5436416017) (lf 5436416017)) (node (lf 110621361578709332567834670) (lf 1152999579059339272) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1243039678052057092) (lf 3441021) (lf 1044943972181147718) (lf 1243039678052057092)) (node (lf 11511056563710617616424) (lf 131948912050192) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 135804116164807) (lf 1135039055815114816) (lf 135804116164807) (lf 135804116164807)) (node (lf 7852564565) (lf 9003074034455920082956) (lf 7852564565) (lf 7852564565))) (node (node (lf 55528894341157) (lf 138551552344104) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728707) (lf 954873077803057192) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 1130504670935449612) (lf 1892581) (lf 1892581)) (node (lf 1007723) (lf 7674674278363839266836) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1409392645) (lf 3440927) (lf 1044931881714122790) (lf 1409392645)) (node (lf 1433647) (lf 963880284506996808) (lf 1433647) (lf 1433647)) (node (lf 1053954476615417994) (lf 9371765740242601426990) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943787) (lf 138001863344196) (lf 16040943787) (lf 16040943787))) (node (node (lf 42332338626571) (lf 3490135) (lf 17181311064) (lf 42332338626571)) (node (lf 134702859460773) (lf 138546786926608) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027423944) (lf 918834384642506806) (lf 14027423944) (lf 14027423944)) (node (lf 62129856946257) (lf 96766150770696) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14295408773) (lf 95668450738192) (lf 1153056758496673872) (lf 14295408773)) (node (lf 1564851) (lf 963886874261880848) (lf 1564851) (lf 1564851)) (node (lf 5973401673) (lf 8855392030659290234956) (lf 5973401673) (lf 5973401673)) (node (lf 1135041811574325428) (lf 792724803412082702) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 88858040197222780681601030) (lf 819750800632234030) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377247941) (lf 1144030862041055272) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 936826796073680910) (lf 7315726437) (lf 7315726437)) (node (lf 9445872513900345131196) (lf 8707610882799672016918) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 7231862348606289805445) (lf 3457325) (lf 891803991590617126) (lf 7231862348606289805445)) (node (lf 96218744414351) (lf 1080976068271767619) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082829) (lf 9371864819434403758126) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016382146554406048989228) (lf 138002668650576) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1140973579) (lf 3195235) (lf 8560226100085774745656) (lf 1140973579)) (node (lf 93694038668630720082395158) (lf 95661806960656) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48933972369477) (lf 8855392018564662329398) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507191877809) (lf 7674737322161552801800) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237141) (lf 117658683621392) (lf 1237141) (lf 1237141)) (node (lf 16980091061) (lf 900814488306286632) (lf 16980091061) (lf 16980091061)) (node (lf 2056415) (lf 1144030862041153620) (lf 2056415) (lf 2056415)) (node (lf 140204310421719) (lf 1098975075632054286) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 31338833174537) (lf 918833285130903604) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466154191170060422) (lf 810742495222071340) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 1130537656821645332) (lf 15906676901) (lf 15906676901)) (node (lf 9445881521099734106302) (lf 936831191771381782) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 9076861025044543668262) (lf 11208351879)) (node (lf 16107577516) (lf 1144030866671910996) (lf 16107577516) (lf 16107577516)) (node (lf 7449747527) (lf 819754094670823476) (lf 7449747527) (lf 7449747527)) (node (lf 139104127393965) (lf 1130538761970434152) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361898505) (lf 3457393) (lf 7674737355146901635140) (lf 44531361898505)) (node (lf 9076653869361651925158) (lf 1135006070465789968) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364932) (lf 112156629106752) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445818463007429755056) (lf 7674584201973245181964) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 157234323701774) (lf 139646432993296) (lf 157234323701774) (lf 157234323701774)) (node (lf 17114325175) (lf 100059853537320) (lf 17114325175) (lf 17114325175)) (node (lf 1810637) (lf 138000521560072) (lf 1810637) (lf 1810637)) (node (lf 7986815065) (lf 1153035863346249742) (lf 7986815065) (lf 7986815065))) (node (node (lf 11745452171) (lf 1135007172595253302) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745221) (lf 918828887084367916) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 1130531060959739942) (lf 16577798375) (lf 16577798375)) (node (lf 3260675) (lf 1044931881579905060) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597575) (lf 3440913) (lf 1044925280483475492) (lf 1597575)) (node (lf 97318390243469) (lf 131948912074816) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560226109437932765320) (lf 1135001672419639340) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131957033582820) (lf 936849885817864248) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1138699) (lf 3457357) (lf 1107994371796418630) (lf 1138699)) (node (lf 93091568025198314593222676) (lf 1144052854756982908) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750395977) (lf 9298113875234985246772) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058031) (lf 7674584199774221926408) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220755) (lf 3359103) (lf 1044949469739286608) (lf 1220755)) (node (lf 499763) (lf 954873077803057168) (lf 499763) (lf 499763)) (node (lf 122609976533143) (lf 8855355999663247949896) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664576213) (lf 6124994650483552600078) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88255274414894044026257412) (lf 94568939257900) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412128261) (lf 1135017065582231592) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876131) (lf 137998105247756) (lf 1876131) (lf 1876131)) (node (lf 2056427) (lf 140747421188116) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 7231952430489609371686) (lf 4630683653)) (node (lf 11142328850567594852390) (lf 1144024264971190339) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 42336231399437) (lf 963865983540789294) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722712141) (lf 1130537660042870852) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 42334217707533) (lf 3440987) (lf 1108015262517346412) (lf 42334217707533)) (node (lf 9002857885867424759956) (lf 819749693805658128) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131955422757064) (lf 1080963973643763766) (lf 131955422757064) (lf 131955422757064)) (node (lf 1657386792662171728) (lf 7231952413996934955016) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5838659603) (lf 4295254032) (lf 1099009158747635800) (lf 5838659603)) (node (lf 2056371) (lf 1144030862041055248) (lf 2056371) (lf 2056371)) (node (lf 12691792317210438565960) (lf 8855401037858544992332) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 7986896951) (lf 747675609374965774) (lf 7986896951) (lf 7986896951))) (node (node (lf 100617059360903) (lf 918829992434565166) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670170696942895236) (lf 138546787385384) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 1130534357884059662) (lf 7852630117) (lf 7852630117)) (node (lf 2089087) (lf 828759098526203926) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617319431) (lf 3522863) (lf 936839987864404006) (lf 2617319431)) (node (lf 7010555477762724118670) (lf 1135019269370642508) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323589) (lf 9298113871936450363438) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 1130537660848177232) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3154255887) (lf 3211625) (lf 1044936275599753272) (lf 3154255887)) (node (lf 101717107957927) (lf 963865983540641808) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972254741) (lf 1080963973644025910) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419347153) (lf 936823495189987336) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1515671) (lf 10939531280) (lf 1515671) (lf 1515671)) (node (lf 1564735) (lf 1135001672419213352) (lf 1564735) (lf 1564735)) (node (lf 1126021967398977738) (lf 1080981565830070358) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 140204310323383) (lf 7674674275065304383502) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 57728185999397) (lf 98962489499700) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166964805) (lf 7896017206044386557996) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074085041038983332) (lf 1130512368188047382) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304359002353) (lf 1153055655092715542) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13356032135) (lf 3506497) (lf 936849889374634040) (lf 13356032135)) (node (lf 12282405043) (lf 1135024762163740739) (lf 12282405043) (lf 12282405043)) (node (lf 7449698319) (lf 954862082686713908) (lf 7449698319) (lf 7449698319)) (node (lf 9298240007368015970476) (lf 1108015258960576620) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1225023080250851336) (lf 3252619) (lf 936856480538820676) (lf 1225023080250851336)) (node (lf 9076653868811560468630) (lf 918834384642424848) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 963886874261880896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896691) (lf 936845488912203788) (lf 16577896691) (lf 16577896691))) (node (node (lf 157234323701774) (lf 100066497314856) (lf 157234323701774) (lf 157234323701774)) (node (lf 1441187619047702584) (lf 1080963973643681832) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 53332555800657) (lf 1130517864806744072) (lf 53332555800657) (lf 53332555800657)) (node (lf 7852597305) (lf 9003083042754686468110) (lf 7852597305) (lf 7852597305))) (node (node (lf 1417261) (lf 109964249595968) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 1080958476085624876) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911047) (lf 1130538757541249062) (lf 16040911047) (lf 16040911047)) (node (lf 3416479) (lf 828752497295687716) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 882795692824231972) (lf 155655)) (node (lf 59926403915789) (lf 116559171977280) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 7822338316140471222316) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 138001998282822) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 22541129293829) (lf 3227973) (lf 1098979475960266808) (lf 22541129293829)) (node (lf 8929043885775664726162) (lf 131948912312387) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1504262754050555918) (lf 1144013269854847028) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 8523751535) (lf 1130538762775740532) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013707411) (lf 3506553) (lf 140750642413636) (lf 12013707411)) (node (lf 35737953558569) (lf 1135007169977434128) (lf 35737953558569) (lf 35737953558569)) (node (lf 65426915254295) (lf 117654187327552) (lf 65426915254295) (lf 65426915254295)) (node (lf 16309182643) (lf 828739303156154380) (lf 16309182643) (lf 16309182643))) (node (node (lf 1351843) (lf 112161125400616) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 116553870213160) (lf 565315) (lf 565315)) (node (lf 193520556769360) (lf 1130537656016338952) (lf 193520556769360) (lf 193520556769360)) (node (lf 1693418338862694456) (lf 792724803814735892) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 1597587) (lf 3195157) (lf 9076861023945032040484) (lf 1597587)) (node (lf 130303739076749) (lf 139648916504640) (lf 130303739076749) (lf 130303739076749)) (node (lf 630859) (lf 810743596881182766) (lf 630859) (lf 630859)) (node (lf 7449976939) (lf 1130534360702631992) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476770955) (lf 3375445) (lf 1098992670099800144) (lf 11476770955)) (node (lf 134702322573477) (lf 4295294992) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843418129) (lf 1080962874132398132) (lf 62127843418129) (lf 62127843418129)) (node (lf 9372026984762366017710) (lf 6789149491433807593480) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1220741) (lf 3506559) (lf 9003056057440805912656) (lf 1220741)) (node (lf 1007679) (lf 1144024264971190288) (lf 1007679) (lf 1007679)) (node (lf 1108007568553951382) (lf 9298113886230101524552) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664330421) (lf 7674521152677973508110) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1026915284114751620) (lf 94568939520044) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115943859833552900) (lf 1080976068271767592) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 1130538755796418572) (lf 1990891) (lf 1990891)) (node (lf 14020088513050675216444) (lf 792724803948953622) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13221568645) (lf 3260711) (lf 9002839861568947552294) (lf 13221568645)) (node (lf 97318524510351) (lf 954875284275494988) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551661581) (lf 7822320302841473335342) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722662957) (lf 1130531063107223622) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 13758472331) (lf 3408225) (lf 7674728341350577111096) (lf 13758472331)) (node (lf 31339772796951) (lf 963864884028997648) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430150867) (lf 9371846809433940754486) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107217) (lf 9002839845076273135624) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12282159251) (lf 109964249595920) (lf 1153051262549065832) (lf 12282159251)) (node (lf 4362575917) (lf 131948912312336) (lf 4362575917) (lf 4362575917)) (node (lf 1558312547454173258) (lf 9298239989218691383372) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 7986798647) (lf 882802293517877262) (lf 7986798647) (lf 7986798647))) (node (node (lf 1035927981531652258) (lf 1135002774548742190) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127008023060679) (lf 783720897457799212) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778560549) (lf 1130511268542185492) (lf 6778560549) (lf 6778560549)) (node (lf 141304358953151) (lf 1044931880640380950) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 4764917767) (lf 3424567) (lf 1044926379995103270) (lf 4764917767)) (node (lf 8781505959233624260750) (lf 963886881576763476) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132676) (lf 1144009971320225838) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823917) (lf 138004682096728) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95667109314694) (lf 3244397) (lf 1153049060304551992) (lf 95667109314694)) (node (lf 135802102669479) (lf 819754091852234768) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974708232082422267924) (lf 954873077803057216) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132506789224625) (lf 1153049057083326472) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1515657) (lf 131954482479120) (lf 1515657) (lf 1515657)) (node (lf 4228309039) (lf 1144009971319816232) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 1144046255204073568) (lf 6241820749) (lf 6241820749)) (node (lf 1144050111280234678) (lf 891790797451083790) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1400875) (lf 100066497396790) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 819749694476828716) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986864231) (lf 140754334023716) (lf 7986864231) (lf 7986864231)) (node (lf 17249059056) (lf 747687704002871332) (lf 17249059056) (lf 17249059056))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 936838888352776228) (lf 1138821)) (node (lf 11068532865973856059404) (lf 117653516083264) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595147913) (lf 8855392013067104190508) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584161865) (lf 138004548419692) (lf 7584161865) (lf 7584161865))) (node (node (lf 79791760605864921497911300) (lf 3162439) (lf 107763951403076) (lf 79791760605864921497911300)) (node (lf 31339638464533) (lf 138551552344160) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448785) (lf 7896125296833490157620) (lf 5436448785) (lf 5436448785)) (node (lf 69826438324271) (lf 792710509358055432) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46732801122323) (lf 3375485) (lf 936857580050448454) (lf 46732801122323)) (node (lf 4362543157) (lf 116553870213136) (lf 4362543157) (lf 4362543157)) (node (lf 12618104419557713788998) (lf 131948912312384) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7852679253) (lf 1153035863212032012) (lf 7852679253) (lf 7852679253))) (node (node (lf 1351717) (lf 10939531304) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 138546787123240) (lf 1614019) (lf 1614019)) (node (lf 843843) (lf 1130484879725854732) (lf 843843) (lf 843843)) (node (lf 1024123) (lf 1044931880506163220) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1409359877) (lf 3277079) (lf 891809494383247398) (lf 1409359877)) (node (lf 8707709976289488486540) (lf 918844288233209928) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772262603) (lf 7822239238048180518958) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 1130512371275055172) (lf 15906726091) (lf 15906726091))) (node (node (lf 909820592747806859) (lf 3539285) (lf 129754184122456) (lf 909820592747806859)) (node (lf 134702591025317) (lf 117653515862032) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192721) (lf 9372026952319524274228) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144045712696983726) (lf 1153012773199069192) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14295408773) (lf 94568939094032) (lf 1153051260938453072) (lf 14295408773)) (node (lf 1548467) (lf 1080976068271767568) (lf 1548467) (lf 1548467)) (node (lf 5973401685) (lf 9372081006510169096264) (lf 5973401685) (lf 5973401685)) (node (lf 1135041812513849524) (lf 792723703900438542) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1368103) (lf 1135001672419401772) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 116554675683368) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990819) (lf 1130504671069667342) (lf 1990819) (lf 1990819)) (node (lf 141304224719037) (lf 7674593214670058078230) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11074183301) (lf 3506473) (lf 882796792335859750) (lf 11074183301)) (node (lf 105015240155279) (lf 112163273048140) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114947084) (lf 918829987938271278) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792429613) (lf 1130538759688732742) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13758734477) (lf 3514795) (lf 7674737348549831868472) (lf 13758734477)) (node (lf 30239992635415) (lf 1144008871808172048) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134419) (lf 8855355989767643299894) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074417) (lf 882780299661443080) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14429905047) (lf 116559171977232) (lf 1153056760375722092) (lf 14429905047)) (node (lf 8389107757) (lf 1144046255204073488) (lf 8389107757) (lf 8389107757)) (node (lf 2056413) (lf 9371909876321398472788) (lf 2056413) (lf 2056413)) (node (lf 65428660084791) (lf 1044931880103510030) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 31338833174565) (lf 98966985769012) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575462789314) (lf 8855220876281263800364) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241445) (lf 1130531059751780372) (lf 15638241445) (lf 15638241445)) (node (lf 140204310388959) (lf 140749300744214) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 8707908129171172032550) (lf 11208302727)) (node (lf 131953275027628) (lf 1135023662652096579) (lf 131953275027628) (lf 131953275027628)) (node (lf 8707854107422429315212) (lf 819754092523339828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590605) (lf 1130533264412213352) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11678113926) (lf 3309935) (lf 9076897063737167347768) (lf 11678113926)) (node (lf 135802505322663) (lf 963869282075574288) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206597) (lf 1144024264971190336) (lf 134705007206597) (lf 134705007206597)) (node (lf 8892402629997261095088) (lf 1152999579327774732) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1548429) (lf 138551552344080) (lf 1548429) (lf 1548429)) (node (lf 8523341871) (lf 954862082686615592) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 1130481580922486792) (lf 16980353237) (lf 16980353237)) (node (lf 7986913385) (lf 936826793724870670) (lf 7986913385) (lf 7986913385))) (node (node (lf 11745468587) (lf 963870381587324982) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852101) (lf 7896026213243641315372) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798631) (lf 1130512369261789222) (lf 7986798631) (lf 7986798631)) (node (lf 3195139) (lf 891809494249029668) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 9002947946860493013028) (lf 1138823)) (node (lf 95119232770189) (lf 6442999872) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035209) (lf 9298122878036193493036) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789404873) (lf 17181925552) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13490004103) (lf 3342663) (lf 108863463030854) (lf 13490004103)) (node (lf 93091568025198314593337380) (lf 1135039058432458864) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7584096337) (lf 9371864822732938641460) (lf 7584096337) (lf 7584096337)) (node (lf 140203907735787) (lf 6125057697579801018376) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1243039680132456466) (lf 3473789) (lf 140750776631366) (lf 1243039680132456466)) (node (lf 12416639157) (lf 138546787123216) (lf 12416639157) (lf 12416639157)) (node (lf 118211661586583) (lf 1144046255204073536) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852433461) (lf 9076861010750892507148) (lf 7852433461) (lf 7852433461))) (node (node (lf 88253503491431971867082756) (lf 139646432993320) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 963880277192015912) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 1130511268005314572) (lf 1925349) (lf 1925349)) (node (lf 2072827) (lf 8560117993903508357140) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483134469) (lf 3473695) (lf 1098975077242667046) (lf 2483134469)) (node (lf 25841409253391) (lf 1080973874818842696) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 900815587818078254) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 1130531062973005892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217674763) (lf 3211609) (lf 1099005864239333480) (lf 42334217674763)) (node (lf 134702322458773) (lf 139646432772112) (lf 134702322458773) (lf 134702322458773)) (node (lf 131955422757064) (lf 954863182198341686) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856913489) (lf 1044931879700856840) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295670933) (lf 98966985670672) (lf 140753058463832) (lf 14295670933)) (node (lf 1564843) (lf 116554675683344) (lf 1564843) (lf 1564843)) (node (lf 6510288981) (lf 9298113888429124780108) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 6789149494732342476814) (lf 2023543) (lf 2023543))) (node (node (lf 88859811084653856798556166) (lf 95661806960675) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747289221) (lf 117654187327528) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852597349) (lf 1130517865209397262) (lf 7852597349) (lf 7852597349)) (node (lf 9445872513900345000124) (lf 9002758787979561713686) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1105927) (lf 3359023) (lf 8560181054193896308774) (lf 1105927)) (node (lf 131403384971431) (lf 1080976073842098252) (lf 131403384971431) (lf 131403384971431)) (node (lf 112713566560397) (lf 7896161322331974303790) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091627) (lf 1130531063778312272) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1140973575) (lf 3228003) (lf 9002947957855609290808) (lf 1140973575)) (node (lf 93696104730989123407855654) (lf 900815587817930768) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 46734814781461) (lf 9298113876334496874550) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419347177) (lf 891787498916200456) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10134659209) (lf 117653516083216) (lf 10134659209) (lf 10134659209)) (node (lf 1548461) (lf 954857684640038952) (lf 1548461) (lf 1548461)) (node (lf 1728715) (lf 9298239993616737894484) (lf 1728715) (lf 1728715)) (node (lf 140204310421687) (lf 1107982274886811662) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 57728185999399) (lf 954862087988478004) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035945575395639430) (lf 7379508371979579588652) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 1130538756333289492) (lf 16443547845) (lf 16443547845)) (node (lf 9445881521099733975230) (lf 1107967979624792086) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 1153055656166457382) (lf 13355835527)) (node (lf 1466419) (lf 117654187327555) (lf 1466419) (lf 1466419)) (node (lf 5436399631) (lf 9297978767246163886132) (lf 5436399631) (lf 5436399631)) (node (lf 9298240007368016167116) (lf 140754334580840) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 44531361882121) (lf 3482023) (lf 891820484265033796) (lf 44531361882121)) (node (lf 9076653869361651925142) (lf 1144013269854748688) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990909030104334484) (lf 1080976068271767616) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1990771) (lf 792724803277864972) (lf 1990771) (lf 1990771))) (node (node (lf 19193315342) (lf 139651063988240) (lf 19193315342) (lf 19193315342)) (node (lf 17114325167) (lf 900819985864507432) (lf 17114325167) (lf 17114325167)) (node (lf 2072797) (lf 1130504670667014152) (lf 2072797) (lf 2072797)) (node (lf 7986815033) (lf 140747018534926) (lf 7986815033) (lf 7986815033))) (node (node (lf 15772016811) (lf 1135007169977540662) (lf 15772016811) (lf 15772016811)) (node (lf 48933166948361) (lf 954857684640202796) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257863) (lf 1130533259983028262) (lf 15638257863) (lf 15638257863)) (node (lf 3285391) (lf 1098975077108449316) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204363) (lf 3457297) (lf 1062939679261392932) (lf 1204363)) (node (lf 130304007577765) (lf 138546787123235) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044945627757707400) (lf 1144008871808598060) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080992019110461640) (lf 1130517868027969592) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1006739467) (lf 3359055) (lf 140750777352262) (lf 1006739467)) (node (lf 101716973740197) (lf 1144052856904466556) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843418185) (lf 9371900851529957670964) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735727) (lf 738665111585325064) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12147925139) (lf 3383707) (lf 1071971067906162768) (lf 12147925139)) (node (lf 499755) (lf 963880277192015888) (lf 499755) (lf 499755)) (node (lf 135804653068439) (lf 9298077857433082495048) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104664576181) (lf 792716007318929422) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99517413499013) (lf 107213926957100) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943860034904130) (lf 1144024264971190312) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925351) (lf 1130531059214909452) (lf 1925351) (lf 1925351)) (node (lf 2072701) (lf 9076861015148939018260) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630814725) (lf 3260709) (lf 7305739406784581795878) (lf 4630814725)) (node (lf 11142328842320922066958) (lf 1144024269602144328) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928820162629) (lf 95663954591790) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722712109) (lf 1130538759554515012) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 9887652990688889487364) (lf 3473755) (lf 140753327489132) (lf 9887652990688889487364)) (node (lf 9002839869819446395028) (lf 94562295316496) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 1135007169977516086) (lf 1728595) (lf 1728595)) (node (lf 1657386792662138960) (lf 7305739390291907379208) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3691175943) (lf 10939269136) (lf 1108019656671527000) (lf 3691175943)) (node (lf 2056363) (lf 117654187327504) (lf 2056363) (lf 2056363)) (node (lf 761939) (lf 9298122895628379537484) (lf 761939) (lf 761939)) (node (lf 8523800679) (lf 8560036925811680657422) (lf 8523800679) (lf 8523800679))) (node (node (lf 127005875364007) (lf 95663954444323) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172895966150788) (lf 139646433230888) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 1130537656418992142) (lf 7315693637) (lf 7315693637)) (node (lf 1720444884832141374) (lf 882802294054748182) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 4764803079) (lf 3375413) (lf 8560226090190170095654) (lf 4764803079)) (node (lf 8781505959783715651750) (lf 1144026466477916236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 9371900848231422787630) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 1130538760359821392) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3154239499) (lf 3309929) (lf 1098979471933505592) (lf 3154239499)) (node (lf 135802102669491) (lf 95663954444304) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135043605) (lf 1135007169977778230) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347121) (lf 8560226073697495678984) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12416376969) (lf 6442999824) (lf 12416376969) (lf 12416376969)) (node (lf 4362592311) (lf 95661806960680) (lf 4362592311) (lf 4362592311)) (node (lf 1810525) (lf 1135024762163822678) (lf 1810525) (lf 1810525)) (node (lf 140204310192311) (lf 828740402667782158) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 57727112224777) (lf 107214464090164) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 810742497369554988) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 137998776336406) (lf 1892455) (lf 1892455)) (node (lf 141304291885296) (lf 1153056754604359702) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 7305658333200028598407) (lf 3522881) (lf 101166881636408) (lf 7305658333200028598407)) (node (lf 12148170899) (lf 1135024766928781398) (lf 12148170899) (lf 12148170899)) (node (lf 7449665551) (lf 963869282075672628) (lf 7449665551) (lf 7449665551)) (node (lf 9298226494919463764140) (lf 1130538762238869612) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1225023080250834952) (lf 3375481) (lf 8560226106682844512324) (lf 1225023080250834952)) (node (lf 1515577) (lf 954863182198259728) (lf 1515577) (lf 1515577)) (node (lf 1098999269653250196) (lf 116554675683392) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443662547) (lf 96766419206156) (lf 16443662547) (lf 16443662547))) (node (node (lf 303139) (lf 10939269160) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 1135007169977434152) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401323098192) (lf 137997836812296) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 7852466233) (lf 1153055654555844622) (lf 7852466233) (lf 7852466233))) (node (node (lf 24741897609229) (lf 112161125400640) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874249) (lf 1135001672419377196) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 140754334040102) (lf 16040911015) (lf 16040911015)) (node (lf 3449251) (lf 8560118002699601379364) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p39382 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42a47d691c383120712854c2c5000a41bc02d805d00b2015c8f380ed1e3941be0ae906f01da42a241ec90d107942a602e805f00b2015c79c8f671eb606240e68f698bf21e047b4506f80ae479c02e805900ae376c0768f3d1e6e41a63c08f3e9f6b1bf43b44ddb881612de2fb8816800f16e40048007000213748e183a487a31e047944259849209141a0416da3b60e92002c2c5000a03dc02d805d00be01640b680c302ba09641e88f650496414a1e8c05707220f4440b85210c0a17dc831905d0eea417a12cc39701ee017404080570846106c2fb839107ae1484905904120c61de482e416d80b6017402f8057212a3f0c818839102ba181483e90a107ae14843bc90a8800b00141628083010a016c02e805f00b2015c0b682591bb63f2425b88170dc218147da844717253f2625c87f78dd21fda6edcf2504963eb23fbc39700b60174040805724163eea12cc16d000a05741cb82c50106017402c808100ae12d425c86e90dc21b9c905841f1e860b14074801f02a6148412c844720ea41bc3ba906884b32e14184904a82db001425a805700b200141628083010a016c02e805f0fee3f047d38f1f0816062412c80e904b609547e28fc7003e3f242f085b91bb6002400084b90d62185446e87f1110a0e9426e84db1f063f2c0b6812906821c0414350b9815a03a23fbc15d02aa021402e805f217240bc7c39033081613743fb9034a1730e5c162808100ae482a859d07f0eee42ca3fbc5b90012001c00083a511121fdc41481150f023e22418d1c910613e3684090ad0ef242e23f9c39107a1030e793824b1f5d001607b80b1000a07f41cb82c5010a017402f805900ae15d406187f324253e2e0c481ca8fe715d41cb8083010a016c02f8059240212ec370846f170610949029154818715d421b805b00ba017c02b8f8d0fe612ec0d6815502e60cb41988f8b102e1a740614f8b8012001c0008f8b238a425a40bc39107a51fce2ba839700b6017c02c805709661fcc7e08f1f081603a47e28fc7015a11bc3bd8fcf1f961eb43f447f38aea0e5c02e805f00b2020402b815502e60cb41988333241640bc12f85fd0aea015c1c8840b07ae147429085170aba10c407491fc835b3f041c891fa8187181412f4005886e0e5c1b482c501ee020c04280b100b6017402f808100ae002400280010aea030c8f088170fe6221c1d185b30b72171c0d6835702e605548ff8269241a11c410f8fa4a41b12ec9058fad08163eca905c189241547fe02d805d00be015c7c68fc11f4e47fc8fcc39123f106b62ba843700ba017c02c8057241e06b28ffc05b23fe483420581551f8d483e2ba8397241e484e234843101d23d9479d921183124742907cb55240312cc13a41ad80b63e34900817302aa049c09481ad1f45480602d805902da48346018561240148368ff840b1f1e13748565201a402300a905c1cb0bf2181420f51f1a3e220c2904c68304c5481e0b9854f068148162419203900220da900c175100f201c41851ff872e017402f808100ae40bc0c4841f22fb17e40e547a38f1e1e8a7c6c009000e00047e181551f1a471485048a1a2fa22828fecf4d1e9e3d5e3ba8f569e47092c79151fb9f823e9c8fcc60507a547de30181caa3eb06240e651f38ae204ac0b951f1923e2312097c121025e00a28f7c1ef04c5478600480050002030c8f083a0a3db15b427b51eb87220f5a8f4d1cb0b09479e0c48605039947963ee8d10a3c7131c27e51e1910e477e47e8816a37b16e48de51dd8aee05ca44fc91f113d476e08c888923b323b441448e791fa239a8ebc6fd0e5546fe8df853ca3ab1e5c3dc51d3921a22128e8c6050395473e47388fd110d473646288b1923e22c2400c8011141214e4898852900f201c4628584a39745cc46351c9923e243a45ac8cf1169471e3ff88b2a38b13741d091c391121fdc4148114a38315cc23751bf910a243445b515d8b26457444151bd8b7e1b023eac7990fa946ee442890d11b946e6389834d0f4d46de30881911fe946d63168678a367218c4828914a363247448f885ea35f07bc12f46258b2a1d92311c6230b2a18928d6c5950b2e1a9247ac80111e946ae8b1890ea3530bf48d3c33b04cd46960c5818d0681468e0f7822ea2b71e44343915aa3431e5c1ac86750f75467e30886bea33b01ac04d800f01d1466e400881f01f52086479837c900721f407d8803104146661a48347180921864898860a32f0e4c1ca855ca32b14bc26084e4a3270a7c8c65175a2ea1b028c8c27d2319463e06d9170a31b07bc1a88340a2c31e3c187871306fa1e94479d17310ed23c63c7834f0c961af447888f3100e1ff444f891122c21ea28c5c27905b146262eb83bca30f20ec8c2c90b1085460e05880fa8d5b455c1c146ab8d56167c356518181b645a2076c0ed002e03ba469c87506f921fe494837d100b201443f485d900a21723f6c7ed11a6164a8bfd17b0f8145f647b8924a2f7249442cc8f710b1215e48f8856a2f3131c27c51778d7a1ea48bac8f322e7244c48851698f2245a28b8c363070245be0bd916d90ea45ae48f8830a2d31a1c1b887c122cf05ec8b2c9271073233c41c5163923e24728b0c5410909457e1a8822aa2bb242c469515b86ca1f048acc38122af247448f8874870b125c2c24383870a0c6c1c1515586c605e28a9c42f08cd) (ReplayFast.packedGroup 6 0x1d9c2d0876aa14f429c851877b2141438607581f1014a08c286cc649225d219e4828866a16717ec3e28764a1531d943b182f10a4942762648708a13702940745099831607c40145097914e024a838c2cb037141ae00d85b0a0cb41943be877b21c141968778781227d418e1298272a0c30e2403483c4a0bf09f41a0505b831217fc2d85059a30a202282bd05715ea1c4457650578e261c5c59d5055921a202a48ed18511b5229e447890b1011145e48e891f114d006600c8516a093384c3b78e149157241445550438f1e45da820c047077940fe2d8879b0e06157281ec5f30c3935766ae8499168124461b0837c8ffb24443fe88c70b05240e48a87870fff1ffc481503186921e927e9c5650f453f461c383a29f93242c4474fc782fe06623d2c78f0f493f163c7834d0f493f063cd8fc09f870e1c2dc83f107453f0637f855c9f7f0a3c2dd803b03353eee0f780ab01cd3ee639387b69f6f109c2b1844a9f67129407d4fb19eca160a7d7c7990af21d7c3eb4fad8faa0b9c1324fab86da03940bd4fa986c242a27c1c7230e3a16c27b6c34f0ca21ea27b4c3490aca3d9e2c28f658702114646688cf10f91136226854108a13d6e2898f3fa38e20d23dcc5730f713ce63cb87b70f721bf42e885b09e53061c02285d9055e06a2793c80b0fe3002c3f887ee9e4b18cc21a4f1d8b0a1f046ecd16311891fde1bb87da8187062417281ca800f16ec0cc4005800a016c003805f00ba3eb47e080591e4a092c07b8fd101863f4a3d7c3750fa9030e3748272800f001407b805b00ba016402b80071f863c9c06180ee800f0174003800500b6015c02c8f1d01de0174003800500b6015c02c8f1d1bb63ecc7d3824f048e3ca43fb8fb11bb21dd43bd8fb91f763edc16f86e90fd21ebc1a047f7800a001c02d805d00ae376c7d987f7102e180481e8fb88fef016c02e8005000e3e9c02c8f1d00ae376c7d980b1080a3ec47d5877b0fee3f247dd8fb70fd242e43d691c09e53017402d80571bb63ecc7d487811f6113be20284ba87a31b5435540078c0a062402b81c9000e001402d805900ae092c90881ad1e560f4479082e71e5a1dd479441ad8dce02162058622800f001402d805d00be015c0d68ddb080a3f1c7e28fbf000a016c04287811f7a001c0b18f82800b03dc02e805f00b2015c00284ef1eca425479e90528a33094c07644ef800a017402f80591e7e3ce481780570a3203bc1b9824720aa3d6c6f787790f02416482b905b05da1b9c3f4835b068113ae27584ef0ab93d6e0ae903e8a33001402e805f00b23cfc79c902f00ae057481f8def01d242e400f815320aa1de43c0905920ae147c28c86e72166157279fc00500be016479f8f6905ca0bc47ad8f6d0ef23d9a7b4c0051e7e06247b44f3f80ae3cf479f4f41831217e40e44f3f9e7e001402f815d20f6425c3c087790efe426484e909b0bf20bc47da4f3f80ae3cf40c4800500be015c0ae814f20f6425c3c0917d21313cf612580ee84ab02ac12a80e68a2f007c07440059f5e03dc02e815d20620014820905d0ef21e043bf906320be419483086010dca172c30e43d7850a0d02002c15d1f5e017402c8057000a3cdc79e87790f023d0479f85210722102c2fb83d4800b05747d78391000a03dc041805b00ba016402b90b91bb6145c1eb860120d641148218775209141ae83590670ef241c2835c7810eee41aa28bc14f0a2e157c5bd8dfd900e05da28bc51d0a42145c2ae8df31bea1dd46fe50b38aea12e2818c15d1f5e03dc02e8057206240ac8198ddb0f0240d2854c3490701413e82790d321aa1dd486c504fa09e44743bc9128a09f1e043bb91229f5f015c8f086050722053c1eb4f8d89ba1fc444283a48fb71e643ed4f23849603b2435c8ed10d5116e7c690b30eea1e048444005858a03dc02d805d00be016402b800508b63c8c7928fc1209a3eb2791c2c500b6017402c80571e463f0c7d780c323cd3c8e162805b00ba015c7918fab080a205c3008fb900ba016c02b8ddb1f6640f63ba8fb09e47016c02c80570c0a479c8e28f231f7d116e16280f700ba017c02c8057207a116c7b2909520a6413612591c288b7017402f903d209e0014826805d00be415402c8f39058a015c074815d003e40fc0a9845b0a3e1de482c506988ba1b8425c445b858a015c02e805f00b23ce4074801f02a6057481f800f217241546f7845b0f02415a22dc38f0822173422d83bd20a3131c2ae42b5854e0ad41a0504f858a015c0c481c5207a413c0c482c51ed3017c02c805702ba3d6c7b38f690395413e125903d03120b1402b917d00be425c0ae907b0f02426222dc45b096940f68fd800501ee017402c815d207a3cec820905d058a015c85480e8a07b057402e8059207a3cdc79e805d00b2015c6ed9068a07b05741c882c500ae03a485c8ddb001e007c0a9851d0a2e40f420288170b2a0eec22d855d1bd637cc3c08df4a07b413c81e878120a147ee16291e180ae48428edc90d104d47266de855ca38b101440b50cf8bb6014c1dd506f9186222a0e6c6e704e5001600282c501ee016c02e805f00ae41bc0e68fd123ce3eba0e6c0f700ba017c02b815d238a414c867910f031207342fc87812221471607b805d00b2015c8f38f3b20ba410407390a9803e054c290877920c541be00282c500b6017402f805720de)) (q (ReplayFast.packedGroup 6 0x20240468033200a173491e529f80be0e24282929f078948f6950861c8def166437b861d0b261b3c91e52a18dca406a061c05f071206242fc80c303963e9416282e7203248d4286929f911e224c48588ed101220bc046800302894a7680481d51fca3fc494dc1890bf2414c0e450718302017404ac5ef20e1024e316867a8003024c0008094a533101c30d529785ce072a94ac38700660e92949c62d0d514a46424926ea51f024c4088873112e072c2819019071217241788fa50a0a0f142f490150d8640f2944d2890c3949469288676a51b1bf43d6872aa5131b5c80d52758ed20bc47d2520da022483480792751fca01749448ffb0126163e405890d110a163c25b8407200a0e1c01983a509ba4a2c7c2901905a605647d2528b870e4a2a2c7c05d0302202c407890d1186221442481b90b1e17bc80c84b7080e4014945c033074a493c26e876b202e0ac47c25289a01e0174049927f90162434442880f1186212402e87792036406494382c5059249fc2908fa4a50f06040dc81b50bd608d480a86cb0f8a1aaa93ad00f0bee062493a8ffb01863e940e5805b058a0b9c04990191012141c485882b250b0514080928382c63e12940c1f7068149fe2fb839107aa1da420386fd200a49e480b527da00a49ee20383d2a0ab415444252798066493a93bc16b1de91dae01983a5249e134c80b85cb0ed549d6807877f2036405c2e592711fe148369069010a0a7414c939c24b202a11fc79852718bf21b9430e526f830217c40dc526d9226231c2c0525d83020b240dc925d108549362fa85f103020e244058811101e4934486887311861b3c46a88971092405493586270dee164a935c389030217c40dc83c5058a49962808768a49b17c40c0838910162044407890d10e6230c46a889710920f140db8501046a49343b45097a012403c02f9019212e140a92ec90b1012024a906d009241a1db2926c5a70dee1aa42c9923d8c4e40523b6cfe5201e017c1c485f1012620444398897078a060440788c3109206dc0dc82c50a02140c80c823501da3cc423f9015249a1db2906d00900be403c049881110e6225c28190190bf206249068fa505e2072a906c3890a0a0f142f4901520a63fc2281c3890bda140c1e25053849a3d0231ec0570c7a3a74038806d00de01ac8048fa51fca414c798920d07d2403a906d25d241a403a907c181241d48360c083890a0a0f1444a88c31092237c0db861504721ac491e463d8c7a020490681e103b23fec7f88fe500fa182400d800d003a379480784210eea1dec80c901720361bf430182e70bae42cc0e39247077609142178636a41b483492fc401201d48368098057241a01f403d8fe51f4a179492f8f85005e499291ed015247a406a931c1631ff5483693190090bc60e2402b900f0122204440788731186225c42483c5241a14147d2520d80ae01e40398fe51e620604906526990120242931c02f1f0a497e80781630f023fea7c6c1551f4918f631e925f1ff6401474e83f900ae498c03e8fe503b23e32933c1d90bca4996048901b1022203c43988c311c2212430a86b10d6648f480a4f8d80660e1c0b18091201e3e147c6880a842b088410a8340a4c7497c7fd815d2012178c31e925f1ff6401474e83f90066015c7d29261870e058c8078f850a0a13741e283a523a6224292fc781201d18f6802863d007a490a31ed00500e240240358f3100de3f940368fa520a6404c02b863d24bb075c0b38ffaa4b7230c42452118aa6119a31ec181242206041ef83870c2a1ac43599015203648f4422884b121a21cc46a8885112e0e8c1e292350c7a140480c85930bf61f1437b8762a47b06040dc923d036e0b1480c82350bf61f1485985a70d4d496611180d1086e119480280330745495e00680170b6a404c2dc8223200a1194068476d8bf61db42d386aea4ab11fc80a5253805e05547c252518b4e1caa927c3870b86136c1d2524d8f8a406a925c80d0122024c06d92392083426c798452b8722102482045298a52154429551f980fa47e2924c4c70a4d491e37e92458bae16c2921c1611f09490626e83a4a47f0e1c03383df0a1a48d491bd237028946261c79188a47b0b4c916523b8f021dec7fd82b1202d48e6018802d1de948de9108892a46b17b428683c4a467237c04882fb9186203a17cc2f9066a0bea918c5cb0c413efe0bf8fbea45f1cac1408680a45b0604913522b830207540db9229a0b20242913c5e500ca06e21e7c391079d48960c08101059206e40a29223908e4886476882e858701dc1e942bf85860cbc15f521fa2ca05e28e8c07d23a14876095857109f1486e5f18c85069e2f525f1c349068a0d1c5f152198a9e15241ba87d68e6b061c02581a28e5f0d8c7d846818e6a1664397467d8d02165c33e52178f1e15ac05e8f6d0ca2083c90ac91710ab23dc42a52138e261c5c681521191b6242c907c843241b03740db520b8bb606aa900c4ed0ab947fe24d88f0a3fb1bf439651fb8dfa175c39651e185c6471616f8340a24f0dcc17950d5a38a4354893911ca1ab471486a51278efe449a8bfc2410f2245fa8e3c87311c1414e2f185e520a506660bf8037040e06628e2d1c522421df486951c58f021dec86b517d826e0af28bbc0a501cd44fe05280d0a2531e643cb87e2a1df46941a08705050d1dae37e87308ecf) (q (ReplayFast.packedGroup 6 0x3bc94d8fe4812b140c44a809481df017c048922b101208d4485920f01de3cc204ac1810129163e048802f251105b62c78083010e20a477a80f125223fc47988fe5030207547fd884b0bee4aa4802900f070e05b41629055203217bc820823504a606ec80a884522ba243430e88850db60e8c2239012a0830e1c13986db2026111c1d191cf208141560ea8ffb0302415494590131116111c46188e91092410411a8253037617ac80a504184e609ac35886cf03fa4054477c6270ca9212e4148ef51fe2163c9488fe503aa3fec0c08087010640242f89237058a410480c88ef046a06ec935884aa08307547fd90552452410291bc38906320a240b1815d201e3e147d2850502020f14448890d104e044a914c2350be20e240c082c505d206ec7d2884b10e6225c1e28505201d41062fa826b20820c640b6835102c64014118838f0676062c0f99247058141062f88389058a0ba47d28163201e3e142828101246e0f12414c58f010e020c9148fe503aa3fec7f89041105248e28aec3870b96172480b90130df2493c313915ca473403c7f290190bde4aa48028387030205b416288ef046a06ec422890d110a0e9426e928291df4a84139416d870e0c64144816302ba403c7c28fa5020213740b648298b1e41049549005070e17dc9148fe51fe207547fd80870106379482a9013201e4a2c4458889118623b446c884911de20a493d8f310dee187413a85cb202e136c94783190512058c0ae8f8524723e92947c2df05c6085237bc1810d621b3c80a85eb0472189c37b81bb0d2a0b143de8764a4f7403c9549005030245dc11a8253202a17ac0dd82c506320a240b1815d1f0a3e9408084dd023141062c79229010e020c8209008a4c314043b350419fca17c41c48ff103aa3fec0b1815d201e3e147d281010a0a49841e2900511261734476882f028a0b4c80c85f52082187292dc101028948e60808118a45306242fc81c903960dcc7f88245201e48e46f2925b05ba48a41a0525ba0321de47fd52398bf206240e482450396379484b922984424a8413a50538bf206240e490532011163e2c78059000a3cc484d8ef48b1f163c80c928f1fca496c91c92991f4a48a42f7818103720b2c0ae8ffaa4b74a3c7f2925b2012163c80c927b21363cc47f892290bde06040db82350472405494ec6cf04e54a662f7818105a648a40dc528fa4b64024947927b8bee0e4493d528fa5224a3c77a529181e23fc47a08f30a51f496c8048091255240141c3880b121a403c44283a509ba4a227a0c24b1e81496e92d802f24724a260b58f84a4b7163c02f92890121225692d8894a5134064408926b90e6225c935900ea4ff187431185cd0835163e2fa92ab0b1d4936442890d101602423b5c4650775163e3b58fe5249a40242c783910bea37940158033247240142e6840707aa0eec28a851b08c7118c22b855c8b1f403c02e927f0b1e3fea93fd00f00ba49fc048527d8b9a4a6293dc03324f9494e28a855c8b1f163c048524d8ed63f9402e9013201e3fc4926805d24a63fec0b18091005e3e12929c05d0122000c92592531f49492e02e82c90a0a051441788ed24954936407924d11860b149485275805e4a0a3b6c23501d51dae2fa8de503121db4804900f0392072c95482eb05e240147d283870066016c048880b121a22143b5924f074a405c2698ff10b961bf4395835504b11db60c485f50392414c7f840c3a022030c2d98ff10eda17dc938d2a90c3a401436d85bf20251db693a876d24e23f947f881d51ff6402480c805d0b1a16248078503112a223c461890b1092202493d92a1255d49ee80c805d05a63e94046802f02b23e1293ac76d24e23f947f881d51ff601742d9858b0b1217d482a8621202616f42df9017200a101c8079009253e3ed428083c50632223c158890b1f0a2024017808ca4e317e494e900ea4d7017c281520d8e020d023b6c76d0bee483284bc2eb05de0d023b6d0970ed9483690685b325111db6804920d0eda0624807900900be4a3a906d0130b7e40141c7920d0bee49ea906d009241a425e2fa9096a41b017c80985bd202e403c000881110e6225c28190190dfa162c2c48811101e21cc461889710920f1493585010a0a49d47f240c3a022030c90645ed80b649c2061c0c30b9217b42fb92888bdb030c82a90190b920204804805f0bda4aac2d185f91fca07547fd8ff10db6188c807841b0a06225444788c31216212440492b106320234015802f24723e142328131077d4ac60c082c5255f06ec956c23504e5235648688d50b254aae2e49288a0ab17242fa92888187030c2fb900f2552401401992ab1fca0174956861d0b96415480b52ada5423fc2955c0c3201e17dc94e52a98bee101c952c5cd0c414a760c481c91fe2092c798805924ca17342e59005202e49c60199055a49e41540465265a4e2406a061d00920264a747fd80c31fca49942d085950be617d480a862725494a9e9508622a54b40642f8818100be0e2480785031122223c486890b11aa20242c9808d0df200cc0179017200a3e14951c4f305621cc2932d013201e3fc402f92a301863f942f8929f0302017c932808d24724104019861d0b9a4012820c6cf202a11fc82052658712202c408890d10e6235444b86f724ca0f1294fc2c500be4a7c7d282e925474064281888f1216) (ReplayFast.packedGroup 6 0x10d20d5c187035506a60c381a8834b061c0d241a7830e069a1dfc38f077d18de3ce86368f6f1e5c3db47b58f2e1ed23d9c7970f650f561c883d4850f063414341a3830e068a3ddc7970f750eee1c783ba87730e3c1dc415980f205627a0c0751e813ebe1ba8faea02701f48f3500f871e433a804c5732341401622f83ba9ff70cec19b82f49fe300a42d181c89fcb131c291423380de062412581c8845b08b419882329f4b102440b4f8580ca060492d9223244d225e1fa88969e6301c440b4ef5807a225a74ec5fd102d162e2e9858a923b09cc8c6827491db0dcc8c848e180de21b22c6c1d70b1922a62a5915c910b0b741a043a3807202f41d1482f8bf648e2178c91d0c29030e925816701850716080923e82b3062417891f68187030c74e815903c23fec0e2805f20a6402231ec423102d07160ac8e9d018607847fd81d91fca071403e886d20321dd480741c581863a740ac81e11ff605740e2459183120b9c30181c6838b3e940e28f8501863a740ac81e124c5072e0c481cb03920b7412c41c581863a74804815903b23f940c481e11ff63fc40e280751e62164480c82e70c06071c12692548b23030c74e815903b23f9403a8f31001a0fb41c492350a1a22442c8890d01e2221431e8ef4838b3a7408080c320120fb41c4815903b23f940c481e11ff63fc44369019246a143444988ed105e051416281cb038a17fc939486d831221b20acce9d0186497c0ac488f80fa205a445c4e1104f231c0b6c9131151056674e88271fca017474e900f02b2492c44788271fca140406187750ef6406480b901b0a421bf47d2816d1f0a48ec44590050b7200cc93390130ba21eb43964827911e492c8e8900e82db1bf4061802f244a05b4080880b10220b1448688732166221441388e1202a178444b9005245a404c2da86b30c2948b62eb928d0f5a134c8fd82890231225e1c385b92481223e92581590a02403c74e80c320120e242f1805f078a223c48588090ef6405c9128f8501861dd480c888b200a203e019809082b3492c8078ff11d3a030c30487750ef6406480b901b0dfa495c7f281810bca017444b8fa505d23ed48598601202a10840ac8f85244a204440788731186238442481b70d1618542da90130dbe2e6a44bc0c30eea40643bd901724ae3f9402e8897244a02447c280331116401244bc0c324ae3f942f28811101e21cc4618897109248b41628fb50c0240248e3c389238d495e30182e71f6948062789200a497403c7fd87810185490e26f83a5870e0e920dcc181037116360c085e50b1948f61aa8340a4731f143b1523781e2023a31ecff11d3a030c00b925724b218f20b6c05b244a05b492d42e583120b928e8c0c3031247441738775203148960178090a38f14141e2505380ba414c0c48fe49167143c2a388b3120a22f2829c05d00b63f947d282e585ca4742808c07723d53e362718de5a4da22a2445c6fd0bae4a8a436c603252d086610c8340908b20448e386148def146c92945ed80ca48922c7c56d09f10b8e367861e8187030c1ec9011254e3fc216fc91f10da0caa0b6c82f11da2032061d01101863e342c780771e6201c474e807b1f4a01f47f285f700ae403c7f892a9200a4a9c1e482df20320b4c283923d070e16cc0b6928285bf0e1c16f86db202616fc945888b110a2434461884511d6236437b42df9bca18742cc85ed0ed203c416f82e31dea085413a458f80fa01dc79880711d3a01ec02b8fe51ff607547d282c91fe2163c2f785eb203240543678843200a00cc048880f11862124943901a908717dc93e458f83aa0b240c0925d037203c44218ef5121620242c74f8d818640447c6816720a548a608084dd007a0462829d01120a6030a82ac6fd0ec5414e7c6815d20a63f947c680571f4a3a7480485f10712403c28283c5112623b44178891121a209c0b18f85005e04040a282c506320a24089505380ea3cc42fc92292011164601781010b2202327c6d00920a601bc7f285f11ff601b47d282c90712015c82a47ef8a0a3e322c8c81110e6225c405890d0fde0e241e2859101c2002a829d00920a601e40a6814b1fca3fec74e81d5201e025480c85f50ed21bf43bf9016a0a73a747fd900900ae3e94829900f02d214147c692371fc93e361c48f8ca46f3a7403a8f3101e249da829d0091f4a3a747fd805720a63f9403a8f3120123a748298fe50bf248a693f8ff10d9e4952907c35505713e360ea8f8c8bdb17342e590050bda405a829c1d50be249727c6c5f120a60b2493740c381863a7480881671ff6403c7c68ff087a70e442fb840f07a513fe0c491d089f713ec2a584fe812b01a404a515d8a92148a82ad00f0a0a0f1444988ed105e05140809242877b0e3c1de5053912a0f12820c5970d513e363bf87792036405c80c86e50b96212e2fa861c90570cec12e476b882a4a920b6c03d09ba04041d28145110603be485882a81874044061816d01de3fc42fb85b324e1163616481b88b170e3c026876a81df03bc2c68fe503aa3fec804900f010e017c0b6858b0b1205747d28505078a224c476882f246e0b14942458da0a63fc2077d0091fe203bc7fd927500be05b42c685890122203c40488c31216212494d8fe5241e06dc7988829846a03b2077c16d0b6603bc001802f1f0a403c9328fe524963e32077c16d0b12)))) (q (q (ReplayFast.packedGroup 6 0x49bc81381df03a2076c8a29075217a43a47a085f91ef649dc11081cb00fa491a91cc0351dd20f641f383e1247149de01a8ee924de409c85e81df228a49d613a914f8dca453a939c6e704e949be01a8ee924ea43a4937907503b249ca93ac0351dd20784939d0bd228a49c610e9256a4df39fc85e8225844a08740d387350b2a165c14f81cb04b2005c0e381fb05c20d02112c2a9044949b62208b9280cb019416481b8a4d717640d4526784fa0dcc17b52658a92149a931c595034d497e1a891a2a4bb04c48bc52598292042a92bc5cf034d48ee26e83a4806b00d485e4225844a068a91cd12d221642762e688cea01b14141f183c491273e2c0e481a911da069a119c5db0351018e0d69118806b018c83a909d229608cc7bd8035248d20ee373861e87a7176c0d3403580c641d403780351e2e010404d840f227249648a2403580c641d427f82c500de05847cf82331ef6027c01a83d3081a0f5404d8501008e01140a7910b204e3f6c1c3817f00c20404806814487a7018c83a909d229608cc7bd847922590b8e10e81a680c7056c41d91451fb6018c88c807107a5018e0b08f9f22720b8c1198f7b00c617c48e385051126488492d82c9247120ee89c883b03ae074c8749257204d20ee89c923b04663dec0b08f9f05c620ec813913924af3ca4920c77b229920ee2f28063007616ec41d800703fa490446d9185036e08d413552418c2a1ac413a483b8bca20ec41e918511ba06dc30a823520c71ac413948fd808a068a171c3d922720b8c8a283e907ea44648858071008e026a171d13920c644b41ec82331ef6018c0c081611f3e1b9c171910b07ba446403885f70136187c02280410b96409c78b914d0526027c920803d070e040447e922885c70f641198f7b0b9a48fc17180712296491e23f9118a0c70f6489c83fb07c6451488c904d80e212da791c6d3229d17b6038840f013508ce92e806b0bda3c8c885923f228a011c04d8409223244e411983d902b63f6c0338505238e224c910925b058a059c87481d7209a41d2791d2390bda418c8139247228a075c7919074a48f011492b83d91e82103c20b85cf20ea44e488c912d034e17c410e8f170882491c92ec1611f3d491e1d092471105495e2f6806b01360114813816721d2418e0ee81cf228a3d0483a45ed80d644e40b08f9f20c6451491f910b007a17b402290270b8e059c874828f033620fc8ec9229248117b6035809b07b217b291fc047082a026a831d257247117b60359063228a3d0483a809b081e446489c85f102ce056c0b090e91fb617b47cf50638466418c89c42338bbe17941199074a0c7492c91f9063225948fe91f911900d6103404d523f8bc648fa92cc7812471495e3c09138a4ab092c073524b814a01ac074523fa47e491e7e491c72483056c7ed523f910622047cf878102ca43a291dc78121d1418e78b8fb70d621adc8a59063217948e60b390e8a46b17940ec81b688e301740ec922488d711ac2a68470874300f41d052318cda1bba485c25b12153ede7db891ea3a31344382810aa38f019c8e346318c624742916c5832457204c463522784fa0ae2911c2850b81485e12b8340a41707dc2d844f389e60efa8fbc59f0ced479e31a91d1814e07ea361c5f30b921b0c30e4d5d895e357247dc03911f53f0e21f8fc2874313741d051b98a0a496a8d4c37506814686032858c824b0494085491f8072247a8c8c5c30749462619682fca2bb17d431045ed8a0a17b2867c06f013541562fa9054a16748c427c491392263fb2854c4f70aae11a284ec06f121922964528886a0a713cc8c4501b89222ac23b5c5f50ed5406621880aea01b4884005500b86e646a2802c4411fa13ee60798ef29f6f46ec77a4fad8152115c7924f6d9dea16e401e88dd23a60e9277ac5b90c29225644a9016923f11047e148fb88820e821f2c8fb20160f9480e49139fea075c7f0490d849a242e2ff81c8920b044c47ed1d9001523ee1fd83e320190f5630283d491ef180c85448e380ba48aa46cc3751f590e8e1c383a28fdf01a43f748d7869e485a467c38f20090b8e2f982e2919b0e3c923400782fe001a461c78f1ed923063cb8fb8917f122c7db47ab8f1e1eaa0cec17f0339065e0bf8196833705fc0cd439f870e0e7a1d0c38707410e9e1c383a6837706040dd41b5830206d21e2c389078906de0c081b68f871e443e147bf8f221efa45ec78f23711e9e3c787a68f531e3c3d447c18f221f02440c3f51de9028e44080a290d3220443448239102208a456c8cf1199226646788ac90e7233c44c47fb90e61fea408c87310211fe646187f8913b23dc44e484d91ee213240fc8f7103d218e48288628c57244c31548139226204a3fac9130fe9226e489889a90df247c4374865923e2192452c8fd1149205648688148fd7242c3f546fb91f61bea315c8e30c55164e46c85929177235c2c945479182151a45cc8bd0a8d21c645f854690df22e42a348139176151a195c87106551fd6437832a8147204c051400b8fea002a3f5c7eb00151fe63fc800a8ff71fec005501780d249ba161c391058540560c3920a8b831e6c84e41998b820662792c3931e491ee63cb87b89f7f07747df425580ea0952384c79b0e1107ee0c581fa8fa71e643e947d78f321f5a3ecc7990fb107260c481c8838f06240e344358726) (q (ReplayFast.packedGroup 6 0x409c2dd90052296178412780351dd2024440582fb107a237c003861503fa1ac413a90bc905300ac8a280351dd248d411a8270844b401412780351dd220a47bd8059012220a47bd8225217920a641492252231089601a8ee900b2012c0159145229620248c2822520ea48e611c9234a00b00d48028ee8a44b01dc84d514f880a2122414d14b1052453a112c02b228a39fc10e81a7044a1764874877d2299453e23f8f7aa1c3490489c5005805e05ac7cf4829814a00d4774805f229600ac8a285e1049e05ac7cf9225101220a483a807501d100ae01590bc919f17342088848914f01448294849809a233a41dc5cf0bd30ab40d44221806a022c774406580f612da031c5c71fa100ae127802b00c644b411080650b9a452c23a91190bee453c30f4065a25a3c5c01a8ee9221611ac1f9926c80c744e401a8ee9114e00d4774802b1e2e00b4937824f2296018c88585cd1092177c2fb85f9223241d423f92391ef5018e01a8ee900563c5c016926f049e493403290270b8e088437380351dd200ac78b802d24de093c9278063229a202c2e5883d0c3e3f1c2fb83a310764462110c065204e17a4110912c8bd30f6401a8ee900563c5c016926f049e452c07b808f1016474c2f490e1221517a62e3900484430f642f44065806a3ba40158f17005a093c8a5822100ca177c2fb85f9223241d423f8f7b24de00d491c8ee880cb173c032912d0dce187c032912d044217a601a8ee900563c5c016926f049e452c20591190bd220ec0788f7b1e8241d491cd2691053461441481b69077452c2f486e7006a3ba40158f17005a49bc127808f101211fc8c28f7b1e8241d4559868b036d019641d910b006a3ba40158f17049e1224032483b8442173c0158f17049e452c01a8ee91076212489680f71552438620384752231212637384110c3d20ee8a585f7223211d4896841104df1b9c31142218b9e20ea0e5c42f0c6d06b613e82f680cb11ac07b84411555018e01a8ee9005a024404583d907c203c488c927f1ef500ae01a8ee900c600ac0189271204d018e0e586e724de093c8a580351dd2018c83a85eb00ca202404883d9247244642fb82c30c3e3dec2e78239204e21240db4065a29617ac0d690e903961b9c937824f230a01940db8fdb046a08e41378f7b043a088403990e080c7072c8a58f411ef611fc031526f806a3ba402e805920ea3d047bd5243806a3ba4453c83b07ee490a0d6c1631f3e49bc01a8ee9005e44e401a8ee900b6072c373824f229606b4311911907b217a404888a7238d212601a8ee90062212417d809107b2427689c83f72216013484e5239806a3ba491c83e1009a442a3b6c23511c5072e896914b03961db483a8f4124e51db68a5876d24e711e47bd476da29617ac01a8ee921d2093c052927324ea4a2488c8077080e442c019876d11c54a2623a914aa4eb49d4942c073213549fe03b84b6a4eb06bc8748fdb05f20b245bb5273806a3ba4923c3fd2271072e8a58e7f24ea088493990750bf23d040e592471ef549ce01a8ee9225a49cc93a821d204e00c40fe824f229601742f58091006a3ba402e80311016202441e9185032e06e41449284839701f40e55273806a3ba41f9883b248717348854ddb8bd6017407a8239011e41640db424fa29600d47748e7f049e00340159243228a4a246ed8f17009a012c024910b204e3e7c0e881db0b8e41d485e90e90bf23d040e58f7b04420164939912d01ea023440591d3247644e292ad10b006a3ba41fb91389bb742f492191450056003400780351dd2495483a81d103aa409c8748053009e442c7cf927f24aa41d46ed91190bd600d4774805d227211fc0468f7b101620248e99185249e453415780eb046a06ec942c2c5063149fe01a8ee9001a003c07880e91ef549be0ae8fda9bb700d477485f71bb603dc078912d1ef6102c1614ddb806a3ba402e808d1016474c6ed912d08820e8489c52559e823dec23f928b2231490e015800d001e00d477481d903be41d485e902700a6013c025910b1f3e3c5c921911908fe49547bd52438b7200d477483f903be409c85e81e121d2076483a8e7f250a18147bd81cb00b203c410d82a9011a069440585d923a6490c8a6424fa29600d47748e7f24de3c5c127927f204e4a248a281d903c20fb483a90e9217a4a3c88c5289a4fe409c2e790bd107744e41ec80351dd20fac1fe9119225a17dc41d527f806a3ba41ec81df03a2451483a927f223201f425b527f806a3ba41f59138849f00d4774802d1cfe49fc88c824f1ef60164078808d10162054944914503b207840ef907521d242f4813928f80fa18140e5928d84360aa40d15289806a3ba4078809f2512409c0e8907500fa4a2e23c8ddb22594a262fb80351dd200b42e781a703fa030421b928722161104896840b0c3e1b9c85e5287880e0eea127c0351dd200b49429145049e42f48968f4101ee41d40e8805d03aa409c04690e90b9e202c0d491d3055e4534954910b249e44e2942c077006a3ba40ec9075217a092c941c605039149fe01a8ee91cfe11d4896847f1ef6093c8a281d903c2077c83a90e9217a409c03a824b2386072416e82e10b2a49ee0d481a7055249de1098340849f00d47748e7f217a3d0483a81d103aa409c87485cf0352069c10d8213053e0d0412781cca4df452c01a8ee91cfe) (ReplayFast.packedGroup 6 0x1c1108253217908860768006836b17cc365861c817f01dc74e40ab89be4642042c00f01560ad40d44065900221c201ac0751215001e01a8ee9000e41d4032808503a208840279026810b01940b190e9044a00d47748f7b00b202fc8858033010a023c4049185000e41d401583d11fb60b242c681b5228a08d494e90bc87a3055403243cf8b4e1cc2042d139005600d47748f7b217a03d489686d500ca089405f910b0066001c83a8059012220248c2816302aa43a47ed87ef0b1a44640429144844b02fc92a422180ca001c83a80351dd207440ea81d9204e43a441d9144817f02fc78b816b00c902fe0328051017e4514110905321c108860039075006a3ba405f91450bca3dec0ec83d9108a20248c280590372089411090e8844b001c83a8065059205547ed422182c6019205fcf7b017e1044112912c817f01942e6802b0be602c402883bd077613c405f846d03371b3430f40bf8b9a019402883bb017e44647bd845308ee44b205fc5cd00ca00ac2f98051080e0ef427680bf0aa612dc1e7807b0a4d02fe03285cd00a2101c1de84f1250e00ac058846d0d9a12ea045c04b034d01967cf80351dd2066c874800720ea07540178f7b00b201942c48221225a03d4045880b101220f48c281b7217a08d41e8827103fa02fc0cb902687a33c8c01540bf806a3ba47cf802f000e41d40cd90e903aa3dec02c80f50116202c40a81fd043a3c5c04f80be844301942c48f9f006a3ba40cd90e9000e41d40ea802f1ef6016422290bd07a20244471880b046a205441e827103fa065c110902689df21d41c04197851e065a1e8c44500ca16cc01583d9244a45142f9861e80cb3e7c01a8ee9033643a4003907503aa00bc7bd805900ca45141e8900501210f46003907500ca45141e8912d217a3e7c22280351dd2066c874802f1ef601644058809102a20f48c28fbf246a409c11a827103fa088610e8f17013e03c405f406587a244b485e8f9f088a00d4774819b21d2001c83a81d5005e3dec1108809230a09cc11a8064844300d477480590442024407883d9213a3c5a032c00720ea00d477481d51ef601640db81b50be20b2488c8fdb08160192222c02b0daa42f21e8cf9f006a3ba40cd90e9000e41d40ea802f1ef6016401580f501160bec46f83d10d6242f436791450bca0ffc30a43d1806a3ba4923819b21d2001c83a80351dd207547cf802f1ef6016407a808b10160f448a2802b0be6474c23b9119227248ec93e910a87a300d47748f9f005e001c83a819b21d207547bd805901ea022c4049185246a4ab485e419b806a3ba47cf802f000e41d47bd8059033645140ec85e5217a44e420084711016202417d91d3230a237c44b9235221608d41e890630c290f462d985bb0b6e409c8a680530409040e2ed81028337001c83a80351dd2111481381d1005e3dec02c819b01220f4485e419ba17a066c1e8d2432271066e01586cf1016474c89c80351dd200bc0cd85b30b9a0f42222c02b0b9e42f4367903c87a348ec885426d809e20ea127c701050d089620384772231001e00390bc8437176c02983be83f702a47924007805617fc01a8ee91cfe093400381c9038e005c006821b0d9e45140f081df21d2409c17082dd251a0d04109863503f5086e015824d0bfe4104015824d0bfe072400681c7006a3ba473f819b228a07840ef90e9204e0b8416e927a833740f4015400780560934003929d2289001e01585ff1ef600d4774800703360f641f6888f2231066e01a8ee900b2211478b819b204e00c4048419b806a3ba410e804b034e176c407910a800f00ac12685ff1ef639fc00390270392071c006807d223211dc89686d507a21aa41ba85970c6a069c0d4821b20bd02de2d385970e61001e405883d006a3ba4018800703fa16ec17d88df005609342ff81c900fa44641f685e30c2a1ac4136402b816e00ac8a2914b049e490422290270b7617840cd8615044a3c5c85e86b1006a3ba401684ef101620f400381fd04e902de05b8fdb217a066c414907500f200d477480591e7a3dea0cdd241044a3c5c12780351dd2237c17d8001006a3ba412782251e2e49040cd4829806a3ba48a5824f00ba49041128f170056451422290270b7600b42f086150d6213bc4058809107a461400381fd105121160168059246d111689c84452482089478b824f006a3ba42778001800a0002277d241006a3ba41128f17005a093c04840b7a48200d477482251e2e00b4127805b012202dc8139139088b13bc222910a89df202c8e99241006a3ba41128f17005a00ac8a285b92476493c7cf914d09ab013c15b926a888b00ac8a285db00a61e043bd90e9229a081615781a88207014c1de40b7806a3ba402d9241044a3c5c8a5802b228a178412785bb020644b405b9119040a20247e491c7227108161279241006a3ba41128f1700b600b4048419b805a48ca081c02d0bc203dc35b8845011d02de01591450b7605fc01a8ee900b649041128f17005a452c2f0824f1cfa44e4048880b10120bec8e9883d11be001c0cd8615040a1ac43c0877b016e13bc88540b7870e48ec7e883a5087a111405b84d50fd6040c14c886f10bd49060159145244b00d48028ee8844b00ac8a280351dd20894802c4012271089685e80351dd2089402c8f7b00ba41d402b824b22ed08960159145044a))) (q (ReplayFast.packedGroup 6 0x2a5454892e30b2d4cae094835302e5165e37686eb04d212242598c1f1a8a02f432884270b2d4c3e1a8826903424bb60f7822aa5c71a6434e85b0a5b315d496c44b786da12da422c36b10893c763c88f1ca58b0f7c995529f8bca4c3a0ccc393258900de02e8198805700dc015526d8ac249b27dbc3f11f6d0ee62eb83b8a4770dd494f5239898e4b02806c48b25d93ece2b992e2907b0d4c7d94471880211c20cbc03b032d019e033900c8f2b017491c4793807a48ea37dc7930df518ae3ca862a80c70dac41e403f807e018a112c06904494bee2ec92faa29b15a48a6527987ee49e2055c03d0155493e1a7924ea2c30d248b04fc590423f12832d0650ede1ddc3ba90de89e7175c27943d380a60f4a966c57725990f5603e83d4a02b014c80a534d8f2e0d6c3dd866f0cba157426685b0a6930dc48b5916326914d2e8208dd907094d269a181790e6e04e429353478ac6128c2c25275a4ea08229a2c13502e54d0e1b887bea6830d54098872705790ef61a3837a87730ee42ba83bca67f45ac8b18179059a1efa6cecd9d0ab94cf647682729eb73d6c0bc533b860e0e0a99cc17b08a603f299bc5831bb21efa792c4510b09029612f8263014a3c9299ac34911094cce25380faa40301449009118a66319d43dc532f86ee1a7c3ea532d8ba24c0a995c0330b72178c048880b1012474c7e483a50a5e0f1291ac37701d9413690281769e5f017491a44f380a213ca47dc41520990e8647d8eed074210fc7a8931b1e5e171e01f85c707490e861d0839f1e36171c2e18f2f09aa3d52994ce931e9e076479a52518bfa1a92178c5d124a106de17881b6a0d7007483553278dfa16c2992c5b91fa14c8e2029320a3d347a43d4532188ba403a98fc3c90a494c6e025931aa60f1724983531d80a6461a98dc5d5044e069a98cc41901354c5e36d85c90cf54a462fd86a8a30f087c94842058bb208127e3d1871f8d4c5629391eaa62708140d49311855a13e2452c8a51fa14c3e2da81d90c294a0e03e9282a61b215443d530b9f564c268b588d2a60f1b5c30e53058be61a922d3c5a70cfd00060168000878b017c1e253038c5a416a980c38f0722107a0ccc1d5012100ae0158198a5ff017c07b808ca4b7016c92d52fd86c60dfa460c56f06aa230297dc2af03494be632c86650b614bde1ca83910a494bd64338878a5e71e74319855ca5e312cc3348573098e0ea496b84f522a63e0a977c4c709ed4bb62b1844ea5d7198c32b85b0a5d31c7c39285b0a5cf20ec6ec8582a2ff07a406e917ea5cb16842ca8730a2ff0dbc349917ea5c719a423752e181b612640bd92dfa3e2161a96ec58701f64b6e41188d0a5b305cc453846aa5af185c1e38418877b175c45383bd25ab03340b952d38aae154c29352d182f608468f88582841b084418f820ca22343fc76f83e12221024e3638092a59f0fcc1f88ee6a213440476983ff22114b361ad87b68b2f15ac2cb924ea48f15dc923526982520afa132c34724d10986132833704c14b2e3348466a593130443752c78d3e4afa962c0290b5610d294fc75f253d31c6187830918e14b0e34090c0a58304ac27b52bf86ee1f6295ec37d2577455c3df52b9913a20da95bc0db02f94ad638987171a4d4ace42b823aa56317640d352af8c06071a956c56511794aae08e92a7899e042a952c07523854a8e0f480e5048122ae4558914a5431a2494e529f829e0bda94ec3710f814a6e30890baa53304a415c5297a1061eb4843429d86960644188829ca52317540d348158482205424243cf8ba20f3c33d528f8ad61ea2946c705020d48260699208a5170b7c428820aa4ff49fc12052899ff242fc943c5d5034949fe41c885aa4fb06c411d527ba3660a5a93ac329052d49ce42b8240a4e3158429b857ea4df17642ea87baa4db14dc272526983d2083a92ac191052d493e328856b0f55491e1ad91d4918715ac4615243821a138a227c427089d490629787110f0d48f634090f0a46f174404948ab91561392919c1af0e6e0be2893c1bd224d48963fc8592a323199c32d85b0a2cf0d943df514d869a1c6c3d34517898214bc3a084e50a2e1efa820c3712081452e186837ca28b154c23651398c22420221cc86f115610e4270512d91e61e9a88cc5d30779442e41087a682fb0da40a1874902fa0b64874c867106943862eb83baa17b17fc0e3509d8d3e0ddc12f807504c521163a187bf108a1e1283ad1630f81241e44c8906a0c7132c085505383a240d2820c6870f81409e8b987a6a00b1d043df4fdb8baa06a27dfc6110d813ece09482bc9f3f131c2924f7b884e121279ec6110f093c9603a80289e4719ac8ea4f17923222b42bf4ee9a2e63f4a73fd203090939f6299858692170dc48b387be916b1a4c3e048a1924245cc45e48978f822284242488f85820cec11548858ad21c443d3485fa3561e9a42ec787108b1ffc49148419156138241ec7530f7d20ee1b587430f7d20a62fc81c6902b217445147ef916a249a366c6011e6118d62ec81a48c3f10d42ae4597922e2274227458d8ba21cb42d386768b13013c0d144f182721cdc17b44ed8b9e069225bc0bd01b205ec7d98453903e20da222c373110a099a1e8c5cf056b01140d341b58b9606d2112c5f1036d0886398872b04fa48f2083c107050d00ae42082fb0003000404840078056) (q (ReplayFast.packedGroup 6 0xe0c43a887710f645ac8b9881f266a13441ae817a8b83087410d857102e513461a8879902c6059c18b8d6108461084980853d09a21f6c2a8854902e602c410a80fb054648742478d3289a30d448d2860109a20cec0f988cd058113463008351234a0d04118828104fe032c0628769079200a2205cfab16c50a7e45b811901b603b41a4835105fe122437483a1066e0d741bd887b103e03ec0588f7904620abc14f8f7687430d443cc87d90faa15242bc8591234a057418b816302ce05cc980821501960314140827f00521da4300807e82331b4c36786970d361b5428c80db02321f447bc8f810eea3dda08cc0db0a320d443cc81190a92058c0b9821505463ddc7bc829f8ef63dfa08cc3510f321f5c18b816302ce35842118421234a14f446682c106760a04118876903f605c49294067916e0a7c20584d10c2e1b8c17f838310ee45cc1ec80ed01b64cd47a98f4b062e05740b18167038e3c7c78d8e931e9a3cd4080802f0bd6046441291d91f92222403383a11e92101c7a344d18dde122445b82ff070621ec40f80ed01b63d3c07d80b11e9a08b43bd82af1ea9102e45b834906a20bfc37686f10c2e1224076841708160c5c0e3815d02c601fc2e08335066e0d74115822f06f6061c0cf80b1018a21ec40f80fb138600a408584d1099e15443b487d2938703744e145c18f321f643ea91a50a9215e40b98769018a032c2d691d100510a7e3cc86970d3644d436586d10f8a1f2c3e4835102c6059c9b993010846469414f822b045a0cec7d6817105823f04922429f855e0a7c0d0821b0b8216c289ac8b721b303b484fc0db1eb122de1a8879906ee09a40f79193045517160ad84208a7b0d4414f9276854301341df419d8a7a343c0ce8bfb0c960a843f488b704e2343c5c585c50b924a6a45bc3771a1e2e2c13a929b0b921b0c42587d485431fa49af419d8a7a22dc3f4819d054219cc2e2cc3f1a1e2e2c139861121761b0c30e884b0bf21ebc81d81b119750a86687819d19ea129c13984b92155067650a8a1905fe1e641bb88ed231a32ec13b8281033a198433985b10d464afc2bc92b71a0d0676687849b06ee1e648c682a1053e0a8c0fe84b92266030c7cd85c50e2200ec0ce883f23b2046a6a8c461097122de29e87e91aa222dc1399372916f343c67a84a7116d3546687879906ee126c9b788b79a1e436467a48438846106403891ea8d0b01bc8e1453d85fe0f641a486850c721fa46a8838310ee45cc3d287a90ad209d40b1816702ba3e4c75d8fcf216a00bc08d91db23b222dc444853d24f214143bd9093213e210c85d4d518c720d2417f838310ee21ec8b988f50f5215ac31c8d511ac22e9424d8fbe9aa335846a14c6383de0d448c98228923b12e424d90aa8d0b1fa434248298752119a342c82904ea42fc13a82ff070621ec47a887722e621d48b5834907b20c5c0b3815d02c63aec7e78f93216a00bc080891d0c962d643088885093642ec08c90ab0d7e209420586851f92471c84f491d99ba0d7c6aa482986920bfc1c1887710f645cc47a891d07b209cc18b816702ba058c75d8fcf1f2642d40178c63251e4dcc5d28ccd189e18440d890bb105240ea631c10118c633745dd88850362046481d88252026071c7e4909f0bbe471a48ec79906ee07bc9bc8d5126de4a3c3cc8ba50972126c44286111a6644ac35f891d02c61a0c151937b0fa935464428d5102624dbc4428d511a8612e42b5848f224a1e9c3bd87710e1644ac89a937b89f60ebc425537986a208ac9bbc29f06814dd609b8172a6e70d442ba80cf02e60ab411653718d4616c29b7c1ef06a2033c8c6829f04614db63ab85b0a6d7037424780fca1b312e486c5363a6c632a29b4c0bd26cf123c22753518ca24d429b2c1f303954d8e64093618692463a9adc35f10414d561b1817a9ac315d46b0517586ae033c11751538d42072a6b0c357019e058c0b94d5581b605ea120cd131ad232ac1a482411ac245cc44285711aa9451e4028380952b07cc31b42419ad2344c3f18241152a358643b8596952b18e4689834922e622143d287a91aaa1c2c2b5935a85570bfc1c142419a260d241558d610b2e21dc8b988851aaa0d4c09b81730482186430b8bbf0626422c3738a95057e0b8e02582e2952b2a54548870b0e421e9c2d8856b228e3512120c3490b2e21dc8b988851aaa04dc1a98241057a09f4670830921ce43c43bd90e28b2f0d249aa42418e160d2444287a71aaa15ac39487211a8a165c259935d18ce1bac60f836103d23ea4341887510ae037412051478752454a6b0cd1306920aac17f838310ee45cc4428d55026e358460f88c31a8a12cc1d484670aae13da6b0cd1306920bfc1c1887722e622146aa887522d6451c6a2856b0f4e1c2c18b921d19c2131c1af8d6121d7050c0bc42ab8556359c689834921d618248ba8d451ace451c60f864b26bf09d485f514786a6451a8bac649094e45d494750eba6be359c60f864b21d54d7e1a98d6721d619246a29147819e44ee0948172a1d743ac8a3878122750aae6b38d1306920bfc1c1887722e622146aa82ab251e4d6a9aec351026e033c0b9528f8c924a3a9add3591a890aae38582b105561e9c3d2856b0c9605cc6a280cf183d4d6609b9357875213ea9aac36307014d4e116823103de09ca9a8c0bd041d4d3e0b582b88b2f) (ReplayFast.packedGroup 6 0x6ce65d836903661a0c5c580db1a1e126c0bd883711ea467a0d9d38b06ee0f640d987e90fa9238e13f918c8367036c65d836902f620d44338d0f09361cdc1bb82350f322e2c99c80870fd24afc2bc8d07028606cc16dc277231906ce16d82d90366238a9c5ccbb1a1e30fc06c83690d163eac41b8859048606c45c55389833e04b415f53878aea33d2099c13325a93cde7a292a5205505f69b08a190a2a4d8c1208f3702fa4e1c34f937384fa0d4c094883d057217647ab81a70fee012c9b9538784fa2fec61f865919ea4ac62ba92b082fb4d8479b851526c632ec5fd80db06d205ec41988371136207c9ac8cf506a604a42ba8173018e03340588a1514322e2c958830b04ee09fc07c817d00520204683814d02d14e1641988530fea082413b818f05713cde28a936304823cdc9af9380a6df03641b6817a9e6f4d8428a9363048232ec5c587990616036c79b83770d3e4dbc3fb8579231a341c13b817c9e6f32ec06d8b8b061630fc07681b11e6e470c094809700f205a29c1c3a925dd3c0632880bd1e014d3e1a88217269d4e061a8837504fa1e64094883d06820ae40d0821702e615c439585a10eae0bd417b937f80f207229bec72b0579473e8e78654a6f722dc1bf53738a9205ca9b7c26903de46bc30181cca6db0c4c1848b7aa5630d4c41e812902e60ae406692b0a6d70afc1e984faa6bf09f41bb879923194d662b5865126d14d5609c8168a653036c07682711eb14a6e0f98340a4ff0cec1988f46a4fb126c07e470985021c2293bc38124a721d4922d16b1aa9490602781a695130d7c1c049ab934e26ac2d84a85950a2a242d8520b8f5247ae8a3891aa3b70d4409b857102e6089c15f4fb584fe00a27bcc575232d3a562ba913a920f1a8435183770f321bce1a8918d234a0a042d84515a6c609040ce80671d2a145413585150de62fec61f865919ea12cc8ed8515120e2fec61f865919ea12cc7bc86ee8de7241c5fd8c3f0cb233d413584b30de63de630b8b8b187e036407683171976071c0d88f34920f2fec61f81e90d0603743c4cfab06da49fa32cc1e911ad14565fd86590a2a18e437086db248a3de467a45158d3e2fec1a782ff0cca33d425987890dca0bfc1a98575062e32ec094817302ce108c21083a908ae33fc28a88850af2245468387ff0e9249023c4c4b30d3e4afc99786eb0a92154c2bc87370c12119c6838397075233fc38885690a5e13043c4890709c119962b58651241519665fd834f23d618e492986590cca12cc8ed869f0966285450c92bf265e1bcc2bc8f810c2e036c6838cbb1f6a050c9ac817719fe20cc388856922e61eaa929d1eb0c722fec67a92458ad6482e05e88c3122e22749b351eb8d3e2fec8f58cf509661bbc30c861706ee2fec1a78a190f320d4c2ba8317025232ec0e68173067603347a3925706d20b043908cff110a036c48791efa2d605ea8f5c69f06ee0d3c3cc856b0ca202f43d48917113a0d4c8f586ef0c2e235c0f3905f039947ae244844ea3b71b5c7bc51938aea05ca89ac0b102e541ae98d82c09f5b1c2c1604f818eba4db27bcc57506a604a40b3817308ca108a0e6c25f039a098a381c35304fa3d5a28ac7990fee157430087030a2a1da27abc3770f321d743ab8f469e93036c07d4f47a34a482c1a04f3384ee0cec16b81af04cd3c7e02592569e37460c0b94e9585fe39fe1c188b790ea1f368b585c186c63552268c0d308930e0c43a916b26a90a7e1e9841e839b01d47c5406780ce07343368cf5053e087c37086db04d22e2c61f80d906da03b42478f712672077c061429f8cda33d42b5829e8743036c7a5429f8cda33d424784270c720a7c63180db1a6630fc7d58833113611241cb83a10db23d2a1d0c42701b6123c7d588371002120c1e0881f26d6020420f429f8cda33d424784270d061a7c61f80dd1cfe3eaa0e6c06707422e2c45b8c3f05fe037474a836d1f5620cc41b883522e6207c42c880110ce073414f86e509a20dd43e687c7197606c411d831f0652221416a817d19fe04e49248d0689a33eac41b8859103e20cc8b9836d01ba13444428317063e49f465d429f916e30fc74a836d1f5620dc40f88591002073407680dd17161bac30b829f06ea32ec0e381b11e76123c6b08cf4853f0d443cc87d90faa15e429e831702c60a7a0e6cc3f01ba2e2c1a884890966073407d80fd19ea02c4040842709060c5c0b183c11976107c0d885c10476079c1184e95916e30fc06e8b8b0d060db47d5883710b2090c376c1b1062e32ea1d0c067116e30fc06e83a101da3eac41b881f0dda30fc06e8b8b1d2a1b8c0b393291e9e3d342c88f568ddb1bb437884890966104467a8f5101f63bbe2238f46874322dc61f80dd0d0603b47d5883710020e8474acf4b091e4dcc67a43a1891212cc242842719e9019e03386391d2a1b2410f86df0db609a41a4835105fe03b41d0833506ba0dec43b917302c60b0438587a49d2b18e41a482ff18c6036c7a68f5907061b5c43b8f4f22e61dec3d240eba0d616c401180ea9a670ddc8f74c638f3203b41bb81ef18c6427484d411985020d02033c11900cd270e06c817a8817050c0ba429f8ed23ed414082c0823322dc17f81190dca185c37380ed01b60e0c7ba887502ce45ac18b8e950816071c07b8f431dde074410e8f328233046417f80db053e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e49298d070e9203640a18f2c9d53084c18b8ea8a46748cc757517b91ce1952754c21327c6065c14493e7187e09cc65d83670362059c7548eaf011233ac8bd81b29d534f8c0cb82890dd21b943f1806719d60224754528f910a4a3c67f8cf526bb15c49ae53e7832e2e2a15dc1a10b960aea6f3ce2d1cee07746f351e79c5a39dc0f08d8a9e17479c78553e58c3a40f42fa87d4a70302040b4406386e2018c0a1921ea40f0db49e64e91854a0d02109c19727023a4413e835102520ae410e8213240d3cae0e486031e43056c17b4e91987e03645c58cbb038e1a148e192a50bf201e4748814324a6341a748ce911e4207847955381832e30fc06c836d27ca32ec13e82f505e61cdc09c81751072249c9c086930f854e060cb93811a254f960cb8b8b04e630fc0d880d906da4f8c0cb8351051204a48c98cf527ca1ef49f3817d011233aa9f3c7bd02fa33ac250c4a1267148968258eaf03b63faa8bdd22522f622d29f2c7e30616412a9dbc351033e4eda9f1c1971a214e5e1a88341272e04b484c53b183de09748d780d30d064ec40bd53e184c609742ff93df80de3e2a9eec6670d321a74971879b0de54f6e77f8eb501e23d329e6c68913864ec68b2929c98cf0ddc633530f86a2464c06782ad0451199e333930ea6eb032c11452258d2648929b6c57126e93aa67548eaca4a74abc80991c300f214a2754cea907f63aaa919cea303a63b9a912c0dd04853d5e2b58b6386921e9a4dfc75f0fb518c64df8382832f065c318836516c60e041a3838306262d6266fc23b029e4f725b1c631137f0d94929419799be04a41aa857702e618c41b287bd2326032c0cb82ff062e0e0c43a9163276220fc3f388c1259a491c3928223077e42d47c9909309ba20ec669483f83de0d5433582690f76151e157822a832f04a466f83550aee05cc065919303fa18c43de8289176e1c2c3938725077e26fc2a387e7248e088c1138f932116424c7fc8313032e20fc8ec93cd0005151e3cb88ed06aa464c3358269248e4db41c192971f1241e443a880522c620ec3c88cd3199a159c26b843b0a8d26fe66f8631137e2d8a5dbc12906aa3d5a5b1c12906aa15dc0b987bd0fce491c111822721160ae413e936c937f04a466f83550aee05cc06591930c620d9433592470f761c2c3938725077e4f6c13e82b9043a26fc1c08383063e489441b883910b2249c1b2900506262d8c06d8bb7268608ec0a79232a7bb06bc17c522586ca48924dfc36510ea45ac8b189bf244b0c4c4e18b62937f4a5c7c49079070e16fc01e93430e7e1ce44e1817b253a035c06a8179137e189c0809224a7b718c41b2936d276221d41c153b1a2d64ec44e18c30a69f4d3c1a053d98e6e242a9e8c73726854ef678180f11eb1337e9b0863119be307499ec34706ca49da66fd3610c624cf418b8bbd19be4e663a1933b10ea458c9a1533da6c218c43de87e3277a38b4845838310ea458c9cc9343267a1d0c66f53bd86262ef29ccc36522d6458c4e1817b26864a7463280d30e861a0c0f7826919be0dcc131537387a60afa8f3c0f11d913d5e2bb926902e6089c3dd4f538d461fda633c6a30d421bca547c66d045918c69b093bf06a604a49e8827d062e20f415c85d90c6223b45478577011605ca547c27d06a64efc1b9834111da04a418b82b9107a17646b48a8f1eae0bd412b93728c634f4413e831702520d4c15c9361277e4ef42bb817301620d8c7a992470c72089c318834106ea319c60f919b84ca0d1c42993989ea704a49b093d1277a0d8c1a9857702e602c413e831726820ae40c7883d0e164efc7a98c6701b2466c60f834703d20e049868208a3370d4c2bb81730162464c10e8d4504362efc1899297070641e443d843f23353d4e13e8317107a1eb409483530aee05cc05883750fba0d049a791e704e20d8c07680db1ea23d4c6aa883722d6207c43a80fb07021ad41a38c1aa77b0c5c6b49381183a0d1c9de53d589364f529ebc07300d605a29eacd5527a7036c9c553af85fe4eba9e8c36326da4eba9e7c35f06124eba9e6c4dd21694f2e18f823aa793129c9e3c0fb248a20629e2c0db1ec54e469c88382a7871c9c9ab53c1893603ea9dfc7990f2e35a29decc6527430d849d053bba2d64dba9dcd25307794ede09682b8a76b19a43dc53b386ca4dea9d8d16310754ebe929838298c709a434f8c631a654eb627f8528a75705341e4852882370e64226411789fe099a001c11b0006045a9d4d21f268513c69a184f102f14e9e2a5855708dd482694e920902f545162a49144a73f0d849cf8fa8a74b04a48c953a386ca4e861c0939f90ea45ac4e1539d8abe44d2896c56b22594a6e3ce929aa73701ac04d4bcd82f603645e65193819e464a9ccc87707014e5e1a883410572067c84c539586c60d249c9c381272321d49c7d16b1f554e3624a938ba33620da9b1c4950786120a78dc37b22da05e2478c70b0483131c90e41e58112184c0f241b3a6c205f4687851526c609040d98bfb11e24d849b1817d048214540d98bfb1a1e192c9c58c3f1a1e192c3f48f1b257e0c942a48e950936036c40d80fb06a604a489a538b83d23a548cfc83326dd23c6341849b01b623c278dcd0f0fd24afc2a4849b01b605ec41b83530252207c78d4e95869e214c1079351016233d41a98e9483671e640d988ed2701) (q (ReplayFast.packedGroup 6 0x58c26b8d0f0c22358467a8367094e18e42bb81730162036407d882311f21b021b3c4d71a1e2e2c61f8085062e32ec0d8836702c6019c1a88cf5094e15dc0b987bb01620abc06c822b01f6079c959881889af30fc04283171976359c033422d86d24ce2042c08500ce135c13e822c89af019c042819717160d4465d8de704d2343c2bb921f02522edc67a81730e4e1c941b484a7019633fc1df830b0ace12e46aa84271f2a3874863883309ae204a6f3c1971976019c0428273187e359e3358c67a48e1f7406c8ea91a2508b61a88577025205cc10e82b8810b0214033879711da08b22c8c14b224d08b60338bb7032e2e2c03380851ace285450c879711c607bc1a8871f0e4a15dc09486c3045a05cc052866b265a319c2c84d67810a0ddc1b982f7832e32ec17b8d12845b0d44116934f18c70cec153822a845b0d4411682b702e502166318197171630fc0428f4b197606c4185902a98c70d746318375032e30fc68989c31072249c45a4ce181e23ac2631c197171632ec61f81b10616036479b486786a20adc113817285631e5c9bc42198f2e0d442bb92cd248e0ac4151821902e520d675d903b03a23fe23d0ce9903a63a922a3c3510a8e1ed2361c351033e4dd235dc5a30b521a922c8c1ef235e164435d82132272359a35dc351207a1b0c0d0822a8b23084c1858ce0894317fc35341c386e209f417a81c30e6e04e49d442f78e8603e606d890a80cf03e40cb806706ba0ddc1b98cbb1a26036c3d042e18d064a7207cc1971716065c03380f927c61ef414481b319d630fc77680d906ba487c2508cf481f3019c0cb80f905ee0b848098cbb0b22470c03c8d130a521f8c683874322363f7c282914285ef03e40d78197187e019c1ae833527c6065c06c89c3243e20f4419883719ea1c2c8b988590ad64f2c3d342db8e82242a07cc06701f20c5c1bc42bba40e343a07cc19701f2344c61f8a151432019c19b833506a20de406c93b702520ae410e81730a9a0aec0a3814b005203b405740f9832e30fc033835d066a0d441bc80d913860c5c41e8129106e0ae440f81a1171603e407693e885774f6417c40f9862e0d44040815b01f20be405886fd26da1caa0cec15b0a51019e9f181970512019c0ce86bb05760bdc3de87990a2a20d447682db197520d66758c631a1e12b412d84bb07410b6e63182ff035e07bc13189251a0e0da40698799028605ec41a886705b60b5217bc2bb062e0bda15dc06705761e64476819700ce0aec65d83691bce1a0c34f8d0f01b6126c9524de780ce067435d8de70d76019c0f78263032e32ec9f1819d05761ef4144817d19d62e2c0e680890c2646742fc830b1d89379e0f7826300ea0d4484d91a3045207340d0921f23ed0aee0ce8197142a286403382f704fa06fc4768f2d1716068433382bb0fca379a17bc197142a286403382f727ba019c35d81971976344c1b881ef04c6034c3d0c17b1072249c41d42f7832e0bda35dc19700ce09a46878b8b033a09349f182890d761ef43cc8eed124a341c47687a1197524962bc87e9257d1e861b4814324fa05e235dc19700ce09a417bcd0f2302344a0cec19700ce07bc9f1828905ee1aec8d7825d0d06034c8b487990d3e06744768d0f19d632ec25683691aaa20dc4008485084e4c3c67a46bb80ce4f8c0cb828904d22e2c68786bb0f7a1e6477688ed19760da493e8d548d77065c03382691a1e2e2c17b82ff03de4f8c689831719763d3c1338683253a2484491892522e61ffc47a87430c223cf435d87a1251d3d3e68980d3205a1d0c65d42f7832e019c0f78f4f235e097434180d31f0e343c8b482f700e6126c0e18cbb06d24a966aa8837100212142138cf5243f0d449d251698426344a7c3d1af142a28649ee4f4f80ce065c7c386831e9e32ec0e1813926be344c1b8921f25393d3e7c3819700ce09a46878b8b27c60a241b491690f7a3d3a93ec837103e3cd28b4c19706d21a0c689929d124e20e46aa4f87832e019c0f7826701a63e1c65d827d05ea1cdc9af902d9216344a7c3c06703de099c069819704d2343c5c593e305120da47c387bd1dda126c99c4f8781a6343c8b48d129e9f355441b881f1dda3cd606d927c9ddb02247764f2d91da1e6c3ce85b08ddb0f7c76a42f783de0d443cc80e92136008c11481a118cd084e1b893b0838709f41794067832e070c7968197187e070c10993e700ce1bb481d4067832e084c0e18c3f27ce4f8c14487e30fd2019c675808902ce0c5c17b8cba9e57107c25a42f783623a920e3d3bd1d75070e10981971e6a021661f8a1514320d445c58f2b038e09f406c8129107a4a6c15c81a1010a01e40e1932705ed02160e485f927e202147a741c7987e2e2c0e392a50bf203747a74f35832e084c79a8cbb1e9709f41798a191716056c9f7814b028e4e5a79ac197187e084c1a88b8b036203640948f3523263e1c7a5807300d64d547d34f4b9bd20d447dd9177068208a49b682a719fe086c81b84df20593bb60d98cea9d273a4c77680f71e950aee1a882ba9e9f3a4c7a78f44a7e335d470181e11c193cae342806f04fa3caa759ce931d1e03cc7594f4f83c23d3a9f7d3ef1c05021604280e6a7df37a40ea8d74a7db40f430e93eb8bea1f6a9f4cf351d2607547a24ea98e86242a109c19704263aa4796c317187e16448e192a51976) (ReplayFast.packedGroup 6 0x3b040788f5c99c33bec6708f4490bb1a849b842f78e8621720cbc347041d020e1af874325760e0a033c0831e7a02c40cb835500ce3c0465d8f0d1dfa065c033808306aa3cf4780879f23ca0bda77ec19700ce020c1aa8f3d1e0232ec0588efd1e1b3cb46874f0184fa0c5c7534efd832e020c4608cff06aa4ed467a8567248e18e479e80b119763cdc7494ef1a13601dc035841c9ddb3dbc78680f11db93abe77b82c91de13a9e0b5808a9a87126c2478d429d2b005c00680d094270dc40bc492586aa1c9c2b787ba92130104867470386e205ea0e1cfdf008a0ae20bec07904cd021e0eb8eae810705f4043837304fa020c18b819706a604a450c8a150cb2242417a81c30e06344a484c27d06e63d3c0df8245023216c2289c53f0a2524161e3842090a307d406390188cf30d7c1bd451584021e92163c0b10cf1021e0cb8d11010e0a245c58eed0f7a0bda116d3e50367173c2e582be810f065c65d8d1105120bdc3de81b319d6125406d822c81070b1c18b82c70512065c0ae816702c6344465d8b8b01061f8c3de85151dda33ac75a85390c2614d467f8eb71a0e15c4263857924921d6c85940839716344450b8a131d763bb404180870e86242c7e78f9301aa04ec4824679821a05ca332c68301a60982256c4c707ab0ea48f642c7a7c6065c163817d00ce2fec1a9837304fa3d3c094865905724ac47ef867f19ea012c78042c7a7c60b1c332905306a605f40338289032e04a45fd8cbb1a1e192c33c9269031e21443de81b319d612b41ea8ea71f450f56675833b124a097c68383d509760f0c84a48519a1e192c1a78d131dfa214233cc067032e2fec687864b069e32ec13f833b04ee1e3c0be82890e160a9c48487bd036633ac2568e950d4219e47d1c4bb21493a5665d8369124a098c12f8d0701a601d40a1817502a63e8c41988370fea207c0ff80fa9213344c3d28efd121d19e62e88678858f05f41a990531e9e1e3c3328067032e04a45fd8cbb1a1e196415c834f06d2192c33c818f1c1e420c1a081e71d2a4a2c41982c702f1199633293e290d321a44844665a2360cec829835302fa019c0cb812917f60bdc34f909d04c6426c332938702e51da695f87d50af2180c3b4511ba7c60d4c0338197107a04a45fd8cbb0cb20d3c88d872119fe40f4442511ba0261caa863c87f0f81414e0be837705ed409e8138832a0a307d40744073837a449c0398260a07b20c4749502da1063fb41038efaa0270d4c9b6813701153f86131825f00ea426a7efc2b90cb2069a428c34f10a2243c106939d0f513e568d681a69f0f175433c4f4f8f3a4a027a5c4c70ada0ea427a4f2d81b6126c9c58e929dfb458c170879106d245ac8b1817b1c3a034c16f81e704c53ace66f807904b93a4e1b48d549c3b0dac9a182d102f104663cd81189bcf012402582be99bf098c12e85ff1f15293e2b6905084773acc74980f101ea3bf20bec06702fa065c18b823a90b71c343f641338aea0d4c099423b987e2fec65d8b8b03d203641b681b10476216c41c8faa8c4b1bf4312872a86571fbc28742bb899e15720bece1d02fa0aec19587dd1bce07a40cb8f4b1a1d0cae70e8de703d20caa46bc34707010cae1b681971a2603644e1890b106e1cdc3a1874110b232ec66f8d0682fb05f470e8f4f032e3cb4687417d9e9e0aec0be819723c905f670e8f4f0f7a0a240be8de703d2235c0cb8cf519d603641954a4b9496293c014408b8cb2022c15c4f4f832e019c61f8bfb22fe344a278c37122d6458c27842bb8576065c0338c3f17f6343c0f48f4b81b223e279ec57726550aee0cb82bb248e0d4c9da86391182019c61f8bfb19fe33d42b380bd1f563cde95c93668577065c15d46598572176415e42bb8cb2343c61f82bb1e5b0db406c806717f6344432581e90f7a0a2409481b31d2a33ac40d8833095a05d407e8f2782724e0232ccd1100ce2fec61f82bb0f7a0a240be80dd0cb233ac67a832b8aea0d4c89d8c3f01624e347d542bb9e5a0cac0cb8c3f0576019c61f8bfb03d20d4c9da8f2719e93cb60cb8d129e4f0dbc06e8693091e109c40a4bcd869e083c90a87aa8657019c70e836d179a3c9c0f48197107a344413b878f069e0cac4e14f278e163c9a5e6cbfb183a307c1a48e9922da2f32793c35300ce065c0948d11187e2fec689878f069e07a41b78c6719ea15d40b980b1270a270a756c1e911f10cae41c832a8f87249c3e14ea98ae619a43dd4ea78baa46d274cc36507013a5e0f482089c3b065c61f4de780ce065c5fd4d678c1e1b02633c34f249e48549a84bb78c021d9247cc68b0f1121163a484c10a5e050c289483f8c061d92411c27d24751e8679380908a8f077481a44d79d4e3a5c0ee8eac86cf15642a784f6856317cc9f54219891e037407d40a58e9213047ad4067832e019a042c0851fea414c75b40858f4207640ef8fe080cf0d9c5c5808500ce0d440b180a504d2343c30882190446477210cc3171976058c17f80670f2e0d442bb81730f76087415185472319029618b8cbb02c607bc5c58a1514320bfc3cb835109ae343c30885770d8605cc15886710cbe089c2a388e304321bcc05286a30fcd151e19a83770582344c3858844856307bc158854706ee1f9a26bc577107d0d9e033836704e619ac61f8085062e319c65d436780ce02145c58c3f06a2))) (q (ReplayFast.packedGroup 6 0x15845384e9986923a629fcc5d50cfd49662679258a7ef158c2b08b28a7eb0d543cb857706820a8c3dd4fe78956129429b8d1a9e0b3f9c7828aa8a7e7158497353ef8aca158468153eb86ca43627ebc7491fad226644c887c98c70d446314a478ac615845234d4f8a6614dc6a753e986aa4ba43dd50339fe640cc0e88eb4a7cf15cc23345a78b32169a9f2c57508cd4f8e3f191290aee1572092c27f02494f761b68b5e856b175415a525984fe4962108c21102ed4dde2b2856316610ade1e984f7056e13d2073c00f001a039a1a1c16d09c10c0e1a18302911f0d4444742a18ba60a828d4c07120cf011404d5045a3e205e280ec21102f13fa6022939a85530aa49bb4e9b8f3209f48d444d79fd23ffc74d81d303be135a7ffcfe903c2075c26b4e9b9d3607647f14fe99fd23ffc0e781db09ad3ffe82281d11d893fa67ff8fe903aa3a827f3c4ab093a2aaa755d01d1fce074c0ef8eaa9fcf3a7c0ec8fe6a03b407477181d120cd40d619d833105813a969ee902b206a078475253dda7ba3adc0eb8eb0a7bb07640ea9080a78b059c15f539d8a6614dc67e53978baa0afa757ceaf1df54e061a3834913594df679e8c2aa6eb3cf457c53298ae20d4c9b68137243a13dc3948848a46f15942b18cf89f6b0d4c8d28fb5068148be4568584963b14dc29d8b1ca42f14cc29b8b34a3d708e45af51c58b4216543955193a45e49a286cc34923d62d8a857c6130f19429699a834910413bfe8578eff040e3fca84fc363212f16148f8817a9ebf0db49684f078a7614dc6734f05894a2e4a781c53b1705350e2b285630ac234da5dec533155d2d4e1b192d0923b0af437e865926f92366456858690ff0d1c1a48acc8cf33d7c76180f11e0d144e5e3834f18850d0e5c7834f16a50c0e5c38885171d01ce1b6807285ab0d9443f9004852716b42cd873084b7144c45e4247a59a48dc923423787a64a1c39a846a82eb15bc7c187b680e745ac43282df02ea08dc16a401980ce4a2400c837704e6436200cd3dd003201cc123834300324f7412d8f0480334f7412d830300e60d5c94480190cf24f1212dd3dd00e6091c12d829321160d0e6b0891c84b74f74123807305264a241ab827303de0d0c12d91c50cf335846a184b901b63dd21a1c799049a425c3d7425ba512412c12d900327021844873425b86ae07440e98ec921ce0584311841723263c0a123cd0f0cf2329a039c07306b60d0c123827504b6236418c830304ea422a46cc275048e01cc1a1835b04b64a2446c8611272e42ec17390b521864f942e587712181236613a824700e60d0c1ad825b21160a4e18883131901096e5c58b7116b22ef41b1878f07020a4c43b414b829606f417c407384ea01cc12d830326e9096e5c58b7116b22dec1b18301214a3a4a039d28927ba1e64039932904b6236416e921691b309d49cb928884b74a243cc827511b21ebc9ce939680e709d484f827525124f7486c807304b64e5a039c7990f5e4e7412f833b03ea01cc07453dd97162dc49dcc0db1ec543be18693789837426c0b942479a1e2eec6538c1b06c60c349dc40198f3203b428c8247003243bc3ea53cb86820b7412e53bd816211ba8e2c7990a32091c8e287aea76f118485553b180321c129d4c34b231d4166797905908e14e962ec872ca69f1e048954d53a69e354c654534f8e264d3a91cc57124714e7612a9096a2e34a2c0754f63868a45c2176c57109ed042617681089e173c2c7b15397a0764e5c8458167106a3aec9c081d921754e5e0e781d71ff24e0485d538d82ce02129c3c00f001a03a29c2d29b25214e062e793e4a6f306447f653758632422a9b8c579257d042608487058e0a0a1a9b3c27905b30da416c535f83222e2a9a8c28f01854a26033928919562efc33c8d12a68b0d5c8c9528980ce4a248c08ca6a51346045dd8d0f0cf30d141868678a1b715c41ab80cb26893c0e6a190da93870dbc4e1424386e6090a3d2cbbb0322306a149d1730c964a243d2829304163e4c0ff816b1e054d3e3888c9885330d1414c533183d602cc10751618c964582996c345068e2f7a993c34507014c3e1a487a88217133c085833d0ab940fe300903ea5eb13041cc84e0a57707a41a587f4a57319b48ba47ab869a1eaa146c83310c20a62105c8530fea0a34105458da25e163489952b386b24cc233cc36326f50b5e13c835f0cf24bd416b52b186b20d02952c5d70e614a3e2ea8676a517008400d80e6a5031d242978786815b02b421a527da3f613e2927c56d0aba115c27e4d538e2e354a90ac7010e5948263af92488e0f1c1c2678286a3ef47dc640830918e947de1878305197547b60868294a3cb0a1417a51dd84f20a5a863c365218d470e75d8f0301ee42aa8dad12b0efa44ca7aed16b22c63d728cec345227145a6213848f090944ee8298874a2730d94187837ea24f1acc3c250a5a2d6429288dcf2d197543ae31c870b0f7543a637e8764937f0dd44df50b38bee16c2852c87507793fee2e781a8848b09147fd5053a2d61c0a121d16b22c613c419d8f5c847f090c192823e9ec31a2c7b04fa3906222f27aec37124113cf61b490ea9e6f077c873423380a608ca16cc14305b243a40bc4f0d8b961cb2782d08b06070c0c63a830d19750c0e181830719013c06117822b1dfb012c93540498096012415c4ec19e0a) (q (ReplayFast.packedGroup 6 0x534436a8272a9a336e423f8e7084df0f6413754cfa92201aca678e0d0be6384423f8daca99f524400e879d0f36061ca3c85b10b9e38dca5dc3dd1cc5524602283d90135265e4cb94911c8a0f6c72a549187de0f7472149979c5e38c41f18e3480130f644cb91a900114c8e0b38e22932f524485983d9132e38dc8079493264651eaa49d0b31c1951ee2ad854f263a51942365323932e42cca488e370bb60f4c1ec833f06664c8c424949b045d265ea4884011c6a265c3b7947f1b134e9473449978aaa0e440c3854f0f3a156c2ed88e5a07e39aa32ac7770ede38649d28e3c8c1b189c3598654801342cc6c0860d21663604a5d947b292235e4a3c85550722061c2a7879d0ab6176c81f8d89286635cc1ec85df216636043cc949311ca4614309800903721d0c4cb547b830e52446bc85db286635cc0c094790bfa36142aa83910a9e1e742ad903f1b12177c1ec805321663604a3d8d7d2646524c6c188e70c4e22ec37c8d87040a1ddc6bb54cd9b064c746ba5493a8f217f46c2900f086e0f4c0fe85db2166360419f8333264621241178d83292623baa48d49107f20f641fa91a91afd524685994911b020f648d450b3830e173c85954cb8daa1a92a64c6d11ca1531e701877d1c2553163ce87990d621acc3528e10a98700cc7e154338f3a1e6c1c89432a98338a43c08e68a97f1a943688d8a8d6f1adc70854bd8efa38825dbc79b0f322edaa5dcd7d28f70fec6bf45b7a8f216dca3d54b99c7a1dec71a54b79c9a1dec72254b59c9a1dbc72745b78b6e384aa3dce0907fe51ec30a54b1a962384a9d2c79b0f2e4e92a59c79b0f2e52c49d28e12a9631dec705526190123f249309060a74b0abc9d248958f361e643b187650a020b1444a47e18f2e1e643f08e7698e331c4659830518f152be73694ad8f2e1e643ef49eb8e8627aa44ac89520c142ce3ce879b072242caa55c4372953012c10e913e9f0f1b847c352958f3a156c2aa854f1c7e38bc1c8903ea49b493494a54a78f361e5c39554a5805a00bc6c754a38f0235faa50c777000d527e3bd8e20a93b111c7e8549b8f2e1e6473b86e90fc152666fc94978da637fa7c3c79d0f2e3e1a928c79d0f324942a4ac3e91afd524e3ce87970d621acc6c18f87843e3e1a407c3f9101d52461fb8e62a91f1004722548d9cc60fb46bf548b9ca239041f08d8aa91352246bf8e4507c238d2a44d4891af20fac717548987ba0fdc6bd54879c420fa470d4e8d9c5a1ddc7464e2b8eea1e047155485a90a0f7c1f48e34a90b39141fa8e2ea9031e743cc9480a90737c40348e42a90317f4357547f8eee1dd4710547d9c061e04705547b8d6e381c2fe8e10a8f31e743cd8187071e176c2d845bd8b7a136c21f839e8bcb178c2f28dee914b16e42db8e3c896310fc2df88a50961419e0379066a8ef128c32491e8854b0a945a68651165d0a96326864b1661041e152810686f70ab439a41b78bca06da039c363068a09e41bd807310e91f0e1b78fab0d2620e43e1545986ca1594a2c54758a6e51ce2b085828d131a2478e5471895e036487d546f86c63d9a756c0e51d5951b61a7864b23d143ee2b290969dfb036c24c909e874b00cc2df83a49db70abc77e4ed39da643ec76d546ba8d651b488b83e7224951b61f583fd222551ae7728ee107c63b6a912d22503aa073c75150fba1f60fdc88b4ed39da63b941f091069da70f741f58ed292f725f44bf830112f551a60e7903aa8cf0b148c29016a8cb08741e95463843a3c7a830c5f120c151867ec82c920d91e963d28ca6a8bf16146ec9342a8bb5174591849d165d517625584a51a392c6e25484af16353f161a2864b1f8944ee89d8382a8b71844185878ca8b30d242c19337118e23448b9880528af2d8c3b9837ea8ab09f418b917c9207240c5b147a38a6e1c442b5878f098249c446288c702da45cc27087a3087621baa29c53b0b0d514646c887ca89f0ddc3ea544d8322030aa25c30f289544e62c3845122714af61b292bc85ab0d1418782d4839719740e5544ba83e39f2a24c66f0e461eeaa23c37120095116299858291f3039447c48aba29a1c6c455544386de4cdaa20c80507054f0e09893c2a58315c496052c580be4b12205c3690815454e0fb9152916b0dbc45a543f8062030a9a6c577269949d61a59274a3d315948f44125876204940145075a0ea160aa1ececf07e23b8aa1dc34f0f4d290e2b1856114853fc60c48ff0a4b3047c92c54398bae0efa7afc0d91ebd50de1b89336a86b230c55f5045a08a1612a19c6050b6150c627c84f70e5250be02683baa85b0dc478e42a188ca0a82a15c1590a453afe2b18561174107e60fc86369d7b3af41ef8ebea8530fe483c50d1a1960f848684eb5a15a3ad40f0907ea84f4454a01542590763322a01cecf28063b8a83ad0751189508e1b28f66a843161ca0fc4510705507600f801101a1501e0c39406a83715dc3dd5419883a0e3c1d585b0a82f02141548e0d1aea50560ec8de8a8270d9478e54118aca158c5d4540f867609f40e6536d86a64db202ac19f00a904962658124a81b0fe487e540b8cd62492a04c94d093a251aa00c3950b5a168c3b28522a22b500488183e12229501e0c5822aa80b5004767940387be3b5aa00c3ed07f243da9ffc5630ac233c29fec5630ac2312a9fdd07f1d6a076c7f94a718aca) (ReplayFast.packedGroup 6 0x39cc21f84df17411d3644a85bf04de00f40af8315071200243ce879b0f2e1e640c38c8911ee395c21f8ba9131226145d58fd1174e18ec2d888830d6a177c8c28e710fda416c2fd8df51cea1d3480b48f7991222540af831511ee10fc35c8ba691ef178c44a85bf04de00f40af8315071200243ce879b0f2e1e640c38d8b05c623dc6cd86b3088e224472d8ba9131226145d588830c7616c43f685fb0e72397a6c5c15f1c11322644a85bf04de00f40af80090d6232242f186151eda237426e91d31f863952644c6b1112a16fc137803d02be0c541e080091cae39dc21f8b931fa21074443804511ce069c0fe88ef1ce21b4c70648f78b7e178c30a88dd23a63f0c4488d9a912b01b4137810d06ce057c1e08009112a182420c8b9509ba137c734489584de04341b3815f062a0f040048c8911ee137c5ca898b083222543ce879b0f2e061c98d85d51b3e16c430b867699130434199854f22692eb65d58741174514163cc8e6f20aa001a137c54f0ab209bc26a84f50a0926362f186b91de923de73d931b1b491416137804f02be0c541e080090a0a23dc4c68d9b175a10745c984471cb2461c7044bad89aa39743cb8bad1cb2111c5cb4bad8b9e145e3ce87970a2e19da5cbcba90e222e824c6c15f263639644c68e0896f32e5426d8e54931b057c18a83c100121e5c171821d0b9e10745ce8b930ca22d5247bc50504de05940af84d51cba387c3bf8e54912300e4a4e45178dae3982282c26f0a2e10fc22088910a0922562e788951b41224602785cf11224c6c44ac2e31c1d22466d091871b251416220843f09aa14144488d951b4a1df46cf489189aa4c6c7128e6f0efa39ea348c15f07821062282c4d502be0f0400487970bd20ab42ea85051cf5145e137815f062a2e840af83150f2e2ea42b48799175626240048b9307821e743cd855506720cf42ac81870832173c13685b10bf217d417a852316f21c445d1836b0a2d09be0af8315078200246e5869117260d9c1378ba11b9a106c26d8f291ba91a4621f84411ba24c6c6c7426f9b9a37140af83c100120ccc3cb833d030e0d9c13785d90b9e19646ea850588322daa137c26f0ef2375a137c26f07821e743cd85550ab2141429281591b861a443c08dce8d2317d444a4505931a2e5c2d885f5083109be2808dcb0f361e6423a8dd30bf61d8a0afc06d0a0a52e46c585590a9e13d4282869104de0f0400492c5112223dc5ca841f02ca1dec2f18dd51102220c7e491c702be378a47bc4db09ba361c0b28dd491234bdc28247938ef64682282c6911b1609bc1e080090aaa153c2ac8e3700da13d473984db172a107c3c9889102ae14946f08505175922467118e7306660cf46e782bd05222dba348c26f11ee38dc6c583c11122107c004854f0f2e156403684f51ce64ad43bf84db0ee232247118e75055a1a446e748f79122362c1e0879b0aaa1e642ac877b0eea01b46c38e8703b223dc6fd50718bb21354452c2af06ce1cca448c89100db176403648919b1609bc2a7855909ea224471b8e730f261dfc711479389b6170c1e080090aaa1e5c2ac81651b9e1e4c44491d902be14946f0850524521c4c6a648919b1600242f188a520e238f444891c71bc6057c97bd0712342362a448c0091122474c3c991b99baa05948d0c7811c5141c63bd8d8a9bbb1b542504225a30a1e743cd879913062e7c2d886030bf637b471d86930449265e2ad85550a9e15647c389968d2338dc2e18dff1bea01a42f881810712153c3cb87990ab2043426f80ab09fa220c8c28fc91bba41842fd85011ce21d9c16281bb0d261a4442d8d5a9bff1e6c3cc8ddf8c060b9c3b24ddd8f361e643b187650a020b9c8308df497032e0430a4b6b973a2e5438d8b6a9b3b05946e64d8ba95e382c3748e6c932f399417189969b131dbc6c44b7d9bea1cdc19c833d1c460bd40ea82cb16f912863ce8799049a12825c0cd8b03b237fa2f4c04f0bd12a0e3b7806d1cd129ee7378f871c190ba653d8687150509be2e7826f05d201b470587711c250ba62e7806d04de1e743cd85550f32061c70a85f50eca1d8c2d8861d25ee1b8c1748e0b1c261dfc8454b7f83aa41c2137c8cf04dd265e2238d9c84df1b9c25c406d8f361e5c26a83670e5500261ec800900da09bc8079488833717cc0cd48cf862a156c2a78f8728c611ba18ac55b0a9e11a498d846684df0c541ec862310d63c7c10e8997119e09ba4cbc31507b2188c435931b00da00242ad854f08ce1b8ca45486b8ab6153c43583d308d21b64237486b867e156c199854f0cda11b4373822e862b0c5403680091b02391c1f5948c862b01b4004831507da523a18ad4951af501b6004804500da3fec1198315290a391a18ac00900da08cc0228ffb062a0f7ca5d4315a90a38da036c00907b201b418a8997108f51ec807431580da09be1378e0907c6382a137c0091c0d01b6004831500da391c1378e0680db524403680091bba01bc6f7806b1b660ce419e931105fe075c16482f301b62a9218ad49105120ce4036806f0f2e1e6419e91b907d24c4417f82f31be6377c16481d723422dfc5c088470eee0dc44359343062a24a41a49146a62300241ec854f0ab25214a4381031e524c428dcd49100d601b40378057299e09bc6fa8de129a208d499185f1059206ec423922102c2398c8dc8dcea9a3)))) (q (q (ReplayFast.packedGroup 6 0x381a206d3051c9509be8598a7b04de3e1c732877b00da39ea1e2c40d235109be1c8879d0ab615542a781871c1e175481f82259c2a51fc0afc7751b1101a601a8e432166395c03480351c8642cc72b83910f3a156c3cd85550a9e1e5c0c385d909aa40fc4528e5f0eee387a075c79d0f2e4fe2034ce5d0ef6395201ac15f062a00d425083c500d2366c02581a71c121e64a548db708fe396c8d686d31cc101a60af8315044a09bc01a80691cae03ac72e84a1078a39642f18389001213f42c482ad0efa387a27ec5b9112241bc2238e5d0a9e1e5c2ac8dcb09fa137c6038a411a6e190c3868592894319fc70443c583fa09bc0af803500d2395c2dc80091cb2128472d86270d660f146cd84470a07473c44843c5806a057c1e244a1806a057c25083c51b35128601a815f00d2395c112879d067e0ccc3cc80b1045e20bc6f881d903ae35f40b38e1e81d716e4004879d0f321764704867f05c639646cd84471122221c47384a103fa183472d882f1be207640eb80ea894317640d392fb008a387c0f08d7c81d735f47948e1e80d3057c01a83150b9e145c2e7803504de057c1e080090f3a1e6c0c38e5900d216c42fa85f91cbe520c0758d9b1e3e0f1610e8e0881d716fc44888831f92140c72a4069806a057c72c80691cb6189c13785bf0b9e0c540048799002a495c0fe80eb05c6366c223889114c6221c343917a81d700d46c54069806a057c03486cb1cc101a63ce85f30f321a9201ac79d0f3201a401a85f30d4a1b3c3658e16806b01a413780eb087e110401a83c526361b146d443c5878a09bc075843f1c1d0f1613780eb087e11040af83150cfe3684a548894806b057c18a87990e9a39bc6d08035235a0b8a01ac035078903ae03480eb094238343cc864104a61aaa320c4771b711286075815f062a0f04004875300d203ac3a784a102be0c543a6822507821ae46fb81d91b06190444ac4771b751d3e0af831501d61d3403483c100120cfc1998799078a00d4058822f0e9e01147ca474f9c1e107435c8d1c878b1e7419f83390f321a9435585ff04b903ae034815f062a03ac1e2931b0cfe367c23b80351b190f1603483c50da6383403483c50da603ac01a836788ee36b201ac0351b2637a4025822502be0f040ec83671ae90f160758069044a057c18a83c10f3a1e6437a882f1cee11dc1e294a91b2207643208d6c878b36ac0ec81d71ade059c6d740eb8d6201a4137822502be03ac1e286f51cee1e643ce8069105e09bc23b891f23a623743a7482f849a17fc357474f84de16e42f1815f078200246e0864117010f1623b80090f361b4c7078e0d1b5a16fc4488035110637a47e481d903ae41846ba8e030a023ca4417904881d701a4362815f062a19fc70b406982be0c5423a80691cf219fc708406980d211d40af826f044a0c5400485bf087e03ac6c280331fa2220c7e483c51c221b9474243c59b0a0f043cc8e71083a178c0f081d91a420f147138df90e8237fc74140eb8c7201a423a855b0aaa153c2ac80eb0e9e11dc8e4474f8e9e39c2075c79d067e1e6c19981870b9e0f4423b8dbd249608bc13480eb0c2e3fa2034c47502be09bc18a88951ce238442e7874d1cf210fc2df800905c6368c01c88911106221c4468fc923be204403492ff1b0901a62e782e31b46156c2aa854f0ab20f440fe8069239203cc04f80c080d3173c0048f411bf201a4733850310963a0a44ac26f08ea057c18a874d1cf210fc1e080090c121ae43a9c4191a391d3e304815f078219023a6c79d0f2e4a3a348c4411b2518ee2ec8e7b0ef63992137c15f062a1e743cb826f1c6e173c31d8e390cee1b5c720463b84de38dc0af8e310f3a1e6431d86b10d6a4c1471d463b82be38c431d863904de38dc2e7815f1c620c543ce833f0f360ccc0c385f30b6200540d386911b2e08bc22186cf14ad1a461378e370b9e225233fc79d0f2e175410f867e8c8301141b3c06b263109be0af8e31044a11d423b8e3b1b6200d46f681d703b238640b38d78844b09bc1128dc706ce05ac6cb436784de0d9c71b82251b8e013c0af8e31062a38148c38e3908861ae45d38e410da618ea1b3c26f02be0c543ce87970b9e0d9c71c874d0ced08960af826f062a1e743cb82251c72175433f821f1c090896086815f04de38c418a80090f3a1e6c3cb8799030e18e41b38e370bc616d435c861511b61a444c18b9d17262e6c328844316aa365c10e86ef0e9e089482d8e3f0c8237b23a7c0090a9e1e5c2ac85d9034213f45b58e3c8d230d9c34846419f9246141c48181202e41843a787530fda2f043208baa86cf09bc0af83150f3a1e6c3cb81870b9e1d341b38e3f0bea16c44ca89890c9226421b3c15f04de173c718831507820d9c2218d97112b0b8c702474d9c623904365863b88ea38ea1b3c7370aaa1e642ac8523175909be0af8315071200243ce879b0f2e1e640c3826f007a22542df874d0b9e0d9c21f8b93175226244c28bab1fa216c444185df0be617d430b8ba70d6a18ec74187390fd90d9e3a685cf112a09bc086815f062a00240c388f706ce529a47bc10d0f3a1e6c2a787970ab213f472e8b7909be2e5c5d9898b0c9216c430b8bb08e9b2254137803d021a057c18a80090a9e1e5c2ac874d0bb213f447b85e3131a397426f8bb3174219247b6498d9f8646ec4c648f79cae) (q (ReplayFast.packedGroup 6 0x1e6401c891f01e6027c44391df018211e40fe8e4b034e46b43698e50847300d4703419b88f236ca0afc035006e122418a806d8cfe381a034c06900da057a075c67f1c0901b61c8803709120c543cd818700da066c3bd87751cf63a1c3a680eb0c0246420cdc3910f3a156c2aa854f030e399473485d50ede23920afc069006e122418a8e6f0cfe3832034c391006e00243ce879b030e01a40af819b1c6e39c42fe85b10bb239cc73185bd111247640ad816102ce37846e78e23052248a20cdc19b1c6a059c3c08e18833701c40c3819b2866176411c890d06f508e60c3819b047250ca0cdc3910f3a1e6c0c3819b1c2217f42d882398bb252c20cdc19b1cce059c3c08e26833700dc21f86b90722122418a879d0f36061c2fe85b10bb2066c6fd854f0ab213d46f984db292e34d20cdc1870f361e741c885fd0b62176401b8489062a153c3cb85590336075c5d484f517422e9438885371cd1066e0c3879b0f3a0e442fe85b10bb200dc24483150a9e156427a819b04da39a426f82391cd909b63bd84dd1d1608e63698d348337066c3bd91b883373674710415f80d20e443ce879b030e36046c285fd02be16c20b2c423172501a601b86270d6a01a46c08d790b6a178421f8d7502ca35b47db891f1106221c473865308f235bc0cd8d7304964a0a0cdcd79070e06040eb87ed1aee1c341d28d8682cb0b8c0afc5d91b0e1dec6bf406980d2057c2ec94b902be1764034816502ce1e4a0b2c5590a9e13d401b843f070e17842da862709120c5400487971cd205941cf8a411a6e216c441416589be37340b294bc82bf01a402280370d6a1a0c31c8489062a0ce43cc81872866069c0af821d1c0a1bbc8d7843f1a921a4c628415f806a061c0af86552529057e02281a703fa15541c881870a9e1e742ad903f0b6a00dc21f860d11d241bc48f8da70eea2a0a034c045006e1ad431380091c6e16fc21f8e0d00d2069c17181fd0a06367a034c5d91ce600dc71b843f0b7e0e1c3138489062a00242a785591cc613d426d85bd1482220c03487ed0bd6179c3bf8df51cea2384711406989b61e5c3868d36806f00d4034803702be066c72383c51b01066e2e790b31af6105c0cd82391c95057e01b806904de00d4004815f1c5e391c1c385bf0b9e128413683a51b923934055888309fa3944371861c89fb177c2f985f50bf2392c7278def0c4e1be40c087ec894300d470d8e45094217d43bc8e4e894300d470d85cf04de1e743cd81870b62128470385cf006a38bc46782e31312111c6cc44a1830e1e6c3ce85cf0b6200d471781d51c0e37bc4678f4105c636cc6cc844701e22532172c6e92959057e0af80372166526c034415fa166383401bc069006a00dc0af8e2f1c7649443688e4082bf00dc034815f006a0b942508e1b0f023912250c79d0f321282172c79d0f320b94250c3c51b0a17f4a5f415f806e18240348035001202040af8e4b094213f41d28e4d0a9e1564722841f09ea136ca648d2489fb00d472580810c12002470d81e1083e53245cd44a1806600d4004879d0f321ac47038ddd1bde17941728e1b0eee393c2fd876d0d4d0b9601a83a5296d057e01b806904de16d40af83a505ca0dee740877b1ccd06de0ec81b685cb1e743cc85fd0d5e1a9425082350d620b94a0a80091bd206de02e81b682bf00dc034815f06f612863ce87990bfa532a1bdce270f02399a0afc391006e01a43ce879b030e057c2ef85b10bb2531a0afc60901024fc413785b50012057c8e988dd0c2a5314300845a82bf0e443ce879b030e384470585fd24f216c42ec8e12806f01a413785b50c12002435985e109fa145c0af837b1c0a35d470193f100661aac30a91d311be0bec705877b110200dc2508e1286f701a40af851709fa178413786b306f61aac8e9874f04de16d401a8009030e1d4c0f0861511b6237c8c282fb101e38f42ec9433252a2dfc6f6480f8b6a00240198891264a203c73485d9132d203e0048033264a10dc0f08881006e203c02c84a11b4a52a46df44a1830e176426a84a08ea738647108e29110213546e2474f80d209bc28b815f09fa0dec35591d30efa386493c8e208d57178435985b50012061c46e8615253e07846f594330bb2178ea4f8e2886f7528c6bb415f8a2e13f413786b30b6a00242f188dd11b6474c8c294b3074a0b940af8d791b0e22440558d6d06f635c20afc3a523a609bc2da800902be1e546f68dfb112202ac6c88dc306f708741bd415f84de1a0c8e986ab0bc2189c2da80090e9e06040ec805d03720b140af474f9bda36ac448807722ee3642355c5b500120cfc19c823504ce3cbc6f6889100663644a559324874b1e6c3cb907082bf474c13785b50012057c9d28bb71c7e3a1c1c383a50e1e2352320d29f1bd1178e9d2826f0012057c2f1877b1cd637fc6f9929f1afd178e6c38e87253e37fc6fd451789fa09bc35985b5006a00247178e071af6145c2f191d311ba4a7c6f78dff274a52d22f1c0091122366410e8edb0e6a393415680ab1b91145e2f086b30b6a0024199833d1c36078477a88dd23a622446cc821d1d4e1cd227ec035078a391427e87811c3513f601a8f290ef6393211cc0450d06002419f833920ce4e6c6f78db304ce08e406d8ad685cb15542ac860509fe01f417282e726291286a198dc284df00d41378e491f0e) (ReplayFast.packedGroup 6 0xe3c2a7879d0ab640fc05582af005a00dc24485df00120174003808f05f6237c2db40eb806a00dca6640ab815600b407594931c0d03ae055802d1c0e00d42ed838f0f3a156c2aa854f030e40fc70187771c2902ae0168037006a176c1c7879d0ab615542a78187263a392471290b3207e5284737402d806e122401a9479078200b4423931d015611d473c40ab8be6108201cd47b0156086a016c3c1091200d4a3c82330bb60e3c3ce879b0a9e156401685f920b61084081803927e20abc0364039806a0f4c244900f2462002401c86b7173500e623a8e70805b00d4a3c802d1c1a17cc23a8e10805b00e46ba8609078200d4a3c8607006e08cc004879900be01a4075818101ee023c016822481ef00dc07b82259c1e4c6c6c941819012519c93040eb88ea37e201cc03528f217ec11240078c1200d42ed802f00724c6c0038dd10eee17a47124039806a176c01694a50bd203aa01bc037007235d401b80f31c0e00d41e98639067e0ccc01b822f24960d9a079c035081246a2035c47708ea36f201bc039091200d4a3c8847006e105485985f31af611d46c24037806a1224a3d821b030202ac03594790f2e1e643ef80370bf603ca0c0c03507a609a4035848928f6086c423947906720cf405584210302180c79086848303122401a884700d61084a3d821b015606042aa83390f320cf42ac815b05e606de2928766830300d4244947b043602ac03594790c0e1b4c079409583ae0252079ce8d1ced01ae01a848928f6086c42380390bb60e3c3ce855b0aaa153c0c3903f081235fc0558e2b1b0100e631c8489006a51e42ed838f0f3a156c2aa83390a9e1e6419e8187010200e4035884728ca51ec30b821b084202aca19903f05ea03ac22180f715fa2ccc5559399161903ae6cf8da70eee3652035c489006a51e403590b30bfa1bba035c03528f2060401a83d3067e0204244842122ea403a01cc0810c72122401a947900d600e4a4980f30302108407541818be60596708815f88ea381a079c6b51c1a17cc70840398102122401a9479108e51ec10d80ab01e61ad40af84210bfa00e20afc5f30bea3a0c73387791c4d03ce01a848928f6086c055884700d651e42ed838f030e03cc85985f3006d03ce040879d0ab615542a78421286640fc5be8e7480d7020431c84890c121ae403580eb806a176c004855b0a9e15648078103108e2e6c23693f11db603062f4858e80d71ae43048081091200d411985db030e1084a19806b28ca01a45dd8499156501ae01a854f0ab6020424486090d7218e43cb879908da086c05587df23ce01aa055c0350bb6014c2a78559262501b62f484f880d72e9c2218da880d3020419f8339282e4fc201cc6b90d6a39c201bc7990f2e1f7c74284751ca100d601a8069216600e404080370912108c8fc406980d6381401b8069001200e401a90b300d6383435c94c323a62374320406b80d200d48598039010200dc004818700d638dc6fa80330b7e10fc0c0805d1fa2220c446881100da023c0ea8e23074a39cc0758e71018217ac05540eb87221e743cd87990bfa16c48d686d31ced03066dc84791ce102ae71b85bf070e122403b80ab1ce2189c3f686f91cea180431e40ab84a65202036c035216600e401b8489062a03d407b8db92952367a035c069007200dc244831500121e743cc86b90b6a01ac6f681d9253e06dc46d8235230a01b42218d9705c652a42ca8db10f2a1abc71d406d806a42cc01c8081006e122418a800902c901ae01b80690d7200e400494c323a6237494f806b03c237ac1d28dfb0ef637ca035c009007201a401b86b92986474c46e929f087e122418a8ba71dea1784a4c4069806a42cc1c88039006e122418a80090f3a1e6c0c3806900d638e4737803308823684025806d1cf217f42d885d91cf603046fb81d900ba383ca54821d1b76068c07a808f1016474c055877d1ba20ab471240c180d600d40368e7900fa2434707406d80d600d48598e6f030e01b46fb863b286501b6035803700d238e42208da1006a42cc73780390066122418a800903b2376c6dd94a91c1d01ae034803709120c5498d867f0d2200dc244831501d501a601c8081006a42cc01b8489084600d48598039006e122418a8009172601a433f8e6f03b247e46fb4069806a42cc01c81871c1a383c0ec85d5286637a201ac03709120c5401a806900da3922034c0351c5e01a472385b9006e122401c8081083a0e1c18a80090f3a1e5c3cc843f2986347c5168b93110607840ec8e071c3637bc1d2882f1c9a392c31385e110b501a601c80351c5e00cc040803709120c54004879d0f36061c2e780691c9216fc21f8fd1110e239c03581fd013e392c2f985b1083628ba04fc6b511dd01ae01a8e2f006e01a4724843f007200cc00485bf1fa2220c8c285cf070e1e743cd818709da495c00a85b10bea17e427e8e4f1bde39345bf82af1c3501a601a90b3006e122418a874d0dae394201cc035007242cc7038039006a42cc6bd83d103fa38bc2e7803709120c54004879d0f32061c33f82e31c9236642df843f1122221c47380690d621ad420640698f3a1e6c4778e4b0be61b3c52b85b0807300dc244803500d235ec72380450472027c6cc9319006a057c724804500d600e46d9409f8472011401b8489062a087474a9318807300dc01a8e2f087e))) (q (ReplayFast.packedGroup 6 0xb861c9838f09124f940e2866d0c72122413783670bd60f14170892122e615943d4834f093224ca2f5c49912ed17a61b188d68b53001c11545a3a59e44220e2c5a90b46071435245db944a504c54f41c5838a1f241ed87e8838b02ac3cc85e907220e3c1ca84bb09723de42bc87cf2582025488b9107228617ac89b930102ce056c0b090e31fb23e742ed81c48bd7168c2cd861c812b14dc04a45e98bca1aec0488a370156125c2f4859b0f3216a41c791971ef20f6c0b88a2f0cee1fa41e8912e8bd302ac04885790f9228d429991248bcf0dec05545e58b46166c1c8838f0c3a10622f1c3491f610dee1b3849706f514ae2b2852a8bbf036c7b745db8b46009c00e82c51f16054ca3045bf897244922dec5bd12ce12ac51b45bd895e12a44a345bba8ba128c58d45b987da3b322dbc36325c1140e2c083dd913a232a1b3c3670fba491c335835b276a15dc00a802301a205cc09483dc86cf023c3cc85031ef215e41b3856514fe25bc2dac3630b3f14cc97043678a061e647bc857906ce023c77e895910fe163e299872e8a071414281808f1dfa2532281c5050a05156e252946e88870ddc2214503811e140c245852b869251ba281cefd12dd13f6228837e855b0c241c140fd89161612047c023003a03a44a18503130213f44dd80db0f32024415689fd0a5609a44cf808f103e465c2bc8a11119614cc2c08f6f0ac612cc501408f812227f407e80fb010202f40478a028a570ab43cc91970af23d342998a1089fb036c1c8838f1f560db441b9339103e020404480fb13fa023c980841b09fa280c3738eef1ea1145e33492468a0b15942b18a5c8a0712644a144fd87220e3c20d86d9260113d6003889285db04ac17644dfa59a1b7c3dd44a18e2e465223bc3591e450f76966829302560f72137c57304dd103620690d11d890d9e1c9838f0cda0d9a23ac1e901ca1e22227c48d089d11c68b6838288bb04ac9a244438d3e098a21fc66b25d9107647992fc85db0e3c1ca82ec882f0d6c0b94411834e0afa206cebd07da0fe486243e984f20c143a482d8815728644b093b9015506ee2f781ba87cf0c3c9bd43e38692442a1f0c34d104245321eec38f072a15bc27b43db8f2e15dc8cb43d1a202111c78743c5893225ba1d3c365266d0e965358391072a0254a00814f0a490e7e257858486f712644b343678aea033c2374339918e45cc8a64315894a1612172c13922a90b8e9608a0a855b28642ba8a0312861294171817105590b8e2bb8575140615c45128a0b1432166c2d6838f0e5614dc3889271220a231c2238ee8855b15dc2b88a25141628642cd85ad0e5614dc3888f1084df0e4c1c792ca844b298c46189b08123005400e83d901360e3c1c8822504720244137838f0722089411c859b0b460f6430d426f8dc63b4a11cd11507d610041fb90f8844b024411c82ad0dc6089413742ad871e0e4476942918af21572112c391071e08940b2c3dd07d23b42048c09102c909be1c8838f280508e61c7839107b2168c2cd8239280a186c77142398b36168c1ec839104720f741fa861b1db109b60aa852484730f641c78ecf09760242112cecb03030fd476c416587220e3c0b28ecf1dae0f6c76e416587220e3c0b283e707e643da0b2c391071e43f41f0910e81ef0da4822409181220e441c780f682bf0fe437640f781ee3b2c1f18ecc81ef0fbc1ee8ed481230fdc04840f386da51c2075c26924bd030606d87028157258403389de812b14cc533409187220e3c1fe83eb21e9023e1c8838f0966106a034c4df074d017e2ca859f0cf500e62dd8614806f1c9ca2a4035869e192c2b287a8805b00b45dd860f173100b630886131a51002630088cc800f001c0048e55006a51e411980371c3e0abc72e877b0ee200b201bc7790f0200b672f85f51cad002601a82330bb60f4c19f8333005a0abc01b8009201e4c84424822f05ca017c4358622801300d4016803704660abc26a94790012104c208840500d200d4208803700721e041728e0c80db019c55840698f3237147118d771c3638ac3018deb08e207640c0405f9c5a00e63c08e76806f00d41e98037005a13546e6803504660abc71094790bbe00248078413082210146bf8e631c8a00bc0f0805f01220bec46f84b90d6218542da8e650dba39b201bc33f0666117c22e822f05ca39b2016c03507a600b42ed85e90a9e156427c9345043500b601a802d0206086c20884b30fc2178c3be94c0805b00d41198333067a45f2003c035000e00b401b947d263a39943c08e24800f00e400380350bb6153c2ac8f2900d900e601a85db0072122410d947b0f3a0e3c3cd905b1c2200d42ed80070a56122410d947b02bd00e62448035043651ec2ed80070a5605942448035043651ec70580350bb6001c29594790bf6122410d947b005a002401c8f291c0e380c6f480951c2900e63bd8e12805b001c01b8035005a1054737931d1c1900b600380f3006e122401a947904660f4c8078103108e00b409883330aaa0cf42ac82bd1c1a17d431185230cda141471287791cc900b601a8103201e001c2ed85591e520302003c037006a00b400380392166524c98e8e6e807300e401a4007806a00b401b80070073392498e8e06800f02ac24480350072061c01a85db286637a401a9479046603ac0c385db2866182403480f70aaa) (q (ReplayFast.packedGroup 6 0x47523cec6570f3a1f642a4855323aa0cc431b479d865a0cdc8ea854d0c6d1e562de87ae8f271d6c0dc402386e607bc131835706820a0c1428023018a032c0144789891a3dea3c0c69f0fb51df6393925c8eef124424b8b228b632d2c3a18b02854b0a945618acb0c922b3212ec2630b6209723b6d34502e615dc33b475382ca3b2a3a7c143060a1d241b4918a814b14bc052474d84fa0c5c15e47338f1e15a440946f9892a0f0c24341cb83ee072a353ccbd19ba2c1477e85650d4e338a379c577023a05ca353ccbd0de615dc1ad817302561a9c66e46f399ba32f40588363160a1bb66aa849927a51b2639391db12491b1e29884ab0b0d156e2b1855a8d77158c1b186510d551ae62e591d68d6f0304359d1f105c51abe3ad87550729082e10587aa8d570d24905413586b615dc09a92d48d4f0a4c66a46918a5a13042c08689904e1392011c1ef04ba468c0118228837315e43e9405d8062074402e8fc703710b2616682c920710b2e7e682cb1f4d1a1600c895c8c5b026404b80288bf717ec8ea862d078919fe87d831b23d119ee19e87970666001c15c87328c5f013415083bf0bae1eea092c62f015210d200ac0150249195600a93e88c4f00547da4175802a05d2306c01510b917ae00a89068bcf005437945e5802a3d1a2eac01524fd16f600a8f808b63005498145ad802a46422cdc015269915ee00a92e28aab0054975454f802a4bc222bc01525f1111e00a92e8825f005409743df802a42621edc0151f050f1600a8f38872b00542d84029802a00a21c9c0711f490e462608569115506de2aa87990ab22edc0db438f8f36153c3cb85590e5a1a042eb84f686f71a048fd84f685db17e49ef42e981b62ae2171c4990b0909be0b984f709f201342eb8457077502ae2578f66812b0644106409185424a943dd4023802a1754981401d99ea351464882d51a75005601180ab003a00541bd858711a2201404883a51259024600a83630156008c970402786c64072011c0ab00460bb404a4023815600541ca8391003a15e4292813922aa45ac462838f24720f6c53885e70b090076055838f003a008c01380910a6e48e45184027804e0074171873704de02444f5426f80460e440a78528838b22d48b28faa833b0d1489c406b862e499a011c02300d6009c29980aa804f0b8c055801522ce249c456801d06ca4cdc2c385650912009c2de826f078901ae17180ab002a459c49388ad003a28d429d858709562562011c01d002a0b8c1b280ab004628d429d92e112b1008e3a082e2803b0ba40ce857b0046007407480ab07260e540358f7927c607143138f74833b0ba400a82e307220e3c1ca841b033a459c4938839115a4b0406080ab28ea254a1d2c313070506761c8873703390ba617480ab002a0b8c1c884890966166c2c288c522c6181c00a80ab074a3bf44ac43a5802a023c17142e9802a0b8c055838f072a16b42b082e922d620e4462892722ce17941ef84890af6161c96083a485d302ac2d6801522aa166c2b287e705c60d941c885e50912111c43a887d22c6181c45691670f82161c28382e88b3702ac1c783952582291a223c7030b364acc22385ea87bf0054171836507221cdc2948139029e455441c89270f821a1c1ef45ad8156005417185e509121614462916b22c61834055838f072a16b496080948b5b00541718365015617942448585118a45ac0bd94130fce0e4423f91168b3703044b7447b868a452a223c01506ca235a171c015015625dc1768a750527158477e408f8e82459a00ac943071e0e5400a8a2b0caa0b8a00ac38f072a4b04055837b011e1e642cd85ad071e282c93888c722e600541ed8f79232e289439587e9140605c43888fd3221a111c78c401581560dec505856124e2231c8b988c5116245ac29b87991286007401185490af2284407484c1108a4dbc6aa80db13d226ec18d8327110a48b4512835b002a04a4476827d062e022c0b94015941600541c889d105261c5c7b5847b1ef919561b880ab0a6e4b82329c4af2841190625794508bc715942f1463d9182502c3f3463b895e161a303d16b22c6181a313c0150722444c23f913080d70054035461586921cba306c3910c0f459c39b82e50a5117ce1b786888bd7036c49945db8e2250ea2d4c5652875151e91981d103be41ca282c1e103ba3a8a112c913044a073c2a3449d9bb249c21efca9b107627ca1e8c37125c10d9e06992dc85c30dbc34980dd112d066e19f85a880d7066c0358e5b08fe36da0cdc0150722392c0cd8e42844b40ac0e99080802b02ac1c783952582089400a82e10d06291ca16422585c2071624c848b1299009ea0484a5095628ba00ac1c506ce28ac0e2850506ce0b8453180150d961b4c1b38391071e009c20c8a3e804f0e441c7849d214642341ef9094802b07141b382e114c6122c28290ab038a0d9c1708a630ac616144688805118e45cc2828391004e007400a838f00461b243678383225e089417f83d104d208744cc8ff126324892282c1c506ce0b842f58a2b0da21b1c28284890d060d8c51592470bb60d247b34225844a491c54f45eb85c2071436886c70a0a1224341942c8a0b491c28242e185c207141c9838f0bd64f9436286c9215517ae0e282e10966071436886c7248e0d9c34185eb0be6024451f45f38aca50b22f5c0911475) (ReplayFast.packedGroup 6 0xb2c1ad9449098e1e5c2bc83770aba493c217871d0d5e18343ed49178ac22e1c2b0886b1d7e245c496890716ad24b61ad90090cea033c9a284d526a5245e1ad8ea911d22e1c5da933d16ae4d1426a8171038a2d82489c8d710ea24368b580c09147158c45185b51709228e2b088a3121a2ed41b8859e922339f46ec9446921b21ac2b0835b11d22ec42578b871cfa512c4688b6f100a487c2f48b56920f0d1c8c748e98fba4ed2451c86b114619a492387dd0a660f4429985b71721228e22e886b02560b2c0588499114623745c685e916b5237673e88cb103e1f82451c87d115a39f2435c565156a15845d9941102562e3c9a2836305922d7240ac1ef257112161b08541090a2054451831f228d13f627e858290870d8c9ee4835a71e231214ac359052920be3cb92b08edb0ddc1a0443f91ba4bf2155c5a50b3a187214ac66b280d097e0c4818b04bd05c61ac843e804b1d8c1ae802502e20d642d585a50b3a16bc0c3876d087e0dcc14a8a9123022a1214ac02502e2061c1ac843f0fbe05c414a818706b210fc4898025106a161441788d1025223a440282aa906b05c414a85631486294c09582cb01624f52417c58511a220144628f6707060d144f1933f13951db60b8829506ba00941ac818b030e0de4417866b046202c40b5876d106a27044dc89bd121a26ca41ac835108627fc25289029087240c9d08345126520d64ed8a15125a2a42417c0250b5616942ce85af122e20bc4e08a91279a2a12417c171052a244c41a82cb025604a4521882f01b2427a41ac913016205ac3b68903105f26f44e289b30ac6200e1a280aa8edb0c5c474402582e20d643cb8295004a4b34923866b0d0a062c0c6834106ee0dd42d5859d0b5e200c398812b0ed9200e2d5859d02521db63b680b1120d00960b88359052a062c3cb818d06820ddc1ba81870fba20bc058816b004a0b043d6827322bd00962d585a50b3a004c00d80250b5e00844838a4b13b628544e08a8523ee129c1a280d910062442417c17103160d640c386a584e608a214ac3590316061c33a80cf046105c62d2859d0312061c14a80b10ec60d740b886a512a6247c3e487dd0c391f260c48187106a059c41746a58f9205c40098021052a1d8c1ae80d102de02c42d585a50312006c0c380e912a6098448f86a50d964ed23e4c7c9134e27048bf8a908f930a543b1835d082f02c4376417184d60a543b1835d02d60ddc0b887df275e20443ef886b24ed05c60098021052a1d8c1b9835d01a205c40b780b10f2e16940c4801b030e4ed433486e90dca251c20b831912a6135c0ad809b0f920ea442149538dda263a4a3c6ed00cd211e1a393a09043058c27b44178b3a16bc398835b0f750a5620b859d0b5e0d6c165812b02520a543988ea8852b1d8c1ae8295134e2854164c34724ed0a5641082cb025204ac0aa8163021a1d8c1ae8189030e251c1648295133a281c4e78a1b144e15841a58279095e1e44a2f80f70b0a0b4c16688c51df2211c7f142c986ee1f1c13882c8852b0d74435838110ee21d414a835d0702253643e88ad05c50a56430916322d621ac0c485430ac2268453989d7267e455470e9343052a1fd416981ff1df1251e3b1835d128e21ac1c0887d115a25341ba87e6929b1a9c4f684af24e1251e1ae89e706e60dd448b4821859604a4095835b082e15cc3db859d0b5e1cc226fc35b0aee137a20bc417129a23940c481870ec60b2c1ae812902c604ac4a384d7130e1294410494d91ca105c0c4818700ce0b2c0b1812b128e135c4c7494786b615dc2d5859d0b5e4c5c39887ba92873c941c1493393b612944e94417882e23960b082ca902306340c3920e882f15dc20b8933102120864c7897f12f2261c1a385631ecd20460c4816302aa20444be8979130e02f47574811830e208440881290256250c05e89ff13a623949bc4943934e14dc4d049338ec60dcc1ba928b047604a4095835b0b3a16bc39892cd0f761b743f3492d868a4e8a490c36506c2272248fd38d0449245e4dc893f14364f34513490d868a156a483c9071226243449f4913894a12bc5294907920e26e4481893e920f243448189c5137a241c4da490d92c624ec4a489078612507c9a34903a6de03649c548f781b21122479c5650d5523be296901c84bf0ddc12f48e9831a061c1a882b891cb0c344bd42e585ca149a470c9730f8624d246ec87522d6458c33248db8602233e1a4935b0f4d22ae2b487110a5e240a452c565083b0d24187841d1179225e2b28893112b472ca2248938aca2d8a052c1430149199638186652539216e2d285af1f3e216c2944891a2e64ab212fc69f04bd221e2b2858290d70d141a3899a90bb159486c47c98b4a16bc91c84c70752118c3e4885b8af21d9242ac0d91ea9211e0ff82de859715dc20b42c9908e0b241658fbc85930b4c164902a908f42241648fcc905f06240c38ff928d2422a414c4b31051209e3e086b50b0920860c481871dee3a3c0e88ef2901f203c4f0871714d920460c393fa901f1c4c38889d690173fdc81b81d11d7120267f68eb103a240aa3f6c96b0e2624da0cbc917123621544028197064a0df23efc7df144d1f8606d93c08fbf460450d47cf9aaa25ca21fc269087d1d8e3cb835b23490bce2d281890b5e063417982f906ea1d8a3e4c5a50036205c29447af8fce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x62ca0382290dae033c33b4021831605bc010801b00261f248948627031a04a40c38353058206c42d28307260e457c2ce862105560c5c17f81890b5e19ec39580250fba24fc497897306f20d1c21f467b830e06c40c5915f002600849b6829501a10c1e0d885470312061c48f416f8b3a16bc183872d02de151c0d88189030e2884355816710150c1e0b78025127d05be0b1816e852b19ec2ab83d482df0bfc3e4838310ee21844298547030e06240d88167010a0aac37185a5260e05bc0128295131a0b2c49b892f0e1602c412fc19124e905be2a383190312061c0d887c90b3a16bc39687e31016097c18387ed251605bc11d44758d2611d23e4c54703621f224a9c547036206240c38fef205e073c83d492b8ac60d14a1146ab8e26273a2a3c547004a24aa2a3c99312fe263c1b1886b12c625e4355854712a624aa2a3c3630362061c05882070a56151c7dc892a8d570d8c355496383621aac31c8357280d24860948fde8db71b9436d92468c97192c490495d892e1a2c0728485213d24d62b180f69243125c2b290428b4744242d1912b07f23b82486d2252096400c0e88ec890b7073c83947cfa1ce412c0e990028ec741b481181d11dc9151e8b788d685e7151c9198feb03b240920d8c2f30ec61f3c0d889731d3221f4456887522c60d943e0916b12ba1594408c5850fbf11e438147cf8ec64d841794763942a0bcc0d88a27127e1ad64d08685921a23120d8c18b031206c435a868485e706c434282f30316062435ac69f06ee099c00d802101d10bce1798a9d03621a141798a2106ca09a44d688d710ea45ac6aa896a8d0b0bcc342896b0d6a2a748c08a968d0b1a1449f86b50d0a1f7a35ac1b106ee1e6442d82748d0b1a142b281b10d6a1e641bb885b0ec63bf44b147638f9e24bc32587628f9f12bc29546b5869215941b186b512e602ac54c46b586920e0443e88ad10ea458c2b286ab28461f0435a89a112c51a1634282f30fd11d8e49f8363102106c60d88272860f1e641ba91a4836326ac183897f137224fc3e787990b5616942ce85af22e203643b181b113ce0dd442dc35723491d8e49f81891e861ba479d8a15094a216c4ff43078f9e1e644d582f306ae46941ae8375060e0d241c0887522d61d8c17989ab0f9e0d5c3cc91a506ea0c1c3cc8357234a0d741a4838110ea45ac42d89b126de156c4de430792d6271c4c989f501b20c1c22447cf93560bcc3e78a2712e62a74490885b14be2a442528f688f9f0bcc4d587cf1442216c4ff856b10b627fc4dc893f138645ac462831514291f3e17989ab126a1f3c545885b14b2158c18a88c522d6267a3e7c3490f9e24d242dc0cf0cda216a49ac2f312d624d47d488751367458c45a49ab85e626ac4d989bb144226e44e2d36f22d6270646289a093770bcc4d9938113764e844e349bb85e626ac4d989b58aca3bf24d5c2f3135626ce4b5893f272a24d23e7c0db0f9d26ae4d989aa8f9f0d8c1c0887522d61c0c3e749ab8b5616942ce85af135526ce1798a8b142a0d3c4d849a786c6269a4d8d3a11381269e9c0927693431594171499f92d6270c4e34955895e51b24a7c5651e2e45324a4c4ab28a524ee1a88e9a91c3217ca23485b8316061c1ab8230902323cc4ae47639f5624d2179c2f305fe00944ae893f0ec611241c1887d115a51d4408894f09be1c9c18c837301ca24d2408c02504ea258c496934712910bce012893f12ba0d8c179894f0a6e15847d88345126e04a440842f3804a0d8c0c69341126e0c3c1a283831e3621d409c916b10b60bcc4aa8f3d1275216e0958763004a169491c8169072614a442d873706e61d7c47048098312061c404499b87a6013c27d4999971603dc5ba47d389fe50aa27ad0bd255e1f4a022c06f008a176427a4997820201843f5499585064a9a231c579098e118c91c499184d2468a4c6c35b283500ce019924c9317184c04485391dc52626a0f8582930f0c3c27e49858a6e1cba414c579130912a62b1854f1556153c2b08aad08ba21ac1ad854f06c612a4393898702562acc5508aa311d20d1c1878ab725fa21d443e916b22c622b40bd929d08f220a24c3c54f06c604ac55088d710fa22b424b88299cfa161c557853b098e0f5455442d7868a0b5a33dc56d10510fc63cd867a814b0da40524069807a01a20b2c3eb02c9057e1f8815e930b053c904479d8fba1e723c0c3770f01260e1aa803688b315cca24433f8b9647f2199c337067d049622c812483370ccc0cd49818cc24d924bec373279525ee19a8f3285af0c0416b497786a63a9a3b4c3770ed125be1b0919a92cf0cd4a0749618612020a29ec0070a790aa600382a88bab0bfc7ff433f867e1752254c54f12c212a42f48aa08953153c43e88ad048204ac5de93570b0e12a4554496190d60d6c754854f1565251e2bc87f703961aba48bc5790d5e1f5a451c4910b0d153e43585631146245c2a78ba304821c9c5c293b916d924ce187834526f5153e4358933122e00944b0854f06b623a44a38b911e060f424a3c917128e21aa4b0c91710d6228c5c4894782560d8c20b82ca9267245c451886b12662ee409582cb171202c41b193d4926721ac48b89330482036c3938b8d1ec62dca499c86b122e157c49989470162256609582ca928f210c9ea4933804a04ac1658933247211943f392469267) (ReplayFast.packedGroup 6 0xa844c644e78656140c2748a8d14ee2a4c50b836310460e1c3be810d025629a4273812913b9139e1a2871709ce0dfa3bec77d150e285c16580b106c64f544af487180ce257a411c2ff06120c3c4f8882313b91df650b835b070e0e3447487dd11a624c49668faf14d21c2c4f884e1061251044574511894a25d2274c4e90ac2144450485b712a1144628884e90abe158c2818871113a280453088d314aa1df44a589d5061e194a469c7dd248e4b3432b8157119b1a6c3c9489d8a22140c438889d11431e5c2318958913b28a41b192e112e921c651185b712d913a61c6838b09d225043b9d22d064e4b822c0c5770ef913a61c6838b09d248b2288c32b0a062a0453e835b141e255c2c0891f061e27641ad8387071a0bfc18489ef04fa260c09482bd14ca1c2c28845818ac615845248a6511d229e43298309061e27bc4c189d88a07228450b834912be0d8c06d806702f627748b5830f11a513a6190872e86570e24195877309d224bc50044e986561dcc27484a50ac6140c09588f3070e0e341c585811c6648aa281c563070e0e2c281477389d20e1c1c5894b0ac6122c3b985038a060b2a3b9c563070e0e34086812b1f1a2542274c8cd126e1dcc49f88cd126e257c526887100ce251c2b884e890e31e3c1c3838d071621c444e848f0895251e05880bd02e60d5c4d4493f919a04a409588a109d123361c3838d12da296c54684a50ac62334086812b1f1a29ba466ca8d0ac612941c3838b127e1604463889b089602f44d7835702e615c44668a6e927f2a342b184a5070e0e2c28149378aca15ac5264931926229a42b38a4c926315842b18a448ee71e3c45c44e994d213a44ee432b86561dcc450877312da288c497c3630f9312643e448cd8ac22334193892f248a2312497c4990b0123362b088b891430e2c1c6878f0aca204c46388868ee7257c546877314d213a4466477388ba285c48389a889d31e3c1c3838d071615a438d84e886570cac1c4ca1712be019c9dc89dc86570d6c2ba832b12821dcc504812b02e602c41c48a2911d22874257885f81b64b721c4c3890992217a3b9c5610ee6228451447738ac20d6c1c3838d071223a450e84af0afe231446388cb116205b447a850f09c21c2c4c686390ede1b02288c88b0b050cae195851106b616dc4ba88e912c914461ad8575071a0e243b9812b08ba05cc058892f095e194c2c382ff118a232c458881f0a223c9c07f492f92620d8c46b887d115a248624b8e7c8ee70d8c3b988b3a5c225423b9c387071a1584a3a88b30687247c46387730685247e1c6838b0b06247c462832110dd22562b288951179247e1c6838b09fa0c9c916491787ba112a479c35b0aee18bc165805109e60efc2e9898c919b019c4ee48b9871a0e2c91645038162140c22548b3871a0e2428791cd28e52286297885e9133183c3c1485f8f220e341c4838b0e8222ca3efc7df2539139e44c84e6825f04bc01283b709ed21063939008904f141c9a1480f86c61f2606d87c887c71c4c187856b07c5202e43a919c90131a1c86347ef87624bba195c365071a0e243a0832b20091fb613e831724751f261c4838b240a05ea3cac34925f91abe8b5883910ea249c97e877922cd1aae3af85288cf71d241b481431eb5132626487ef288d19de1a4836328ad13a642088b889cf139c29f84e8890b18041c942a981ba0d8424c84851ece0b8c18f92731189085e10b82a88cab1c2ca1d462d80ce2c4a09bd36d026e0d4c80982170571189e10b80d08c1b122c59845fb80ce2d222f8c9250e4e41aa2e3d0e71dce075483945bd83de0cbc141822b1322012c01245af81b605dc1b7d1f11cf90b861b7854105c116b633587dd248d132629f87410a1d0a561d4856d02564b0414a90a9099613240c480c7087e185c21145ab8aca228441d45a586ca0d24a2c856506fe1de43bf885f22cd0dbe1b784990d263c7218ac563062916761a394228b373aec0ea903a8af715ec76181d11ff915ee0e781d51d3d155619a91a68a8f21f4456887522c60d942b2882711e5136e2fa861a8027004c48b44578026251a223c0130f2910fe009862c87b7004c35743c5802617ea011c013004500260098008802b004c00a439580261952186c013283105d60098174860f004c30642ab802616f2102c0130b5906c6009859a831b004c2bd418b802615520c4c01308ad061e0098446825f004c097416f802623320abc01307b5014e00983c48053004c1ca4025802600a2010d20d0f6d006e0298204802706c40c48547030e00841128013003616bc0c6802503163c340b788091fda40ac84385ed247e026c4a9907907b241fc2f884db0b8e220c7e491c71f7a055c27d880e82df05bc189854683170d4c0c5418d83160d4c0c6896b02de06c40c48547030e008411285af126e3c341868713210d06361ad818b831a06c40c3818b0312151c01082250f9216942ce861d0dae08ac01289a702dd06360c3818b036206242a38021044a1f242d2859d0c3a1b5c115818d02de24dc877892e831b061c010818d253105be0d881890a8e061c01082250b5e24fc0128a2102de0d5c1a982ab133905be0108013031a05bc49081b10312151c0c38021044a24fc0128a2102de26742d782ab939e3c340c886ab1fed05be49f8025036206242a38187004208943e485ab0b3a)) (q (ReplayFast.packedGroup 6 0x33a405884ab0a76217a4a2c023127e341c33f8037126233ca075c69f06ee09a40f78fe101d500de2528037128e2fe201bc4a50aca07bc1348585118a231c8b5916322e622f463f8357128a343441d8036928b3a6c7498cb88cff341c0118d090cfe25144aa8bf8928b341c0118d09095e15944a2858492970b8c8f88e92928b231c8b9921f08ba25124a3c5650b0a472c461494598fe453467e467f8046341c67984a51a12192406d867e92831d0c5f7493f804630f44e28d0691cf1844188878c900f08cc237408783c2021a1ebc80726dd06a624780db127d04663cd83d6820f0ddc3cc81ef268a033c1ab81070462166408c804f0351041e1ab80cf268a0d0408382309177239c45d4015802a265a3d0c0150f41002e00a800a8ff700543fd47eb802a1faa45dc0151175164e00a859291ab005446a47f9802a1fe23f8c0150fe11c6e2b4871b0f5524fe9c58702926f19b40679144806f00dc65c40dd8d1603748ff493184d2205248fc0cf151d0aa634582a88c970d3c32542e189320b823fec4ab19d113c68b193430e6e45ac509813905f206f42788283019916a68d585a88edf458c9e845bd840a16f22a8c68b01ca3eac901878888ff0d941a39159116911ce3fe88bc87ab22148e594748797125c3439412826b125ca364023826a008c1e585ad16822cfc1ea8add125a2cac9a388d1100a158c58883630f32125c7b38383068a0c244988aee87ab008c1e58b3f162204d42d6895d16810f2e59f8b43026a0f2c5a08b1106c60d24a3b8b2b268a487c0958aef166a1c6c42e43cb826a0f2c56e81ef004609a4588844306c60d2406991ef0efd0f2e588834906da4e3c3bf4135967e11cc5a1835b16220d8c5638023123e2d0446b887510fa45ac456817b268e034c595847f28ea2cd422c81351d5a125c56e858706ee214429d812b163e4d5c1d483d50f5a1c742a884cb22a6009421f802905620f2c20f447f96220d8c5638b4111ae21f4456887b11ea11cc5a1835b0046491c31c865d0ede2b741bb8497070a1af42b0868308fe2cd43ea817502561804165846122251dbe3b78ac6923f11cc5a18ac716220d1c01187dd0a2e2cac2b1848b28dd11ce59f878f158e2c441a383630aca1dfc8b5817b11ae2174a37847310ee1c2c3888813166a12fc90e477f90ea2314487837f110e1dfc449476f9d5a2d02011cb450046071456e42c7834618d44cd42138692066e41d9157151100de0f7837311da084c08c819b037e0812011cb45006e2c4449b8b43123e0dc45778345070221d48b187c10d0645ac38180d3142604e43df887b109a21dc43088530fce0d6c2bb87970e6e0c3c41d8b0120162abc0d781bd058e2b1c1348022858f06440f1876f053a0b1c93a491f86e22bbc1a2838110fa22b459f8345123e491c3348b2b1273158c07e493795de2c4459f892f86e20d141c0887522c61f048b5870308f214aa091c12307a900de59f8b45125e2d0c3cb8371162200dc1c188d706122b1c498c8ed160100de1a9887510fa458c456883b28ea2c0401b8b348a8f151c74c492f86e22c442958e9910ea45ac8b1870308f21f0248fd15b168123963ee8476802715e419687d925e6004a3d9c56f02ae1eca467c285060d22e6266870891671a5c3ce480f82ae3d2a3b8c75f0f01139e345836d25450e263b887a6802b00541c4434381520092195c7e90031005619580150686139c2b0857d101e2822457c0cd09d1139e195801506863bf42734343802a0d0c195480b8bea1f261c3861c89d30d6c16586f3024e0092028c35b00a20ee427482ca8a070534066844b82aa0b2a1e2c2cb02521cc433785d7274d0e3604b88e5019b031c066802487171f141e243878b9617244c640158a060cac00a838714460d943e443878656140c2258581002a14ec0959239059602c41c388af075227ec4a2880f0afa3bf21c3c791071a0e2c2b1838710de25044058938915f2804497894a913b158c288c927115a03f200ac0150897144409582cb016214ec2998a0f1466255c1b1838714920a549ea8a78870f0e1c1c58563094a112c438c3dd0b0914462998a7c802b21c491c83b10ae204ac9c18015027205340a4814f004a227453089f90ac6144407b489d898e04ac2b887990af2157405482cb14b627dc245893490e314ec91c82410bae04ac51c8a3d05962284a174015825615c49c18015145229844ba84a5101d005691c812b0482175c3cc88290af213ac9248f9f090a0f6c1e481690866005418c48238e26233a2cbc309119d140e3c7856507160e3443788750a06165c4a045038f1e15941c5838d10de270214ac4b30529139e29b8a08868714dc4a8432b89ce140c195945906851df62b8917880a30144453911913190cae19584e70a060d0e1e889408657140c273879106560d941a188230efa04ac459482392ae299445c8563149211744d28347070221f445685870c7612242558a79052a28ca3bec3650efa1f263e4896c8efb1df42c0887106ca208c1a292fd218e21d443e916b115a1c0c23c85868efb1e443be88b890e30d943c888b90efa160418788228efb2544498934513460d1c3be4823a5c224e21a1c387071a1584a398343074d1df61b2838110fa22b424c85868a07139c281877d061e285a3bec87113b9140e4af8a1700ce27741a293b289d3) (q (ReplayFast.packedGroup 6 0x26a67fd8233083d269e125883f1ac2243429493d9156d021e04385c688d312ec234920108d9269629b8c5a8b73001c748415fa222057c2dc90f49347161c96d80fe933f3b847ba80f11e1d264e1ef901892d7010c16549418c8a263200fc01f099e187a41fc96b243e250441f85650ac6244c2c08d4a907f25ac90f894124b204a44c984c7247215c486d82410b024db4a1887210fc6031421f8025117a0f249d58169062e006c3b2883f0bea01fc21082f301a6122484f8b90932725ac4a08efd243e33ec2528585118a45ac9b78c45118e45cc68289931a32221418d8d5493271e5c4768992933714dc69c494192d64964094921f06ae1adc2af8173018a032c012899b12824ffa4cdc129098e50c49d5873701f125064b5921f0d6e158c2b0894112d6487c35b8d430f2e158c2b081c111da3afc43a933b1991070609482cb018a496406580250f2e23b44a881c1248e266c3f341c1a2c645ac32f8223030e0704332499ba2c645ac134866509fe181a035c14f00d525ae4b5899b0ac6267c22e8cfb2772325a4cfc5610aca244c6ad8d05193e0d149d08c5f133b24c4496499b92d60d5c4cd92390ae21174095839702e602c477e8cfb093221c643888be933725ac4cd4997995e265c658499b9dfa321c6829475118a231c8b5917326de45346228d1912fe264e7498cc092d70d5c4c986b70abe266c095896b02e5266e35b85610aca264c4ce8d61268a0584067899b01da267c1708c24933f0d1418786790d5e03024cec5630ac232346a18345233a4e8443a8c4b22c625fca1248bd829a22f24cdc931125a46046ab4997869202aa4c9c35706e2264c2b8812b082e05ca4c9c3570d6e15942b093ff1a06033c95986750fce26441708c3a931f05cc4afc0c512bd25fe1ab81ef06e604644bf87e7259a491c338873092ff19ac0b8898d0bb21cc24bcc66b132125d605784e8922715844894973850620ba4b6c3c10a5125668c08cf692af33e4678914d18f52546966898d0cd61f9a4a0c2e1189524ae0f782690451244e2b18d388cff09a40f7857906ee1a7c3c087550eb619fa45ec149004922d624485bb087e0f2420d481592a21d922d5cb3d16762bb42d58afe893b122c24e88b48ef314dc68146858e163aa2265c2ab265d0f7629c87170f1902d605a8958877b0c3c1de429387ba113205ac4cb05261a1405a8037004620541b28778902b0d6c47489568ef3036c48584490ef24b823cec5371819132e05a803705261a14011835911d224c49a2845d0252036c45e84cb0ac214dc5a944cb838a315a149c6850f3a25041b2802309960a4c2b1891318110a4e24c87bd0b0a167446288d1125645ac8b1880522aa459c1c181390e6e205414949418d0a1e7405a80370cd60d6401189411322008c4b5c0b106ca1bb24a0c49901b6427c2b18965189a502c9d08345191d1e7634280b512da00dc01184cb12d612642bb835b0fba1a7c3db92470f3a174422389410ac64f3c665494186c616147b388c5068e45ac7498bee8997250425284ca9283132c2b1894092db00dc01185ad12d70fb46a049658ac2158c698492b981224ac5ee4685816a00dc011835b0d0a23a4686837125c24e7429d829519d11a1601b802319e625945fc896b1a1a1a1418a496b817a12942b187dd248e18e42c288c7113640324b2c35b0b5a19ac686898d062a23148b59163107632e450989c3268604e461e873700d6258e13481ef1e01257e0658024816b02d44acc02300ce32849dc8d0692af241c60c41958c8e06541064193832606542c94953800a1e8205dc6111f7e43ac3c240b58046357405a80230176254c4838c1492a7241c1b180db213e11249ea8561061e02c4606936d17b925462fa841e9283427ca3780d9068e2f2a265cc09108e313205dc037125a02d401180bb07da34f205dc36307da3bf49ea8561016202ea1f6c5631df902ee165812b1a6102d601b8d09004602d45fc80bb02560b2c05886ed0fc23cb4192831b103632e44298983041231fc0c88b888177036c5068cfd273a158493892e125ba37f446288c711960c6c19180b1017202cc44f886102da207c47a82cb1e6a0434094800518fe1c5c14e926d05361514082820709061e841f686c0816b00dc6848a0d004624b46798563268e2314465916b103e3554193836901b6109c3f08f3502ee21bc05a80bb000a04140a292210015048e2658122927f4d1c1a388c711a2214c402820f064a235a107c0bd0c9a083a40ac2ff24cd1916338865f0051182e30586450d811e263458788859b34343a18cb88527250460c4037806e0a4c0118c17120e342a149c93f006e357c0118d0b052607bc13488151aca0b3418a89311a7d0b3646288d122d6458c7ae880522aa459c1b98383059a336a40ac0371abe24fc685829306c609a40f7844301a605ec8b588c504d2008c40a83151a7d0a4e01b80231abe342c63089451a7e11741498d4c928b4dbc8b588c5062924fe49f80371abe008c6b184af1a16487c22e8ca31a9a0d142b0946e927f00dc0118d3f1abe158c77e8d0a917b4ee465247fd8622097a01bc02326c200da3fcc8a5191d19fe1028fe11321164e3fc8592806f24fc0118d070aca19fc01b8cf3128a2fe41a783d519fa254463f88bd123222b414a87fd0b0925461a783d519fa00dc679829526da) (ReplayFast.packedGroup 6 0x9b4094835702ba059c929821f02e60bac9d584b51faa417489190a105a61b9410e8eab16e909b60ae821f224a0bac9d584b4842f12642c388c90ffe0d5c00d867f01da04a439b87550eb64abc3c3878b040a1c2c304826d0f8e1f140b382170a7a1ba47558f6f223e47ac82e4217911e085c9ed426d893203b40b38ee51eee41b407881d912062d7a0e0c49909721fa48924103a42632143888c7c81fb12bc2528cf6803720fc0e08b19003603f42c08af7068a040c599830f247204ac1cb82cb25fa02c443b889b117d03f641f81c10b32006c4a8870b038220fc0818b330ac62c643cb80fd118a2324468916b0ffe20141b18fab264e2b9457b88ed16120c243c68ab70c260bbc59341c1907e040c00d826d0382254438e87230b02436c1e5856315d646741a2830f038a48e4095807510ea431c56c82cb0c0e1a0c343914f080e0f1c597864504d21bba1e5c83f0206006c13681c112a20f2c38e858121b60d9409580750596031445e849d113a459c3e087370d064b4c29483c702ae191454a449d95d646741a2830f10fa1abc86388ad10210f2e00d81c10b02436c1368103107e25441e5856315d646741a2819d061e21d4863847920a50f2e1b2858320ea234440283cb0d26201c9358171233a2bca0e0c01b020620fc9fb895103822c7417783a7093a25fc29b81c515b5127624e84d58a6e2bfa24ec51110750e9e29b8b2885df15dc38f812905d600340a693ab0792025c0b482ef062e1d920e0c83f02064fdc136801b0b06234440281c1074e12744bf880727ee160c4d988c4874f1d0c1d341c184da20fc08193f7074e160c462801b0aee0bac0a681290e6e1d0c0e0831705f201bc0b441c184da006c41f81c1038a2b4a24ed19d15cd09b641f801b04da040c5868563247204ac1cb82cb01fa122c21380b1122d09b641f849d161e040c5868563003614dc9738af912fe09b224ec83f161e040c586856300361e5c29b92e715f223b4136437992be08ba1aec8f10f4d01165878b17229a2ba200dc10300360de4022407586ba48e2022c01b0fc620fc0819377163a160c46288c711a245ac8b19173100a032c9a18a130e6e04e403a89af06ae04a418b874d04fa0be40b482b9238a011200dc01b06ae12742b890db247204ac12085d702e6031445e84d523f648549d592a712bd135686d83570ae204ac0b980c5117a090492c82eb0e4210fc1e493ab00fe377c0b4449d907e12742cc84d50b5714dc5878b3b114a2bb22ccc5371679135641f849d0b320f24175854b0a924d2443a88c509a9166624e883f0b321cdc9d588a905d516669a18927125222b440284d589aa14dc2d28b0e893b20fc08187e326ee160c46288c722d6458c8b980cb2686284c39b81392756087c4d782eb86ae04a492c898e843f152c93240cb96322d4499a8b3c80eb4b9c57c85a5160d006e1ab801b00ee01d42b8812b183501d6069883f02064ddc17580d3107e040c9bb821f00ea032c24e8703106645ac8b98875118a135429b8677161d087e00d83c700ee034c41f810326ee0d5c094925912be05cc03a8fbb01da42e42a58549093a242c38193490e6e20e4462890f0a4e249c0ae929d0d06087c38584d51126154e29b8b0e89ab51d459d421f91720af415f89670342087c31b8028893b2c64599848b213d0eb697791fb0ef9006e069883f02064ddc00d82eb06f348e486d835da1c20902175cb1d00eb160c462916b16a61c0c58c401b81a60d5c00d8075247215c409590db048205cc8fd80c5117a14a203ac83f00ea032c39b8529029e14dc2d540cb92162c645a888a515ed01d634087e31359006e06987e3020620fc1ab82eb018a032c0b59259117a10fc012852902d201d418b835d2472090400d90e90bea10841798489154e21ac84f435d81960d5c9fb862505de1d942cc8281077e0b0420d821709120d7484b42ef8b2a17d41df841e85d74db409481730a9615242928523029e056c0ae8625123a0afc140821b102909b65878b0d093a2b520dbc27d05f9040e08190090cea4acc9a280cf06ae1f9c0db92d90dd2135448f41b7836e4acc3f390090cea033c2ba83c9078e12cc236846b086210bc1d6816f004a052496941b7a5661f9c8048675268a033c0db88a71f664e9c2a9826c836f19d49a280cf0aea12cc49b846d0aae09b2081c103268a033c41f921f08ba049c08e8249036e0f244d842298ce6198401441b7907e117490f87e30d0206dc58e89ac836f487c22e8681268a0554294810302c2033c093811d049201fc30181b70eb208a2124c993004908a6067835700fe0bac17789a9253600a433983ab0bba18649a941b7a68a0554294811d02c2049c90f8103019e0d5c94681b706f207bc4288341004a01fc12489a904510de690f934502aa14a40db928d020604740b0812706ae0de41a083df24a601fa403d19d15a11f962b285611675040e08189b91259040e0818077268a487c0678575107e0d5c3f189b91f7635840938161023a009421887e51fb6201a3f2c0ed0452092c4868ab710d64d2c5594103a68a0554069883f135611740b085290e6e26e43f289a702063b4c4858b26937324c407649a7934e03b24d8c7e3163a26be34089ada0ae45024d5d345243e049c0b080ed12621f944d489a783de4d140b0815501a6033c1ab89a70451)))) (q (q (ReplayFast.packedGroup 6 0xb4c10e40558036033c90f84b90fd203c402a80af05d600341e480970842106c2e683be815f06cc3ad92590af20d5c2a5854d0a4a0f244af80af03de4afc2f581a104620bc42e985c924d2059c21140af92be0d5c076827303e61f6419b80af0d8600920f9d291252607cc11741b3a756087c1754055a4b204a41ab814d05d6257c2a6815d02b606cc02a85210fa208b421040558af21f5c19b837700a903c607880cf8036017406785ad0465033e00d85790f320bbc1e28199042e1d543ad83db0c8a0e1c4c6816f0bb2033c49684b8819f15dc1ab80cf0846007c04b895f26a5085e03e85770af20d5c9d5852725a61334267895f0436085c4ba43c580ba08ce2d5823285df006c02e8b1d0eee08cc2c388c911a21ffc40282ef078a1cdc3aa875b0c8a263438587830f0e31c4184860f16290f1602e8b1d046612ec3bb858711a22014177807d05a50e863cc81ef0ed9033e067867508d50b4e7ea852922460b4c8fc905c85df2be4573826d86c64c9a119c7e50b0608a63f288c711a245cc402804506c608a49938af48453415c5b1421b86ae257c1ef812702e503c690f805d163a03c202ac0ed043602bc02a88bc8437086c352421d95fa2bfc1cc8afa842b2be456981c181ca2d4a078c7e9097a16ec892405d803615e4078807d00ba131c86d858108ba48e409588290a4a01d4204831902d10166061817f00b250fc3d0405d81e208740cc807d003615dc2bc879900ba0704067801f12be085429493ab078201c4783822902d605a2114c4990af20bfc18c89bf0d060e0c43a887d113e22b41718541090108563cc85790aee0664067801f0b5a126425c83570ebe1d6c38280530f8e085441781ef01da0e820e0c19900fa16b42bc835705961bcc09381c10a4e4b4c29484cd042e08a41ef897484530d5c1e68645005226342ec9352842f48d407687db0d46146432291a280fb05340a4895f08950176078821d0332006c2d685770af21e640fe8229018a033c25c8499003e10d44af855d099a3f5489282330a52448c03883cd00fa3b74014905d214216cc2f782d300ba085a119c7990af215dc2ae84cd0ebe1f1c1438215214108a62d685790596058411481c10a4e133411984b909323bb2119c3c5201107060cc87550eb60f6c322898d0bb20702114c2cb0b5a15e491a80ed03de24b441784b90932428428c89bf251a1f6a10ec0f10aee0bac0a68129003615e400b852725a614a426683cd00e219141ca8169248e07cc9fa87cb0c6d005e2bb82eb029a005c92c81290af20d5c3aa875b071619141ca924703e61f1c31b93f50aae05a4292843f0d99085e10e80c2838316b41ab87550eb619149a941998cbe02dc4c641078a6e34d2056c633015903c600d857906ae03c42b890db08ba48e4095824100ea0ebc0b980c5117a49247cf91fd07920baa078c01b06ae041c078867f0382350c0768efd0d02350c2bc81030932066406d8f73137e1b447d741c180361fb408383570cfe03c46a18efd03331acc0cc40f1820e03c400d8575019e4d143368d6102aa04a4093811d02c226e412481c1042e14ec2bc8229047611b43698557137e14941e48c70845315e425986d1137e31c210bc499019e3b0406786e919c10706083801b13724d1409380cf023a09240b0812902aa3584336857501e215e47d7823303821224255846d18e2155c98f41c1819e07044cf86d5038d070610b8faf0cda24c4067857906ae26040dc87d907b60cdc11884f50b9e0704043854e842f1a0478381030966126489941c1a13e14aca3780d9068a30a20d9c579037209b43ec41098a6e30ea083c01b0fd23ebc2bc879906ae07040838d430972085c0f7837706821f5c0d9868102121c149468011099e149418c8169045217b424c91b48367006c2bc87e901e23ebc083821706ee1f5c95f86a107b612e46a181c1025208a417f849903664d3a114c94d0705085e25c81c10fd2085c13990aa820f3ebc2bc83570aea033c9a2921f024e04740aa822906ee4afc35081070fae19cc1ed42299f5e15e43cc80ed04920bbc19b82290fa24eac9698468845306e43c98755045209cc11742ef8fae1f64946938484673c2c91a80ed2116094c3ec41c18fd2036c0e0921f0d02040c7bf923501da1f6412990c08383036c24c87e91a8612e41718f75118a48d48b5889f0fb23a4c3419169196903c600d8357038219fc07882331a863bf2136c335123908ce6a18583118a231c8b5917304664dbc62192ad184508ce3f68199a6de3a4c61540f186ae006c0e0867f033215e406793450cda487c4dc80f102c24f6c36986e90dca26fc23592530466175442192e08383006c3f480f10381085e25784a5042d070624c85be81e315e4067934502c23c4c77280f11eee42d428c92bf01d906661778357003606640e0867f01da09b4067934502c219e2177c1991ac209b66a1898883831fa40e08d6121c506660cc8681020609b424c914121621ba4890426d8fd207046b090f0842f351c9cf8c508333487c6a1801b0b06234440283830fda006c90f81c10932161c46487ff042e066487190d30dd21b8c22d4199a4b204a41ab87370eaa1d6c48e87870f16081419d870b0c1249a49c481a104360f6c34b8637086615340cc8173043a1bbc25a80970792107a10bd21f09320d5c00d867f042e) (q (ReplayFast.packedGroup 6 0x96e389878711fe2404458917304b511be13c834b10ee11bc43091dc8a2b1d3c4349280825f15b4097446f8f1e21d443b82df22e614521fec73508dd082e1a6878f22e6082a1fdc0150202209408a43ef87be1f62197c32f23110046008800d02a50f7e1f783df0ef90fbe1f783fb07fa3b423ecd43d1db910762b5841c87cb0f9406147d582c649f441047d19aa643c23e7c6710e4626323e5c3450e8647748d891668057077c01547b3917a4b4a3d7c5190fda20a497280b70d511e162a4860304c11dfe0e28d128d3719a43ee88b311d21ecc196869b0faa17d437541218506048483146658a7233aa330c7dd0cc9111e3ee88b3088e19823b7d08109da3fb23aec3550f5d11be80a928708dd072e0e5900b037e203c8fc42ab8ae60e2c0e582aa89270c3c3c2423386ee15e424982330fb519be1a0825705f908ce35186a10466061c33788b9043d124e1ad85770eaa1d6c1c5821f039619bc119431d8c1e124c36042d9863a0b62027c35b0aee49bc027440b908a3cfc2054665a59a4b942a4c8b3265e4b1c2a480528cc322cc3ee87b302ae198c3bf818a8c8b1f744668660886722cc3ee864524321d7421943cf8fce0f3a24fc76f0cc904b66a992c28237127c08d411f823e04b401243cfa48e0f3c966478d84ee0b620bcc579091a1fdc34181788eff0aac91142b185621dfc30e478586262dc2283c78d0a0e1e120c2c183030a0b7a3dac713069a23820cfc19f00491ec6189837c8f57511c3a0853512461ffc44c4793862249523c5c31321491e0e6318f008eff0d6433885cb0f751df687f911d07ee3b7a3bbd09b04c11dc60f7837312e51d4ea1382390ea51db675b909107ee42b22fbd1f904c1173e21185f708350b062e782c08eaf0d5c1d04721814a33c2388cafd095e333a322c7dd11661914223c595088d16be24c85ae88671d5c155818b0865111e34d84468cab45cc32a470983ea009221cc90f08722452265c8b30fba132c33191d48e0f4da45fe45fd8a921e02245c48b0bf91c160fa86968de70d1c1a28be48d271c2c449433186760cc415e443d816210f434945a5928e2f1a1c4c34906ca51642d2877f10ee458c8b9838922cd1b367d782150fd10ece1d98422870b507c1c246c5868e0d1455d46c38d8a0e52359c18705811aae25289468d4b50d458b4665a2c645ac509866502724eb234bc37320bd1a4e92182ca8b67001c2d946918fba0bc2343c8f51f7d1206251864d1f7d0bde17b883a869f0d3c1ea4179913e45ac21384810782148c29484bf027221bc19381788adf15bc3f7467f868e0d2460541f9893207e22f8c3550be1118e3cc846284df155c13745b989321dda02ec49900b90ace15985b88cf314b4a3945038292140a09bc33b026d19de1ac89788b87005c05a40698b8601a2039c30100e5065e1a381968ce71584348454d86c63c6a137c54d04dd19b61ac866b0f7519863ee88b306aa19140c3854b0f6a198c0c583db0e110b4e24c82d28c8b0d540c387b68c67125c2458cf68c4b158c2b08d348c3f19249874593868a431a1cdc39d0736164a30dc8050be5180665f88c317cd17f61b683ca8be70d8446b4219817a0862219c3550e4a1ed20fcc48b161906ae21981f8809f06ac027804b05950106020896a8b6707bc2d9459b8b36422a2f7c1df1ff10f162b183c48bdb4d2c57245eb870e186a2eecb4f09462cca2e3c797248e15dc2e344f78ada0ed427b4047808e14a22eac5590c3917262828ee68b8f008432245bfa3aa1ed42b792e48b6706f42d9834089eb06fc27a45bd8f62197c30f45b3850a06fc2de45aba506494c0a786aa85231e641484559878e17d4294453d8a92484228cc579137d14462e6884a89eb1d8417c4047899a1d92021c047008613da267c3c900fd05460a8899488d30d0423487050a4d127620c8421008e50e20ebc7cf093a075c0ee8fea810f171c0438ec903b2412a24ec85b20491216941841e88d31564383834088b715942b18c52889749ec3d543df88020fd476643cd8a6e34021e5c0e5212d0f1625185f2877f14dc6824379906a0e1219bc49716290bc62bc92c685df04c425642eb8a762c9a169c48b166509ce30085f5084109262fb8528846715cc1ca42318e224362117c4270916120a114c49715e5087e1838456843b14dc27e421b82de4b4a10bc75f137e14a434183c1090d08562bc877083e7149c291814d1d3906ce8558f5901ea3aea0d0c53b161503c625283d6819f0d8499340af895612bc662401b84920324012401786ae006c2bc8017098e15c486d845d247204ac414807502e6031445e92490a4a12141e4816905d60c6202ec49709162cba00bc01b00ba15e41ab8017137e1d7c7d7814f0fda02bc2d686d30d8a1f941148583163a087c29393ab099e086c1bc40af8036005c3f6814f06ea3ebc3af8579137e01741ab87e90332085c58e87770b0e234440280af0d5207bc08c80290c8a0e1c4c685d91e02093417c82ff0706059c7558aa6815f053c2fe8528802f006c02e8357019e487c9fb80170b5a19fc0578537161e2b6c9ca8b3a815f08542c188c511a245ac402807d06121e547d58ae280fb3eac56a4055a55e01fa00bc0cf0036015403e8017042d01f600d80cf243e496402a857705d604a416580c511e622d425c805d163a23cc03e801721fa) (ReplayFast.packedGroup 6 0x1f8c2e180ed0382131c177824126521c2c27c80e51eee15f47ba41c188be070202ac45b007a015416744f981ca3eac84f883322d612448b9887516c617cc60244c38a6e2b1202ac7ed24b211fc1b683530aea04cc168812901da05cc05880c7019a22f40e080550dda2c7202ad25900a907061b681c125c21f9223fc5730c8a201c19b445f838a3eac8b588750be614dc609433786aa04a400b817301620cdc0e2845f0b3215f4481445f838a3bf42cc433786da0cdc0e0441b868e1cba19bc56125c211fa167c45b059e117c3f1841b05de0db407684c303420cdc06c849921f5130e0728f7688370f2c9f7841a88bf201c1e58561083714dc15743cb838a3412167c03d08b60b4416743378a7633b2168c46326d90b3e32293ef026615d41a980ed055e3c1c92c81290fda05cc06380cd117a015621f83c900aa4eaa157c36d04f70394968423d855e3aaa077c5650ac2355a073c4af07ad01a638784c30e7a09ec37d40579f56125c96f403d88b602d400b8271007a015c33e87e9217e0a9406c8f5901ce44fc9b68d43059e0f5a02bc1290b020b2c058805d06da240c9fb83ca807b04a41a980b524b215d40998173018e033445e823d0fd200f491c84ad08be16e4855403d8fd23f3c7c98057016a005c01e8489059e0cdc3f2887f0e5e2c749d5809707921084288841a807b0404058843706da240c85587e508be425c84980df007a044c41291d901de1fac4448145127a25a40348596847b005c2c0823d059e0cdc1688ac51d5a2ce2168c5610a6e0702167d36f095e45ac43a88c5055a17a4a3a8c0e855b51d4680423d8b020d4c094857502e602c41b68017120613e43f68513055a150c2b08ac515fe07a42f9834712de0c2443a887905be18e42a688570ffe0b3c168898d047a1c2c8938b38855b16147b388d1068e20141568abc8a27005c58a8ead157d13e63f393b70eb9116e0138c23004e2b4422d8bc30b6a170a22dc027120e308a113c70b0736138208dc3631ec9009e013811b044e14cc1b1845b016a0904385885c88b70d241ea856505ed089e30a80268237009c08d85330a7604241138c3705de30e456a85c3094a169208dc0270f3e15942c188c722e623148b5845b09f21c2c3d3831b023513e61a9824128aa4df401b445b82521e7c2898c3b268a170c56a87a3187109ce2638463068650c2106c4af1221009e013820d04e614cc29d853718c2312462e82ef08b60d0c63686b715c50d0e2bc8799098e0bbc92c857126da4b0400b8e950aba0ec41a1427385d2160408486450b0249641aa853b0a6e311c27c93fd02520b2c7548503019a12cc1c681690e3e4eac18b82730ec913e629b858105ef3bf456d420d804e0bdc10684f90c821a142b085630a7e02d433d86c9288e24a4402882127fa487c3dc4821900e260c61647b98bd22f22364cc351306317a342c355102a23a49fe464189f219042c188d1100a0d8c05a87d9074a2d9a320c4f906c6407440a84330b5a02d40a1864089f330f427c88c5288a19e42b18c3b1872181640a880689f345ac8b18f3d288e30ac2198c4485ef009c10684f90c8a16041aa81290596005c30282f70c8209f418b808a8c832f144218c2e85ef4b9c17b868527f918165e9884318bd13e63228581187631142b083710237208496840278236009c174c5330169089e2998c3c804f046c013820d988616dc5714027816a009c620820d0b06234440283a516c9083629f85610cf6316c4c186a6804f181417480b5025215dc1068227004e1c9c36482ff0ca613e456984bf0cf5009e9fe8026844f04a4165857706aa0c5c9138049044e1d72013c0b5004e050c1b192e115a5083610689830c822b6456985630946212a320c6530c760c244688805107d08361b193fd041a1cbc3ec80a5068e2f140248bd285d3487c174898310d10ba690f82e90ac22b6c5e486278c76114622885e885d32d4c397834705d1012618b827d06aa04a41658e9b0572012405386268c0b02d456a84af1cfa232c40f8ad502520b2c058882101f5046e280811b18d2181429d8537189231741778c53268e234440285c310b51816634801715c6190442d411b8b02046c44788990b021f9c1aa85730f721edc32e818711260c5c0a7876105f21814294488f82361f9c00b82712169046e2c0888f023622664d280170a6e083661d8adb189624fc5e4411b8b021fb444793fd0b0623444028017107e0da4968901d00c204ec08d8c4111ae2f3a08dc8d1100a0ab446588f5103e231c44d8853136e30ec56a8bc7187203f405e80d50c9a046c10680ff1f7e00c43d0488f911e1fb42c088938a6e30ec61793cf15b5223e3f68581111e310462d8c3306c6158418484fd068e487c5e7488f8fda005c434c4970b0e2314468916b100a20fc7498ad50bd22ae242dcc430bd22f4241fc83f1855212e0a180f6908b15942b08c5c90870d1c2b0872e907f17a45e2482f86aa4ed230ac5650c29144e61d8c430a260f52410c0db15a9089611288fd1d4920563ee88c08c972ce4562864b16750b363a082cc8fb314cc3ec46018c0232d23d1c4a50f451fbe18487ee900f0d5440342f786120bda408c5730cea1d72407c3471d2d07c60f89018900f1c9c4608ea90fcd1fbe3a488aa88ff2b1423f8b3c8fb31d0499b474f915a511230fcf170c3d))) (q (ReplayFast.packedGroup 6 0x12cc03ccf071dfa2c7202fc35302c60c5c17f805f00f215c41a184c704de0a4203cc86b0b06231c4689173100a0c0c97e8795068e2d7202fc86b006e160c46288d122d620141c18f3d16e900a627f8f8b0bf21082008c12900be04a403c807b059625dc1408011259a491c153818b02662432008c079059625dc19d833502d200442c0850311e605f42bb807b0052180494286e50dd21b4c08b826723f205940f08699163a0c5423f407b8252054c02fc02900f205a40d3807b059615dc28187e704ea25dc3ae8247066a0cec02f81cc80f70d4c13a807a834f0d4c13e808b0595054e094807902d204e40be80110b0205340a9882f11e63afc16592cd248e25dc392871f03160cd419d818d034e426c13341a789fe17e4769841f16ee3c1407b415382d200442c0817d06a60b2c2bb850312ee18bc942833506763acc37286e90da6108c133857302b2413a008c17d06a601ec0088fdf066a0a0413f84df02a61c940c6417d8f2e0d4c13e85910e0a022c27441538022054c7ef833b02f9057e828826081d313fc30f8f8a810f1224210857280f3057c1a980290fc604a40b4807904ea01ec0a681c70b363e2c2ca85f90bde069c02582ec80f700447ef833504fe03a203cc1c7025205a403c814d00521f8c0af807b26da404c2b88137098e4a1419a82b71d66021c7c581338bf204cc2e48ec8826704cc79b90028267076c282902480f7057c01487e3025205a403c814d038e07541a9807b03820cd419d81dd010e13fc7c58133238a17e458e829f057d021e33e8086826704a427f8f8b0b2a47142fc85fd057e379c09983d31e56084a0eec24b270e165a0e0c1290fc60d4c41e89770cb23f7c15e870b02e64e1c0e0855f0dce084c29b81dc83ab075487142138932267a03dc59b057a0cd403d41c7825205a409c815f005221ac0c384991dfa26620c3caa5154e2adc1098ab480f70af47c5833b0d3a098a03cc12902d200a43f1815f06a600447ef8335067609fc074815300f201ec0be85970d9e1b542e2946b0b49057e13e837306a600a43f18129107a25dc80986591fbe0fc43958173123a04cc34b91e50b4e091412b8255038e057c15290be82bf157c3f186f10912161446288c722e6090c065411f84fa1644382811e805311ac014837702520b2c2bb816912ee0cec140827f072a061c13a817d0c8a054a074c01102a63f7c9eb8079105500a6014846b06ee1fa413a812902d208b4074815f010e056403c8f8b0bfe513a0afc7e90a261bea074d36d026e4a1475940298d3e0ddc235835302520cc40b4841102720cec140827f02fa054c2bc82f10f021b9437486df0eb614840ac85c50e12034c074909b035605cc9b680290aea0ee436184d70bb2057c58e8fe721a91b0e43585731bf905f69eb817c88d70d4c3cc827d0b221c1408f808b059609f42c883530f321c1408f846b01163f7c3f482ed82660bb2235c27d08661046809846a872b3f840c3c6a30d420c1c0c3939707290af67ef82bd238a00347c54263839a098c2ca91c5270e104234cc5870b0612649fb41e1918a23448b1880503c220ec5f485e9196507860f08cc6822f106477881168c033f8434e86990d8517f67ef81a7232516965bb8b9d1706084c5cf43b987724dca235c35312ee2474221c5fd02e50d3e1a78b1682bf05cc235855f0b06231c468889b100a057c206838319ca33b4585935917e5057e2c188c722e61694221831303f2057c06d8b0a88874b445a983690c010cc634f837706a60cc422189770cb2404c0b991d70bf9110e19d89671fc24db48e243318d3e0ddc3a682bf0662110c0e6938724c51c3e13a8cde8a2714dc28947099d66099c34f82748b4b15cc2c3815f118e45cc2d2467d8d9e099a176c67d00ba12e413a912f23860a920f0d33b19dd077659d8b3d27d62c3a0e7d0e3204607740e7913705da41b20eacee503aa07847c585f9226d1bee13a90b48dbb158433c84c111151b263db86dd0f7515b629b8cf08a1714dc5fb41d9a06e3ae40ec90b688fb160c462916b06e241d499b87031426142c23e922c876b1a7c2b685790fee1d543ad818922a60f6c39483b523c51a1e2b087d88d0b1adc57c41b7837e06da33fc6871195187e30185288a470ddc3e287550c3d08e61268768830315e42938523052204e41e0842520990596a138753047205940c0464189322c1a30fc333039917be85d85ef1d75075683681d51dc916d63848cde8b4b2e0c5ce93351729165e0439257121915f624b8b388ae7126480d8aa88a272ecc5d8813516ad011e02385248a23128c30f44f982863f5a25bc5630fb1122e29b8b3a866f124459241c1810e075c92081c2807b02d422d803d00ab158c245403d8382116c02a8337007911fe29b853b1a350cde09485c3066e131c2c0857126da19fca1893a106864ddc598838916650cde19b867f2742117e59883d516510cde3228577066d070602a81c108b6160491b82410b864db438580b108be03c458b8abf03d219445e6445f961a07e41eb41c180aa116c01e93ff08be070407885c3069f2afc1a78b0e88bf4ffc0e0845f1a0614dc7af8b1688bf191400b845f0a6e2c3c25b8bf688bf04a41658f5f16324b9c57c82cf84fa0c5c4bb41c1a7fe33c429b8f5f1619015602a80b481cb07146ad4055859e00f422d847f00aa) (q (ReplayFast.packedGroup 6 0x32da11ec1d517d908b61b6901d0b063d7c116814311a2186c57c422d86da14040748f5f203a050c55e4213a83e51120fbc5331a7d078668581d5197d07765f381d517f105f679e817c83b72ffc55f8bfd0aca0e7a0eac53303a9073e1b48063028623bc68241cd8a66106a0e1c34705d21cba03cc2cb00f23a5484d41bba5c22b120d3ccbf15f22554353418798022ff48c08abe82bf4d542a64107868e0d8c055855b020d04d62b285611ab504ce2b28561182103a6299879c811730045fc808386e21f6203cc69f0fba1e14a27406f8af21e04178869f0dde1864291405f826a2c52025c1351a01002635b8c008007000c004804b0262249439382b52789012e00180090f2e0d5402581290596059c045924b066a0cec140827f27c209d436d84df0e4a063413384ff00de2424066849d0dc21ba4923404b84fa0c5c02f40098006012c03c80090252020c0748b170342059c299936b006e1c2c1a181ba81d30024025834e801301e40258003010203a4041936d01620ba424c80ff1032207c8b188cb0b0a159491b8cbf05a20022074c0790096000c04193ef1296061a03cc04b000601e40948b17157e0d3c2b2858302ce231c32a936a80f3000c040807926da02c424c89a280f3012c001808301d232fc5c7830b00f103a62b28583118e45cc462916b0006020c0258132810704a41a9827d062e070a02fc11f0385012e0018129009621fc02f836301064db40b3897726d609f4385838110ba21d458391630a6614ec41d8037164a0d0c5a840838096017c1b1887f0006130c58e87e528de0e0443a916b02f6034c90b9259087e214422f86bb0c19017e025887f0252000c1b1805f26da059c4bb936b04fa0a9c30a8fb1156a2c1c29f9377039e19ec3f182d1006d017e43f87e50e5d012e1b1804b082e4db2025c5b702520d4c0018533006e496477e855f0aca15846a18173019a14ec04b8d268023252c5f3400380220c5c0b18003059602c402f858101d2012c0c383690a6e1bb4587404b81d2004418b815d02c60d4c001805f24b2012c2c082cb01620bfc1b1815f01061bb42cc415f80220c5c0b1800300be0d8c0748581059602c437684d481d3004418b815d02c60d4c001805f24b2012c2c082cb016203a40e6836902be4fcc9708b0e82bf4b8458c40e980220c5c0ae816306a6000c02f92590096160417f838310ea21f48b588ad0b0651cc25480e9093e181c13a86db09be13fc11e40e98b822cf2025c2cb0466191474a80e9213609d41bb870f0b6a098419d81f700961a8c359405f8022000c2bb81630596057418b82ff016a017c3b3815f0a66069c27c8cb7198215841669436834f069c1c1887510fa458c4568679288e33620afc8c1124a17c43f386df066a0cec300405f816a0b2c18b805f0a6602d4058815f039a07561b481430cf614fc80e41cd95f2036c24c92dc82bf0bfc05a815f034f11c479e415f870621d443e916b115a19e42e08afe80bf0ddc40a89250e4e17c413a84fb06760a0402684650ba644fc12e400380220c5c02f815f26da02c40018533006e090438581a70376346458b81c786e21bb20ddc56503760da40c48b19157e16a441d41bb8d0a33020d3c2ff062e14cc01b82410e160d8c1c1885d10ea21f48b59163115a05f4004c53b001216142b1883b1a5e0bbc6a5417d8b822c1a004c641092e20ec6b58d2f052a0b4a001c2890022057c269805f0fc600241a9816302ba0c5c11a8e6d1dca3e747ec805b000620948c2817d247209041e982a3216a09643b1417d8ece00dc8a181430a1a445c27f81bb20d9057e008805f062e0bfc0af817d0aca15849f78cd712c2356a0bec1a71dfa1664261887f0b3a431c23c844882bf057c008405f8022058c02f817d26da15c4139417d80220d4c0b1817d0abe4fbc3f2817303830d8c20b417d8022057c18b817d034f061c1b485530313126406d9096830f14dc65b417d80220bfc02f815f02fa1fa413a93710d06061c29b864a830f0e0c2248ebb10fa03d4917417d80220bfc02f815f06c615e41bb879906a6058c18b869f0f021cdc3aa875b1dfa135458e887f28de0dfc224848910ea034c432897b06823d3c2f2861908460f4c0b7903482bf0c5c17f807980f2160c46288c722d645cc4c4834f02674b84749831b196e221465f405f8012004418b803700be4db405885330265054e0a1854c826704cc2c185870a7e159433d86408267231446588d122d6207c4028f3d074a2be408bc4991e91017e01b853300be01e69f785b70fc9017e2c188c5118e23448b59173100a3cf41d28cb7197e176c5f3400980220c5c03c8009030e21ac02f80878d6e2e4202fc86b1df900260ae837700be01ec2bc82f126e21f5c28986a11f3e48e4004824080f300440b187e30fd2017c03c936d00f60ed491c824106860134870407b8a6600da03cc0110fc60ddc3f4805f0d3e21ac1a9816302ba0c5c17f8533006e15e492c87810eaa1d6c03c813300f61b9435c89670582148a03dc07b010e133c2b98942810f034c03b8087213d01ee03d86e9022d04ce29b8b86822f0e0c224887d01a622b4133858503ea0ccc2b983b3004901ee0af81cc80f314cc01b87e30fd215e43c0875b0eaa13fc43685250a96155c0b98e950312454c1ed80790dc61734233407990d601ec186807880f7) (ReplayFast.packedGroup 6 0x15042b28ced01b6078409c904d07d64ce2122c00300ee032c09781170182080e9f782e28397072c05a41f39a3233bc2b284ab0b09072e03b80cb000604bc08b80c10343126417189a10b0e4fbc298829519d9030609788c522d603044639173190e4ab468c4117800601dc065812f022e06840e581e78a0607861b880db09323554171890b106e150439b880103c10686a3a8d05052a252467741178196000c03b812f118a45ac060800300ee032c09788cb103e0684095811683cb02c47a441a180ee34142b08003019604bc643834b118e21841ad8ea90e16062419187931721045e16580b1022d066e0c8813386220792097cae9163204bc58b85650266243c48c88ad04ce1612099cb170aca0114a1d82950e162c2c1208265016904be0979475161e0a5458581a1114504be1ad8ea90e160dc446288c722d6458c430870314264d0c94e90051076034c09c87370d0602d457c807d10a2402c1b981bd154e13a414e84f1019a043416e92a6819701dc065812f0266345435a8d16826701dc097819b019504be3f380cb00ee491c099812f055a09fc0e5c0b5033b126473e412f895e46042c383bf1cfa04ba099c0cb00ee23148b58133019601dc3f392470c7212bc8c088cb11ea3efc5c8419b92aa460468c41338182345a097c27f0169032e03b8b151632017c3f39247259a1c2c8208927115a51d4587812b040609fc16580b508c2119403187ab15f22c2c090838d0b9d01de065813300ee04bc0f9819b052a072c08d819c833701dc1b1819b116e079a0cdc0cb026601dc09781f306c6000c45080b512662f84299863a825f01dc097819a833b2524131419b916e066a097c0cb026601dc097819d052a4ee40e5c00312922f5a0cec0cb026601dc1b180030fce491c13f80b524ee0d14379820d17c1066e1b181e6825f07cc03bc1330196000c55d8077159e06744528acd06b6228447480b512422b2a03bc0cb00062aec3628133025615d41228acd0f2e0d6c16580c705aa066c8ce830f016a2af443a90c7095a131c2818607024245ac341826f025e01dc37b81cb1f562ae2122c0cb033a04cc2b285850a8e2b2c14a82448267032c09981f32772000ca3a8bda83e71f3446241e780062f8c1c0413381962b141b18133098651ca0cec3630267000c3628f648197241c06585750006079c09581330af222842318241095a131c91c817323f60cb40f987da8267079c06580b508a2067405a81238a66161c244813306b61a6c22c85b902460ea41c684230b9e1872099c133052a0cda0f3c0cb00061144153829f03ce122c452947515d9079e14f8b1d0af21e641b1857506b6140c474947515da2ce41879327089221d443b887b01a645ac429886111ea3eac24b838515b6150c42881e709aa1d7c96993ab057622ba14fc58328e60a7a153d217016a160c33c829f8b0e1f941ad88e90af9046e1ad88e88197000c08d89b50aca0aa4065812b095a11441c4829e819715941b180cb121e246448d88ad100a161413382a6819715943cf838901950aa605a8451033b14cc443411b920e0d8c1a3819d023613bc09584ad08a20a7c2638607269247e428d851d068e066c1b191630f821a0c8b5817b01a6099c23a85870a762b5c8058afa853f0bac4518b26823702d408d819c84070d6c923865d02e9046e1b1834702360a7c277916b22c6099c1018586853f39f414f8491052a2c9a0cec4510bd221d4001916305522cec59e8aed009e099c820819d16722c74259944d15590aa6a39927104ce1662153d32715ed0a9619c8678853f125c5a7427f825648e423282ca84e731fc0ea8c6e828f0dc41b68c448097340c0258bf68243051c090421d861e0872133d16b22c61f7a132c7910a6211f2131c8a5180908460718141042109761a2811a84270c3c1094257a2d6458c101c82714250806180815283cf0c3c1a2827905be079c12a86830d7a1afc10182010ef649d212ac3770fee099c39b81af05ad092e1ba82fc80bf2afc02f8b16848b12445604229893208a211ecc5f1a0a0aa46ac422d990a255c4618bd483c325b424141cf9a323434296839083770d1c3d84133892e2d32098c64d094619fc2bf40af9a32018c65f407b839e32da001c289000600f429980af051201ec0988003007a009c11e85650ac60d4c9b680b1026606ec18b9227031e091c58b9237120612ac2578ced052a34520ddc50103c20d1c0ea93a1160d04ce5668bff18164e8448184ab095e466414a8c2081d320c49b740af80f6249431c82891306000c01e802726da02c405785630a6603a2057c07b26da02c449286390512000c01e8027015e25bc0ea898315f232d448193c3095632ca057c07b26da02c41448003007a009c0ea8983157a2fac48193c30c0a02ba074c36d1ebe160c80e88c70286214c57c8265157901ee0748289000600f42808027026601ec0dd413382664fbc42387e483770a240018027007a08b418b827d01d2160c7af88d1069e201441e85f30e16225c56640e98512000c01e8501004e06ec0749217108e4e720ddc3550512000c01e8027045a0c5c11e8561037604a416592270162063c1238b0f048a240c25784331a01091e2f9930d101d09165878d050487036416d41bb847a1584001802706da06ea11ec003055e009a116c22d0ac208f40ea8aff108e))))) (q (q (q (ReplayFast.packedGroup 6 0x2bac2998626819730b49d08afc807f00fc05a40c18ff234fa01fc005007e350c0e6403f816a00fc2b183470182106c296921727420bda060c03f06b6028c00280030cc2158c0608107242d03062b1841a807f0d8c0518347000a000c0608965191e00fc4c340c1800a0d8c1a380030a6603047d893fd27424fda060c53306b615dc20d8561191a07541878cc9099634d432993f6817714b464e40a3920e001400180b508a2028c03b80b385aa2baa051cb3300ef158ca22405f8a66261a01fc5371a6100160018077018200145ea803f17fe0d3402f80b5014602e41ea8bf68147001403b803f17fe000c5ea81db1122231a02fc00500ee00fc5ff8003112a2f5201fc0c1000a01dc08d8bfd157e00fc4508bf70ac251d4462889f0a0615e425780a3002100fe03b8005157e030408d8bfd095e02d473e88cb103e02ec0028077157e030408d8bfd095e02d473e88c702da14cc0018bd517ee1584260871709ca00d608682cb01622afc5fe84af11b9001606080770006001401a811b007e02e41018003018200d401f80b9023601dc1a7403f818200d408d800500ee02d401f829503422c5c58585650a62160a01fc0b50cf2046c9f782e3161d00d6060879900ee15d401a8579007e017c059812b095a131c52785b909ee10bc06d83db030102ce03b803f00be0014101403f80ee001401a80c11142140c01f8003009e15e424c92710b0a0ab463e85431d5a30ec0598cb71f5e14643af86a325a606c413a81b5236e2e1a059c34b06d209e41828e931e5a20cc05888610fea0b2c0ff91ec807f51d4587403580ee001405a8035033a017a01ac005016a030403b819d0f3e19e40918b0e800b030403b8003118a231c8b59173000a046c01a803f016602e62bc811b0f32090491c8a4f076e47ec21887b281674dbc00193ef020650ec7498c43042a32fa01fcae9162e01141a5856506b900d605a88c522d6000c03b80c1118e45cc002811b006a4dbc35888cb109a22c444f87bd007e0a5417480b3112a287c67680db0b5e0f0c9b18141027a1514215842d0a1e1d1439d819302662e3a059c003139a321490d8c7901b615943d487a707861be49b1864f0c861c342a2850f0e8a23544758694807f01dc0608005023602d400188c522d6231c8b9803526de15d435888b10f7a4fbc0818681273a50ec10880db093235546428a1f1886340c0bb8673064e1a7c26086dd259204f40888425085610b43f887eb11d6220c01f8ced227a0f0c34a87450a1d00fe21b83d9096600fc1fe80c2806b2ba444a8b16800b23140608077000a00d4059889f22d6126406d8e9302ee04e40d38579042d02ce01a8005018201dc00185030af2231444f916b093202cc06d8e93042e32f2059c4990a0622842bc88c5113e01a4051c0db042d01a6462916b00d2028c7498cb68147158429b87170696232c47a881f118e05b443088c522d6036c6aa8e930fc23cd40bb832313ca02c405980b905960434272829d05360414103831d12a501a67498c6e806b01dc06088c522d6231c8b98b15006a2c5c00288a1161e000c027893d15d215e403e804b15f2146435187c9154e09d48db404b892e1c5c29b8561069623243ff88c710c223148b588ad06d20c1407b806902f647743c3813f0276038439b87470fee064c34181ed0c7e10ac315400580ee02d405180051196207c462916b0006036c0bb8141027a012c09580cb1906225468a40cb89a6255450f87e1016602e43f58825022a1fa42998f9c809702d403b80a3000a23148b580db02ee04f40a08d55064e232c00193ef00964b2421680cb1906045e1528d14819702d403b804b0a5a126447a881f0006255450f87e101721fac44187e902061a0436e9133237a12ec1ec83a2800b028c465881f0932001409581e5059502ee095812f0595001603b80a3093202d400188cb103e231c0b680051906340406d8561094204348c182ca800b01dc06080a3273a126405a835b0006013c46588f5103e15d421b80050196045c46487ff119623d440f88c5113e15042b08a0501b61f8479a85af090602cc05c813d0a1a254c18880ba822f045c097c0b10fc1045e465884d103e231c0b682cb021a05840b184a1140a1f8479a85af016602e409e895303221844188857b03c5032e1ec860f00a212ec36086bf223a428431c8683070e136c138853d0fed001646588f5103e231c0b689cd18fa1f8479a85af0ac2130405880b30172001409e82cb0fd60434441919509c61c2c38a8fd1131a18e418e40a3816a231c8b98853118a45ac060807700062c5457480351e7a0d2c58b8af9009e0d6c05185330256116409082cb019a02c40658ad503d208240c88aa681970aac0de814b04ea059c8198aa68147231c8b98b15006a2c5c05a816d161e1584250810d059602c42b088c702da128408781110a5a1c5c36e893d162a23243ff88d1086e125c10880cb01461fec08b888d08c200fc06140a381c207ac21680a2822f1fec4468fd1007e191c80f40cb87b2183c25d935107b9030603b80c1157e045c46280cb13422ffa065c0cb016a045c4628077018230040f38abe8197045c46280cb00ee030455f86790d8e2fdc14a8bf2822f01dc0608c0106e2491455f40cb80ee061c060c0770006032c09781170182072c122829503e612641b885850b0e) (q (ReplayFast.packedGroup 6 0x22025c011007e00cc2858bf7000a2fd42b1800317aa2fe4260813f17ce012c5ff857706b62afc078808b09962f1a025c7170ac61e3c9568439129d004601f80330a1600145fa8bfd0946004401ace9500d22afa008c003000a00cc01f8bf717aa142c5fa8bfd0946253c5ff83cf006a15e493888c702da2afc38b8563059604340aa84e5097e149c3af8010806b00cc01f800517ea2fdc0018bd50a162ff4251894f17fe1c5c5fc80350ce500ce019804b00b2158c06b80bd094a1614463889b0a66027206bc005007e00cc0258059025614cc05a9239072e035c0998b1681af158c16580b103f221c202cc04b006604ac01f8005000631ec299853b016a339491c83b100b233dc06b923719f24ab448c81f9245d035e58682cb11a602c40e38cfa80b3131c586857112aa33e416580d101520a448c08cfa8097012c08880588187064413a8ff280d312e484d85de80b3012c2b18033025615c401f8583118a231c8b59163113645cc352835b059602c402c8b1500d2027605a8087a4720e5c45f406983aa511c04e40598ac6160c463889b020d012e019803f000a000c58681810096016405a88d307a233ea02cc1d5196a111c67d81f91221012e00280330256000c01f8181059602c458680fd10bd00ce01f800500064ffc025939d1e0e0f642b68537161e31f425280f10d5616140848779118e232c429881f11ea00cc1e68691024500ce25280bd0c9a1204019404b807e000c034804b069e040c05e84a5128e161c64288c710a62184061404b80b201a401f800527fe000c02788f30096160c463889b01ee02f404380d70245021e0348003007e00149ff8059009e23cc02580f7017a160c463889b10c2214c06b810f0e2e1ff4043410f8d6e321a07bc583118a45ac5748b0f01ee2c64348807c81ef160c463816d021e24f4462916b06e241d45098703266e1cfc03087390d1a03840c9839b200d012e001805900d200fc00283cf0222012a019c0f701fe03ec0ca80328223129405e885e821f1c5c262810f24d9041e326844e80974ffc2c188c711362ba45878b150c9a012c058844e80971c5c49e8583118e05b4462916b0af20b2c086815509ca12fc293807d0ebe012c57c405980d200fc00293ff0006160c463885310c245cc4618059069e040c11680bd01871ff45c74059807e00149ff8583118e226c4308853118a458c8b580b500d2000c2bb835b00b23cf4a23809d017a035c0618d0481af1f7492386392019030e64387170ffa2e4204ecaf91632132c03e40598006001401f8069009e01641ec93ff0b06232c47a881f118e226c04e8b0f1a0202f4252864d0262113430580ff01f600ce06b8032813b000c01f800527fe01a4027805907b2160c463816d113602d4260809d01860d2c38b84a10dba044408781070e0e10ec3b94107894a02f42c188cb103e231c429864d0262083c07f80fb2662060c06b87a08187320c0988b68813b02d40018ae9162a1c5c326810720190166479835b0aee4ffc2c188c702da23148b1916b016a3cf402c9447018602745878cb71a0a03c40a040c3961632cc67780f1099630da04ec13b0732321c3ee910680b323cc9ff8583119623d42dd84bd1ca643f402c8ce71a0219346b340598186160c465881f118e05b42608399245a2c2c63c8429087a12840c880ff01f6043c02c4069807e00149ff8003161a06047af8c39030e0274002803f000606040c38b0d19e251d4463816d1196207c9ff8c7b0e2e33dc1e78579033a02c4165810d02aa139425f85270ebe01a20ceccf70fc22c3204ec6910139061e67894751196207c463816d118a458c9ff8b0d1ebe30e41ad80030aee31ec05a87210942511c65a810d19f60b2c26580b10fc233da0c0d23718f611cc67c4141899630ea09fc717060a145209dc71725e904ce0fc8946822f045c680412f82c60b2a091c6b71a09041e05880bd05962c3c086852d0dba110433940f789460a4c9a3409d8d6e33ea01fc0f7007e097449c403f8ac600fc04e40f786c600fc0028003158624cc5ec40c184ae13ba04ec0031dfa2aea01fc03f0bd221f4456893880f30a5c19181ba807f00fc04e82410e16001403c836310ba0d8c1648b30813b000c0028079068e350c04e841b0a6e0302065c363043903064528d36813b32541ea8c8c80f300fc1a38005000615dc027836300f2134c0958241098e48e4165871d009a02c4068913f00ea027405480a705220304065830f264e21d48b5817b01ee431c3038683078e055c0c5863681ef036c59940cb8fce017425c8f751f36030c0bf828f00760fec2a640c186c61bb45754079807e001400180c100f2032c9dc93f68197000c1b183470836032c4cd857911661f7492392cd0cc60e0439883db10ea1bfc8b582e481970d8c1a385370d5e355459440c1868e0014060918f27ed030620d8107074d01e61a38c8d0ac2261201fc03f0ac6070a01fc005000600fc03c80c081472cc49d08c5280f300fc002800300f222941b181f725c22cc203cc347192a15942c7403f807e028c1a38005000602d403c8363070221d48b58f3d01ee111c0654079807e001409580b506b6000c027857101460d1c1b181230fba132c2a48079265e16842fa823906320e040eb887d09521d3a091c003000a02d407bc0f7020b0174a2540f79926) (ReplayFast.packedGroup 6 0x1a7c075866703de09a40a0865b1fc2179c49586030566110a01ac0090006487c01a845b00fa0d8400480030b8614cc2f180090006170c01a845b00fa0d842cf80090006170c01a845b00aa012c00480570b5a000a02ac00900ae10cc02a8b3080fb0024001921f0156159403e803508b6002400185c30a663d7c0ea8af8815700d422d80090006170c02b85ad03b901f601a845b0012000c02b8433032a07e42c288c522d60f5c03e400982460024002805704d21a7c69980d30156170c4988357033a47cc6a1853316a5048e004800500ae09a434f8d3301a607bc84e80ab0b86005c01a8195190a09cc299944525a2231c18d917307aa1ea463e86390242047e1ab895f2345002600280ab006a116c08f817d006a048c00b800882fb00d422d80ab272a2bd2004c45d06c24e7c0044123928a4e7c64a411f800a00d4574819502070db40c440ab8b5a015e055800302061e6402b837711c6047c2e186a70246487c0e34123918a45ac79e41038246040c3cc80570156000c1bb88e3023e170c00b921f00ba05f49a394450b0e15940fb417d918a45ac295817c824702ac00181030f32015c1bb88e3023e000c2e1921f00ba39f400185c3118a45ac79e88d1100a23148b580030b86048c2e081e482470e9477e8aa4823f0d4418b8705023e09f49138591033d040e055800300ae1e64476921f0b86040c2b181d51969040ea2288c5118e45ac44f8f3d15f2068465a40ab806a02ac5798123195a159477e81028157001400b8123020600d41b180ab08ba08a4295800995ea002497040ab82060d8c01a81830aca0d24a3b80ab15d5060e0818363024600d457a8c950ac60622091c057030e040c01a812319260fb4579412386b6060c8f980b102060d8c376803515d6158c09193468307069c05a8103006a060ca22812391a2201401a8efd074a2a8a081c035024632142b28c8315d212bc4aa858517aa231c8b98189063651dc3d38c7b08ba040a091c0351906015c0918187933a0012091c03515d2069c63d8c7f0ac64d1c46288c7113e068202bc03508b6015c00285c303ae078c90f81230a66061a091c12315e9078e00285c3002e078ca2285630aca4ddc0fb863b1a8d078e22d88c511a245ac402936f1f520e0c1898ab483af00140eb8057006a116c0f1856103c2257422e8c9a83c7170c01a845b00ae0d84299827a83af015c01a80050b86075c2b181e3192618944c181d50d4d078e22d800506b2170c1b081e303ca4dbc257836e83cb158c9fb898303aa2bf20f1c56315d6060c06c84af278e076e05891f283af00d422d80050b8620d4a2240578326075c01a845b00ae00140ee921f0aca076c574405780ae00d422d936f22d6231433c81e1038631f20f0d21f000507760ca8b1703b714cc7af41d7806a116c00285c30c6639f4462916b26de01f20e6c561039719e4260852d0d1104161bb87990ebe19bc28c40a3855606f480588cf049500d60518035023624b40024035800a028c2bb88e5006a069c08280b4838f017473e40fd8a660c3c1a293f706c613f201ac0050396028c01a81c7034e02d42bb88e501fa39f446388c5113e07548b5936f03ae1f3c299835b03b6073465a41dba3e602c41d081ef06ee048408c895f060e06f41b3855483af30e40e6c5630341072e00280350146071c2bb88e5034e02d49ff9445118a227c46381cb034233da0e5c1a7016a4ffca2288c5113e231c0e58717034233c20e5d44511921ffc462889f118e14cc47381a11709071e0d380b50a6615dc58680050ac62394a228b1511921ffc0e38b0f0e2e239c55341c78ac6511446487ff118e226c2bb800511ca2c54299835b23e602c48068639154e1eec38588e6806b028c08d8057038600144ce80170b864d149ce810d0932161c01a88c5277630ea0e1c45d0009015e58a800508ba267400b939d00ae2b520dac3630ac6017a0d3c0170009028e0028017016a2254051419d83de0ddc34f82691fc1028e002819d002e02d418785330146069c2b181b50b6e2cc20dac9311ac21fa487141a7802e084c05a40a3868a084c2b181a708ba028a0d3c56118ba4e843f2419d802e02d40ca9445118e05b4462889f162e067467c81a181b606242d78427045e0c9c2848812833b4d1422e810d0942340a0cad23708ba4fba0c9c5c30009061e9b78f5f22d61594462863b1959060e2b18561191901966da8064830312e421141779d261704660414781b603ec2298176828309a48d7413f917a4aac01240c181821cba09dc36100bd04ce3e2852681e30d6433587dd0b7e03c2098c3df1d69048e2998614823f0c5c08f41118a5a1b72087c56b0a21042619d878281ef0d5c2e340f18fba152206bc363028d032622d8c26817707f4002403d851200f204ec0c903e1022e3cb85bc810f15c41d640698ad208c2010c79b004101661828279051a3a4a025c1d5160d00fe18890ae806b15846f284a08067064418890028023511c57b40098176328a002c003000a00fc0198bf517aa158c0048abf094a1614463889b22e64ab45ff803517f214cc008403582560b2c0588086802300240958033007e000c5ea800517ea2afc25285630b0a231c8b992ad17fe0b2c04581dd088e00d2004c03f006600145fa856300062f545fb850b0022012c55f84a501e2253c5e38bff0d22))) (q (ReplayFast.packedGroup 6 0x265c00488031ad60a946ac404b801234140e78c86806b064c0028011006a158c2b085650096018c02a8cc919a232d402e940b05aa31ca02ec1930096018c01a85630e22244202ac011009600d4001800503de0dcc2a7805500ba09a47ae88750749017601a804b0aca158c0c9805d041a351a02ec0350096153c1b885630326027c02e805708f64604649405790ea21f412b88d880ab000c0028011009600d42b18357032a4ffc8f987cf018a00f44ac404b806a158c00283570012244c8f981c119f500d60c98083006900f60f783730232063401b40359dfa00d201bc26903de0dcc08c8141037e16cc102822a806b064c00481890932036c17183271bfa231401a842719f500d644f886f0a12120a008c035006e064c01e801103864ddc041401180121f8c0c980050a661f942c188c51cda004201ec003000a07bc1ab819300122bdc5a88b19009604a444b833d000e3eb201bc035032600dc1b8803d03864ddc3ec403d8fca1f6201bc055007900d601a835b0f2e000c0048005032607bc4ce804b0022231401b863d00ee2baa01bc53327ee160a008c003001245ac8b1803711da0042025c00300122bdc34b81d5161100d60c9803500aa0a241ad8577000600140e1804b00ad01561448009163201540c94035806a0a241ad85770006012c002403580121f9c02f80350325017e00487e7248e2c6400281930cea03f202bc2d5162a2c34251891080ab070c1a281b500a9012e33589630cd901161348f00807b002459e8b190ac20d140654035a59a0a249728009006a19e4462916b22c6001400181ef01ee0dcc01bc08f26e9009e1b288028007009c01b8193000a009c001845d007a4dbc41c8927288e25140048d4b273e33ea01ec35706da4ddc3ec800916a22c6402b889703aa1c2ca2a8b088007009c001803788b6002400281c30b86035c01b803d05aa002406b803d18721294488403d88b6002462a8c450ac60d1402f403795ca0b5456a4003806e0b8401b936f22d621d44a280270006002400281c32816325c1368cfa806f009c0018037001200140e185c3281600f42b18055161900f600285c306da1f6201bc0270006002400281c30b86502c5998b1915ee158c1a2813a804f009c01b8045007a211435b4045804e00dc9b7916b118a002400285c30cf203949cf83ca807b002401e845b18da317c1528192807b4dbc8b588c510ea002400285c30cf234147d480e4806f00140138037007a170c0e2804a807b002459e8b51000a00242e1921f054a2bda01bc1a7006e00f4022804b88b62b6c1528ae2808b069c01b83710fca01145878b3b06920302022c00506ae069c01b806306e21e443f28679098214b4463922d25a24074a21907502da45cc050862900c204f43a8874b008a04a403e8615166225a40258b0680fb2c3457c893d0097089c3a640458fca011430a872f068a2bd201ec1a7006e1f940048b3d15ca2d4400282a50cf214b41b6835715ee231c80e812922e6050c584874d0d262c62013c027000619a40f0898d0e16001400480d70b86005c9a2810d039a00d401e824308b60b5461d403d8012353c970403595da2cf416a8b0e804f069c05a857700060024002866d01ae1c2c013803504864ff43ec40358012035c9fb87d8804f069c00489131a9e160c4688805004e3d7c05540278012244c0d38d4f0b06234440280b501ae407409e92d1167a2ccc58c897115ca04440e5826d01be0e7400a88250225000e0258027007a0db401a807d26de25148b58839118a249c33c9005000600246a4935d1ab101f601a804b004e00f4001807d01664d7459c40b380122d3c1b6868680fb00f40048b4f004e0db425b8b2e806b012c0138035240e039c0798561017601f201ac027007a000c059803500c60f149508927115a4d7400180cf26ee5112067c98310822bf201ac0b3007a000c00480cf16a24d740048b3328ee0d2401a40cf800600244c1884116122ccc2ee8143126902ce01e802701660f149508927115a19e459480cf1676151c58740b3804e00f40048b3d0cf2234440280b3019e2d447d48b18819f000c00488108167002401e852d166602cc5a8810f006902ce004803d0ac2009c1b6852d203a050c584809f84fa0c5c0018351001204a42bb883d244e219c3ae404b8096027c06780b301d603ec0e18c5a81f7158435b40eb8166460404f40b3819e0024025809f18d602cc0e18c5e8167158405940cf813e0b8404f804b0012033c081856103863562067c09f0096039c2b080bb8386002411e409f8096027c57080bb0ac2070c56d40bb801217b204fc1c5009600245a78009000a0de42b0845d1679012e025809f0176033c8c08c50819f069c05a8563010502ee0048c5518d6158c059c45b0012035c4018c448157116c004826d1889027e0d3800926de251406c8833107245cc49380ab0f3e1594079803707ae35246498a5112164a741a680bb0e961d4434787a70f521c6445d809e815703644a2807d240e242c3a08d3c80fb4dbc41b881f01b225140048d4b1a92039c2578005122603ec1ac81da80af159400488950fb22bda025c1a70046002406b803500aa158c3ec804b15c901560598b328097069c0118009288a1f644688af7100a033a01ac00916322c5458683c515a90026004800306a2015c3cc803506ee) (q (ReplayFast.packedGroup 6 0x3e001800f11c22d2a01bc00d00921c4c01b808380061e7c3f48019061e1c4c5a3836322c22b246b0845d247900de001879f0fd200645a38b2d0c9212e4246858c801b000c024834d0f3e1c4c04a800d1a2600dc67a88e10ad233fc14a8ceb0a6a0f0c26440378ad61ed2006c083000601243cf80950e262c4c280800f17f62e2c1888191001a00dc67a809d00060a5467583c30a6a184c0cd8089092a100c439884e813b000c67f86810a5e408201bc34d0ad619446338329089500360018bfb202a068c94388fd09da18d439a800d006e33d411b84b30fe6059467540378ca202f478a400f80121a7c1ab81ef0eae09a401b819d0506427408f800f1fb624aa04ac7e9004d012e23b80188093012416a800300962c4a00dc577259a491c97281250035012e3a080f88093000c024804b012a344c9d48c1e812b02549dc8082812b000c04a8d112752307204ac04f2772000c004835b0aee132c6878bfb0696025467f91f301624f543f083251036214c9af8208812b0024297800317f60d6c2bb84cb01862e2a025c00300924efc004835703de012c6b48045a512254433580448097012c00180090eae47dc13b93b900064adc65d408380060fa465d404b8006012c9dc8d1080970024078899d09724ee400180f10eae0a0c1ab837703de046467a8d0f094e036c02591f30f9e02c44af8307037a46bc5c58223062218443f08147131a207438587ff0a0d012e001850119fe1c5c297800319fe23cc1ab837703de046467a912121fa3dbc9728221073240441c3841919d501260018b4916262d2c025804907d22c0a024c00315920d14187835b0aee0d8c00484cb168e0ef443b887910a61ffc0248b3723e604842a684490272034c04180cd08b2028a041c00301622d1c5648b2d0c9a0254558404980061c5c29780488097000c589834500960804581404b80062c4c004835b07420c3c1b18771050a012c8f987cf12be0c1c0de84d10aa9012e00180f1168e2cdc38b852f009611ec558404b800621e43ff804991ce2ac200bc0030bf500260018009002e03240338ade806b000c5898083166d005e004801700060db403d803500fa2d2c8028929100a0e94558403580062bc41218caa802f002400b80350006012c024808f80ee019c040c003069201fe581830902a5012e03d804b00c601f6001806680c7000c0948b4916062cdc16583090e921e342f8404b80062bc463a91f70e920b640254035800600d400b800900c601241a98129062e489c0c7807700ce000c1a98ac9166e023c8f94077800618b2024c00300923202031c0350f3e0dd4004807b009224ec18b813700fd0126001834927422bc201ac0170012020403d8035243e012201ac00306c20d5c6548c990b5a11748f980b100c5005e004801700ee000c578803518e9005e00b8009010201f403d4081801201ec040800302520c5c1a99227031e17ec03382cb1592023e05882468103000c5ef884715e1005e004801701020192041c0030fde2c0a040c0030f3e134c1ba807f00fa320203fc357025209f418b874d123a0bd48e2937f035901f61b0806880f7000c58980671901005e004801700cb019403bc00300ce029458140658006029463a40178006134c004801700ca487c5788ca9274216b418f88f9194d005e0018d11190216b490f801680cb000c02480650b5a32a2032c003098201245788ca71952324429780d927424dbc2b38321106620dc0b68813103e10f49994049800601242fd406380062bc46538c9101b24f22030d14d166d006e7e0818a8013006c004836300c20d341f340618006006c0048363069a2b7c187930a80bb0c3c1f040098006006c61f8b13001201745fd806119fe000c38981e918ce33d414a8ceb26de20dc426819b171501860018b130e2630fc5fd81e918ce33d42ba836d233e14bc2b484c103d21c4c1a6878f10a605b410592bb0e6646542708639051610941cb93bd04110176001801b187e2c4c02e8cff08ba017e67a936f0ad63e8a02ec003187e2c4c8cf80030a5e15a4260871302da45cc399919509c21c6c086843b268a33d2004c003187e000c02a801b00ba343c00480dd17f500261ab845d23e602c4004405d80360154001805799fe03a48a6405580062c4a025c36126124dba00dc01b0096000c1a2918f15bd012e00d8361068a4e4a00dc00300362c4c1218c3e8037000c68880030036344c001811b162630fc687836d01b24dbc41b881f10b2200407684e727aa126c3458f3517f602c4243823f01024d1404e84e9078206bc0aa807e806b0364205402780060064589401b800600446884017800603b467a8b13187e33fc68784b901b6123c21384c10ace01943c44011800633d45898c3f0aa23eac68788370022207c10c8bfa8023000c2d68d128013000c67a8d0f187e129c481400582520c5c91380070d2d000e00180050326004401a8d610386487c9a28931133a0434093811d002e0dc4004801b0ac215940778c9d095e0d1402b83808037064c0e18003000a487c498899d268a043400b8063023a049c6b0801b0d4e151c0138c768037006c07d8c9b125e355a004c19300c6001400481950096006c637807b054a02ba025c1171905006e1b88005000612bca2f90970e6e034c0a5801a802f001400b81930012012c1b181350012) (ReplayFast.packedGroup 6 0xea48e8809080cb00ac0ad8161007e1f7402e82cb0162002400280b500ca1ba436f84df25ae1c2c04590e925a64f9c041408b82c20b2c04b870b000a02d402e80b1001205440668083801e02061c188771cfe01fe001886110a62bc4564825f1561003e001800f1625019600283d900c3000c83f908120f23e2444084dd237d00fe02e82cb0012013c1ad8577000a02d43f38579007a10242928f9f099a024201ec003001209d400280b5247241fc7f6908120f23e243d2861109ba2eba015c0030012013c1ad8577000a02d4015812b098e47cc91c8169009a053c28188bd23ee01d4054829127c61f9c28e851f08421ba401bcfed1d62420484481df006d00ae02e8009009e0d6c2bb8005016a00fc47980510a060f641d5816902d600ac33484b31d52241423680b7043500ae3f3803d04e200aa01ec21f08ae133401e402ba0fe42043bd802a807f018403287dd007e1ba403f8058807f01840328009009e0d6c2bb8057007e1b2403fc3ef07be43741fc90c8807f000c0048061009e015c0b28065000a02d497287ad007e01ec0b4816b00fe0f7c0988eff16b101fe36882c30bed01ee0a68816807f000c01f928302d608948168b5880cb00240278275000600b402b90dd1d8a0fdc865406180120d6c2bb8005016a0f64211841f07920f1c03087dd0d921b44374870b00ca01ec0a781551f160b2c942826080f70024027816902d600aa033c003265900ae94b8fed1d6242040158efa80cb000c242801d044a018e73f8ab080c3001405a87e7097215e42818169024e05ac08e8025086247043d681b080bf017402f403f80ba09ac01f8eb12852015a02fc26b210d0176001849319020c445c54059800633ac59086311a59015e0018ceb1806322c8778b9880971b5c1c3898d25ca1882024cd53210d011600183630d8a2b7c985800315e20c3c589403f800642047fa8f8f09260a3c640403d8af204ca01dc539175d00de0018bbf0e862dea01ac0030b460bcc5cc401f9cfe000c61f87c31a2500460018af100c22d22007c00319ea06a4689400b80062bc458985931695002600280b50012002c00787e3002200d44988269003e0d5c34090db23e648e403a80c523f6175c9d59215027d007e120804a8023000c005800915e22c4c5a480111262107459640118006002c5a48af116260d8c04183e31659003e005800906ae001405a83a10af21b340088035001d0046134869f0f024ec4699400f80062d245788713000a02d43668b031626020c01f8b2c8017002c00780108017000c0088009133a0d5c5788345061e002c4a88b4b0e1600540b88677031e176406287cb007a2c0a00ac003169620245a3400b80062bc41878b2d000a02d42d68579168e12e4246800b259a263412086710cbe2cdc1ed87170fee435c183812f099a0314045400b80060d5c1d082770b5a2d1c578895b0aee07bc00280b50e1615e41b1830f068a09b42a6887510ee45ac430817b05320a5c06980e301c2040401d8015001620949108115028a159c0bc838b04a90046001800903de0d5c589804500062c4c00480db133a33d42478c81000a02d42d684b90022000c2bc8577131a0904338865f19fe0f6c38b87f71ee60c1c05684cd0521004600185ad1a1e036c67a848f0aee00441ab87ad003e47cc41480b12235007e001835707421c042d68d0f0af215dc3cb81990e62007c1c382871716042428c861104a63dc200bc701027d003600280b501da005a004c009001a00dc22e800f000630fc64080571a2100de004800d006e003c024404b800604b2024c003187e32046888cf51a260d34389856b204e270a01bc00d0012001405a80ed006e005e1b18003006a01248fb88f7002d01260018faf0a3220a43698d530d0221540648c6500ba316201bc003187e320402f8d10802f000c0648c4f186231942b58822801b002400280b5001a358422e934520120664972810d01da005c007801d80061dfc61f401780061c2c2d687af0d5247dc00b800311ee0324618834500b1005e0018c3f1a1e036c7b040118006012a006c009001a003e2e0916b10ea000c1d2826d16e100360018c3f0efe1ef4008400980062c4c578830f068a2b7c1b0930a800b000c0068067000600340078017000a2c4c00e836304fa0c5c8098ab10f162cda002c003001e00341a9800903de00140478016806b000c195401d80060204589400f801a04a4144879f0f2e0b2c03d800f059e000c006879f00fa1e5c0078ac9068e01fa007c00d00fa0a2400488ed00ca018a006c00d0006320457884931cfd0036001800d009200dc00791f7003a025401a4079869a11bc1be4035800600d458182950e92050c590853504b50076024871300060124006800f23ee027400e8003069a0d8c04f807906fa11bc666409f80062fc43a49366803b000c00791f7006e0034024834d001214041b1809f003a44b41bf409f86ae0d343ab8277033a24ac4c8818f0c720a5c8d99030813b000c5968b030e2600fe2b588da801f01243898037001e0034024803f012b0c3c45b8794807f000c558800300120d8c1878931159206ec1f08879166e1ffc14a8b210a6a00fa007c00f001a0c3c73f800c80f3194405e81971185003e0018037001a01241a68b2d0e2615ac3d389151236218c402800f15922ac4187819100f1)))) (q (q (ReplayFast.packedGroup 6 0x24027816702ba0c6401685190ebe007c351852925a600aa018c3ef07be00c43be83f3220500c61ff940c8057205c0d88e9480370004097800b131a0a843ee816702ba001405a801b00433544211400b80061f74000812f0012013c1ad912902ce05740b18005016a4b9400580510bd60c6413a802d0a321d7c29480bf003e041419d897c803f000c13a85ab010a1db45cc400b800a02d4005801b870e1752005c0b725ca001405a85790aee002c0b7841f08461bdc22a84b880170d6c2bb8005016a4b4c9d58fc10216024406681808003017400d800102b6002c00280b50042090491c85d723f61cb429485a10725004e00f80128043000c015401b80ba002c3f187e90002001405a8021003615c42638043017201d200dc00300161fa43408d530036000c000800b0d02354c86f8021000a02d43f1800921ca41943ad875f27be23f4823900103a600ec5cc4021800a02d400587e30af200040b0815b001202640d180210053021c924402180061a046a9900100c22f8c97e887510ee45ac8b985c10021000602e8003000a02d4004800b000200a4276900300c22f8c01086810256057a009c5790f321a042b8812b098e48e427585d7002609ba014c00321c600a4015c6810fa100a6873812b010e1dd4879402184821f4200fc5790f321a042b8812b098e48e404383af052a13ac00981b903f605ca00ec003004e00645788ac9168e2d241b187131f890006001800b000a02d489487e90fc6007400086cb0dca007c1208048803f15e4340833f025648e427587db065a09ba000c003003a001405a800b0fc615e43f486b1001200040b4814f003e1a042b884c7247202e4163837b0fa6175c03a878109ae1cb4026826b16b2169c816401f800605a40a782411aa6437c76390e51f3210046758c8b1a4634ac66184d911b50006001816b02561a046a98f0921be3b1c87284010001007600587e30fd2002400280b507b200740a6814f003e182436b86e30d961b9430b802900de1dbc8158eb120fa4214076803103a2376c7a2401f80060014004800b0fd21f8c00e8155016a15e400f82411aa6437c76390e500be3e6411a878120b20564823401f8006001405a814902aa053c0a6800b0fc615e43f4912900121a0431a824f098e48e404383b109d604fc3e98fe50f0203b405484d7080a09ac11d8ab0803b000c1ec86b102d205ac09586811aa63c24763800121ca006e3729086800300040ef85892001000600082fb11be41943e290ed0bc200e477a9001202a4332005c05d00164b3492385d1000a02d400d815b02c20b2c00e803f0b1648e200ec01b02c20b2c058800b259a491c2e8870b0012013c00280b5003a145c0108082803b000c00c802b04ea2bc45648b47236e2ac200dc00b003a006c0198155003e4b3400280b5248e0b2c2c5923925ca00cc0a4814f049e0534004804f06b61e5c01b86e1006a09648fa40378012013c00280b500ae01ec2064033a48e195c28b92cd0ba20024027835b0aee001405a81690256229c97280530a5247e425a86210069006e005801d0036007e36d908a8037002c923801d0cae145c1ad8005016a006c3708905084605d4479401b800a02d4005801d003e05541658021029e002402785770f2e006c263856f117a02a42ae851f006d006e00280b50016007400f81550596145c479841f0a3a006a010c57911a6006a00fc00b248e007432b8517259a1744004804f06b615dc00280b502d2049c09584f325ca1cc4211841f00a61c043708093079204fc0dc801f03ea00841b98036803f072417c8036803b002c00180190012013c5788ac900662ac2005c05d00160e1c00280b5003e1f7436b898d003a056c01e803f247223ec3b58528807f4b9439886fd007d00f630b840f082a14a491c90e90eb21cc200ec00b003e1b5c4c6838706b6001405a801d007a014445391f302d2013428183ba807b0074005801f000a02d491c804a803b002c00f86d7131a1b9436586e30fba002400280b50c2e007401e8407008205340a7815500521ddc165404182d214a409580b702dd00f6004801f00161b8c37283d90dae1ac402780031fda3ac483e908320f201840188e7f09610076758907d003a03b402280f51e89007e0048275000a02d43f385790016188c00f8407070e202c2ea8fe50a0623ca00fc005016a1f9c2bc800b070e007c1bb93ec803f001405a800b070e00ac91c801f20f100ae0ad85d4803f0e1c00f81550ba9007e0018e0120fe05a47c48139029e13746698c9919fe01cc62c400b80ba002c0158161059602c40208009009e001405a803d0fba007c02882410e461c2c4248059013601c41f2808100c3000c5fd935f1901011e00e838310ea45ac2e08044803f00f43ee800b00560584165815b0082002400280b52472007c36986e90dbe137c86792e501364e6c1358e9500e2155429e8591008d00fe7988528807b002c0158041000a02d43f3803d00a2228403a403d80560584004804f00790096a0e80d1014e11a200fd07f210241e41fa8060801700ac0b082cb0162056c020835b0aee002400280b5012e017401f87dd00ca102420985290e6e009406388f304821c8c38e870b0f5a002c37781ab04d6055c00784f506c60e0c43a887722d6458c03f87bf02ed002e341818d003e002a012c0d1004a) (q (ReplayFast.packedGroup 5 0x416483b831905ce1dd48a84013802a0034004800b00020bfc00e815d02c6001405a8681071e48e41d78087052a0ec490a872d0a524eac023813f0b4e10140fa86f50dd609341288319065e0d02006c0030012002c00082ff002a00740b38005016a3ebc00982411aa600348a48eeb2282100400b400d800a02d400580150012000417f801d002609040b3800d00060bc40768d531f5e3bac7bf8025226603d4022400d8016002400082ff002a00742598005016a0004004800b05fe007400982411f5e0bc4012800d00890056001800b0002059c17f8009000a02d42bb804f025e4b349238021098e48e438e827f0b1604941488029120a062c013801900ce0052014c0b120d200a2010c00300164b349238001025e0d6c2bb816702ba002400280b525ca02dc15080530a52008440b8e950a2e118400c85a3164100862bb800b259a4b941ad80b700a60004923812f0542059c01084230dc242d48618775217500a600780030bde018a00bc00319d6300c6458d2b19860d8c03c400b80161f8c3f48001000a02d400b86cb0a320c6200bc0030016001405a800102c605743f185790052354c34081670012005c18c402580062c4c6408cff1a2232ec81e914c802f001405a82c50d9a16ac13590b71f223f2c81b81d91f09002e000815d0012001405a804f025e02c400b824124721c8c005802500574aa48ae8528804b001405a82410e1600040b382ff0012020400fc003162633ac5c580610112184c750400b800204bc00280b5002e48e402682410e3a1c8c00587e706b644a417f8009052a011c068913f031a029c2228318802f002c3f38001025e057417f8009000a02d400b83870dae1b8c4c6870b25ca1cc426686fd0a4e14a400f8051102e14f474a401f8162101c29e8082802f000c00587e7000204bc1ad857702ce0bfc00b898d09be1b241508031084633ac6458b211a4634b48538717227603d475c40178016000409780b10012059c17f870b002e01443f3801b00ce0d8c1bf887710f6214c430881f003e01fc01884890dd21db407f840107f2423a00fc0031806322c12f8b988037000c5898cff19d6262c5c54017816e4b9400587e7000204bc1ad85772252059c00280b5002e43a48f0816f014e107c21186f7096610d200bc001025e0d6c2bb8005016a4eac00d88f30122013406380168037000400587e702ce108c259800900020bfc005812f0e1602c4041400b800204bc1ad912902ba002400280b50af2002c91c88a11052492402687c70049002e3ee800102ba001405a801b00160e1c2f584db0491002e001801b000204bc005898d05421f7400280b50af2) (ReplayFast.packedGroup 4 0x6e0018b028033000c56f401780062d1a00ac0031659004e0018b368023000c564400f80062ac2006c0031691002e0018b4a80131d6c7a940018006002400280b500020bfc0b1815d02ce002c006800f003a005400b82411aa63e847ee8eeb2282004c5f1836306fe21dc8b9801106322f8c1b18e8905fe0dfc43a818500b6040401782c524b620b43f880d50891005e00280b5001200040b1815d02ce002c006800f05fe007400a86810b9600ac91c401580060bfc1ec8619034a0c6416280150482354c7d08fdd1dd640a4017810100b6496c0bf8061105a48843f8880d0892035404640158d020cfc91c84070a51004e001866519fd003e006800b00020574097800f248e4b341ad85770012001405a858b24724b9405b85eb00a6145c2948e95102d003e00280b5001200040ae8167001600340978013259a1c2c058924705fe156400a85170db61b6474a800f2136019c1b181b306fe01fc43b40158f920032009cfaf06310036001800b0002059c17f8015001a004c3408d5322923bac8a084010036322c6918d2b06c60f82009c003001a0054004800b00020bfc0b3815d000a02d42b884c724721f5480a852923f20bcc031801e801b000c00a800d0026002c00280b50482354c8a0800102ce3bac8a481631f42002417f8047046a))) (q (ReplayFast.packedGroup 3 0x1a2004c1c50031000e00d8009001601541b5801d0f7e24a440280028013005c00d8055004200249c88018801300042bb80050b02004c99580b1046600542b3800310ee21e444d87ff0012041c0084009800a00042c0823311e615e40048377002604a435885770f2e4634140800f05622504308870b0546516c86584dd1f2d000e00083a5000500160028022802f005c01287dd004f0074005802100aa1ab49a140258042015400b8001000a15dc01184770c8a0044005801d068e4af200bc00100fa005a003c33d000e0ae2010c001004201f4189800e804301dc000401f86e61d840db4003800601b200ec0030b61) (q (ReplayFast.packedGroup 2 0x4a441e814f000e1964007800d0e3e00241b9801f0bc900260008003000a1fb4004800a801f000c00080050fda002c02a802106921e5495e88750e6e45ac0358fab0031000e02a801b06be000c006834900420004007801306fe21dc8b9936d004e001412084630e163d5c00a400f8006003402a801b06be) (ReplayFast.packedGroup 0 0x403e800106a6000c13e8005062e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39382 : (runProg 6 (evenMask 217) (s39382,get4 s39382 0) p39382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h39 h60 h64 h76 h78 h80 h84 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s39382 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3335,Z7519,(R u1 Z3 1)⟩,⟨Z1102,(R Z4519 u96 96),Z1102,Z1102⟩,⟨Z1838,(R Z5463 u96 96),Z1838,Z1838⟩,⟨(R u113 Z2615 113),(R Z6451 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z141,Z3620,(R Z7637 u24 24),Z141⟩,⟨(R u93 Z1287 93),Z4691,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u39 Z1998 39) u47 47),(R (R Z5603 u96 96) u112 112),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2786,Z6692,Z2786,Z2786⟩⟩,⟨⟨(R u1 Z408 1),Z3859,(R Z7747 u64 64),(R u1 Z408 1)⟩,⟨Z1414,(R Z4843 u72 72),Z1414,Z1414⟩,⟨Z2189,(R Z5734 u96 96),Z2189,Z2189⟩,⟨(R u113 Z2928 113),(R Z6977 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4272 u84 84) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5362 u84 84),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6008,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨(R u60 Z3072 60),(R Z7172 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3397,(R Z7549 u108 108),(R u65 Z29 65)⟩,⟨Z1135,(R Z4546 u96 96),Z1135,Z1135⟩,⟨(R Z1869 u108 108),Z5504,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6508 u108 108),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z207 1),Z3684,(R (R Z7660 u24 24) u108 108),(R u1 Z207 1)⟩,⟨Z1336,(R (R Z4784 u72 72) u84 84),Z1336,Z1336⟩,⟨Z2043,(R Z5638 u112 112),Z2043,Z2043⟩,⟨Z2828,Z6800,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z489 76),Z3882,(R Z7800 u108 108),(R u76 Z489 76)⟩,⟨(R u29 Z1472 29),(R (R Z4863 u72 72) u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2235,Z5760,Z2235,Z2235⟩,⟨Z2982,Z7057,Z2982,Z2982⟩⟩,⟨⟨Z927,Z4342,Z927,Z927⟩,⟨Z1734,(R Z5383 u84 84),Z1734,Z1734⟩,⟨(R u113 Z2512 113),Z6084,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3176,(R Z7291 u64 64),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,Z7580,(R u65 Z62 65)⟩,⟨(R Z1172 u24 24),Z4593,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1937,(R Z5538 u96 96),Z1937,Z1937⟩,⟨Z2742,(R Z6568 u64 64),Z2742,Z2742⟩⟩,⟨⟨Z270,Z3741,(R (R Z7686 u24 24) u64 64),Z270⟩,⟨Z1358,(R Z4803 u72 72),Z1358,Z1358⟩,⟨(R u45 Z2084 45),(R Z5662 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6831,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4007 u72 72) u96 96),(R (R Z7831 u64 64) u108 108),(R u15 Z530 15)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z4890 u72 72),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2299 45),Z5806,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3005 60),Z7105,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z981,(R Z4402 u112 112),Z981,Z981⟩,⟨Z1765,(R Z5417 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2529 49),(R Z6168 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7334 u24 24),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3564,Z7609,(R u1 Z99 1)⟩,⟨Z1197,Z4619,Z1197,Z1197⟩,⟨Z1966,Z5575,Z1966,Z1966⟩,⟨Z2770,(R Z6628 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z3800,(R Z7716 u108 108),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1391,(R Z4822 u72 72),Z1391,Z1391⟩,⟨Z2157,(R Z5701 u112 112),Z2157,Z2157⟩,⟨Z2882,(R Z6862 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4032 u72 72) u112 112),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1555 29),(R Z5333 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2330 45),(R Z5856 u112 112),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3045,Z7124,Z3045,Z3045⟩⟩,⟨⟨Z1009,Z4462,Z1009,Z1009⟩,⟨Z1822,Z5439,Z1822,Z1822⟩,⟨(R u49 Z2576 49),Z6272,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7489 u24 24),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3351,Z7531,(R u1 Z11 1)⟩,⟨(R Z1116 u24 24),(R Z4527 u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1848,Z5475,Z1848,Z1848⟩,⟨Z2628,(R Z6464 u24 24),Z2628,Z2628⟩⟩,⟨⟨Z160,Z3637,(R Z7641 u24 24),Z160⟩,⟨Z1307,(R Z4696 u112 112),Z1307,Z1307⟩,⟨Z2030,Z5610,Z2030,Z2030⟩,⟨Z2796,(R Z6707 u64 64),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z446 65),Z3864,(R Z7758 u64 64),(R u65 Z446 65)⟩,⟨(R u60 Z1420 60),(R Z4848 u72 72),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2204,(R Z5739 u96 96),Z2204,Z2204⟩,⟨Z2942,Z6989,Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4280 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5367 u84 84) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),Z6024,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u60 Z3076 60),(R Z7227 u24 24),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,(R Z7565 u64 64),(R u65 Z34 65)⟩,⟨Z1142,(R Z4551 u96 96),Z1142,Z1142⟩,⟨(R u45 Z1880 45),Z5519,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2693 49),Z6524,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3708,(R Z7665 u24 24),(R u65 Z227 65)⟩,⟨Z1344,(R (R Z4789 u72 72) u84 84),Z1344,Z1344⟩,⟨Z2047,(R Z5645 u112 112),Z2047,Z2047⟩,⟨(R Z2836 u103 103),Z6810,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u78 (R u76 Z497 76) 78),Z3886,Z7806,(R u78 (R u76 Z497 76) 78)⟩,⟨(R u29 Z1477 29),(R Z4869 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2239 u108 108),(R Z5779 u112 112),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2992,(R Z7061 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R Z933 u84 84),(R Z4351 u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1749,(R Z5388 u84 84),Z1749,Z1749⟩,⟨(R u113 Z2516 113),(R Z6100 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3182 u64 64),Z7321,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3505,Z7586,(R u65 Z66 65)⟩,⟨Z1179,Z4599,Z1179,Z1179⟩,⟨Z1945,Z5549,Z1945,Z1945⟩,⟨Z2748,Z6584,Z2748,Z2748⟩⟩,⟨⟨Z283,Z3760,(R Z7690 u108 108),Z283⟩,⟨Z1368,(R (R Z4808 u72 72) u112 112),Z1368,Z1368⟩,⟨(R u109 Z2115 109),Z5673,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2870,(R Z6838 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R u76 Z542 76),(R Z4014 u72 72),(R Z7841 u64 64),(R u76 Z542 76)⟩,⟨(R u29 Z1504 29),(R (R Z4896 u72 72) u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2313 109),Z5813,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3009 60),(R Z7109 u24 24),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z985 u84 84),Z4418,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1800,Z5424,Z1800,Z1800⟩,⟨(R u113 Z2549 113),Z6200,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3245,(R Z7339 u24 24),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3579,(R Z7613 u108 108),(R u1 Z104 1)⟩,⟨Z1231,(R Z4655 u112 112),Z1231,Z1231⟩,⟨Z1972,Z5582,Z1972,Z1972⟩,⟨Z2774,(R Z6644 u108 108),Z2774,Z2774⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3816,Z7725,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1396,(R (R Z4827 u72 72) u96 96),Z1396,Z1396⟩,⟨Z2162,(R Z5711 u96 96),Z2162,Z2162⟩,⟨Z2886,Z6876,Z2886,Z2886⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4041 u72 72),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z5341 u84 84) u96 96),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u45 Z2335 45),(R Z5868 u112 112),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3049 u124 124),Z7139,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4472 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1826,Z5444,Z1826,Z1826⟩,⟨(R u49 Z2587 49),(R Z6404 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7495,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,Z7540,(R u65 Z21 65)⟩,⟨(R Z1121 u24 24),(R Z4532 u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1856,Z5492,Z1856,Z1856⟩,⟨(R u60 Z2646 60),(R Z6480 u24 24),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R Z165 u12 12),Z3644,(R Z7646 u24 24),(R Z165 u12 12)⟩,⟨Z1323,(R Z4706 u112 112),Z1323,Z1323⟩,⟨(R u39 Z2035 39),(R Z5620 u112 112),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u39 Z2803 39),Z6732,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z479,Z3874,Z7770,Z479⟩,⟨(R u60 Z1428 60),(R (R Z4853 u72 72) u96 96),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2211 u47 47),(R (R Z5745 u96 96) u112 112),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u60 Z2958 60),(R Z7019 u108 108),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z894,(R Z4300 u84 84),Z894,Z894⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5372 u84 84) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2498 49),Z6052,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7235 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3460,(R Z7570 u24 24),(R u1 Z38 1)⟩,⟨Z1146,Z4564,Z1146,Z1146⟩,⟨(R u109 Z1906 109),(R Z5527 u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),Z6540,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z247,Z3716,(R (R Z7670 u24 24) u108 108),Z247⟩,⟨Z1349,(R (R (R Z4794 u72 72) u84 84) u112 112),Z1349,Z1349⟩,⟨Z2056,Z5652,Z2056,Z2056⟩,⟨Z2840,(R Z6818 u24 24),Z2840,Z2840⟩⟩,⟨⟨(R u76 Z501 76),(R Z3991 u72 72),(R Z7814 u64 64),(R u76 Z501 76)⟩,⟨(R u93 Z1486 93),(R Z4874 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2247,Z5796,Z2247,Z2247⟩,⟨(R Z2996 u124 124),Z7087,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z941,Z4368,Z941,Z941⟩,⟨Z1753,(R Z5399 u84 84),Z1753,Z1753⟩,⟨(R u113 Z2521 113),Z6132,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3198,(R Z7325 u108 108),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3527,Z7591,(R u65 Z70 65)⟩,⟨Z1183,Z4605,Z1183,Z1183⟩,⟨Z1950,Z5555,Z1950,Z1950⟩,⟨Z2754,(R Z6600 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R Z296 u72 72),Z3764,Z7699,(R Z296 u72 72)⟩,⟨Z1376,(R Z4813 u72 72),Z1376,Z1376⟩,⟨(R u109 Z2128 109),Z5678,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2874,Z6842,Z2874,Z2874⟩⟩,⟨⟨Z554,(R Z4023 u72 72),(R Z7852 u64 64),Z554⟩,⟨(R u93 Z1531 93),(R Z4903 u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2318 109),(R Z5843 u112 112),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3016,(R Z7113 u24 24),Z3016,Z3016⟩⟩,⟨⟨Z992,(R Z4428 u96 96),Z992,Z992⟩,⟨(R Z1813 u103 103),Z5429,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2553 113),Z6216,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3255,Z7362,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3595,Z7621,(R u65 Z118 65)⟩,⟨(R (R Z1251 u72 72) u96 96),Z4668,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z1976,Z5588,Z1976,Z1976⟩,⟨Z2778,Z6660,Z2778,Z2778⟩⟩,⟨⟨Z354,Z3826,(R Z7731 u64 64),Z354⟩,⟨Z1406,(R (R Z4833 u72 72) u112 112),Z1406,Z1406⟩,⟨Z2180,(R Z5718 u96 96),Z2180,Z2180⟩,⟨Z2890,(R Z6920 u24 24),Z2890,Z2890⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4045 u72 72),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z5347 u84 84) u112 112),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5964,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u60 Z3055 60),Z7146,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4495 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,(R Z5449 u112 112),Z1830,Z1830⟩,⟨(R u49 Z2591 49),Z6420,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3320,(R Z7504 u24 24),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3392,Z7544,(R u65 Z25 65)⟩,⟨Z1131,(R (R Z4536 u96 96) u112 112),Z1131,Z1131⟩,⟨(R Z1865 u108 108),Z5498,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2666,Z6496,Z2666,Z2666⟩⟩,⟨⟨(R u76 Z182 76),Z3658,(R Z7654 u24 24),(R u76 Z182 76)⟩,⟨Z1330,Z4718,Z1330,Z1330⟩,⟨(R u39 Z2039 39),(R Z5633 u112 112),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2817,(R Z6794 u24 24),Z2817,Z2817⟩⟩,⟨⟨(R Z483 u12 12),Z3878,Z7789,(R Z483 u12 12)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R Z4858 u72 72) u96 96),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨Z2231,(R Z5752 u96 96),Z2231,Z2231⟩,⟨Z2964,(R Z7035 u64 64),Z2964,Z2964⟩⟩,⟨⟨Z906,(R Z4312 u84 84),Z906,Z906⟩,⟨Z1723,(R (R Z5377 u84 84) u112 112),Z1723,Z1723⟩,⟨(R u113 Z2508 113),Z6068,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7245,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,(R Z7576 u24 24),(R u1 Z42 1)⟩,⟨Z1167,Z4583,Z1167,Z1167⟩,⟨Z1925,(R Z5533 u96 96),Z1925,Z1925⟩,⟨Z2734,Z6552,Z2734,Z2734⟩⟩,⟨⟨Z259,Z3733,(R Z7676 u24 24),Z259⟩,⟨Z1354,(R Z4799 u72 72),Z1354,Z1354⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R Z5657 u96 96),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2852,(R Z6826 u24 24),Z2852,Z2852⟩⟩,⟨⟨Z512,(R Z3999 u72 72),(R Z7825 u108 108),Z512⟩,⟨(R u93 Z1492 93),(R Z4885 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u60 Z2256 60),Z5801,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3000 60),Z7098,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z960,(R Z4378 u96 96),Z960,Z960⟩,⟨Z1759,(R Z5404 u84 84),Z1759,Z1759⟩,⟨(R u49 Z2525 49),Z6148,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3208,Z7330,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3540,Z7603,(R u1 Z89 1)⟩,⟨Z1191,Z4614,Z1191,Z1191⟩,⟨Z1960,(R Z5567 u112 112),Z1960,Z1960⟩,⟨Z2763,Z6612,Z2763,Z2763⟩⟩,⟨⟨(R u15 Z308 15),Z3773,Z7710,(R u15 Z308 15)⟩,⟨Z1383,(R Z4817 u72 72),Z1383,Z1383⟩,⟨Z2149,Z5692,Z2149,Z2149⟩,⟨Z2878,Z6850,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z594 76),(R Z4028 u72 72),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1535 93),(R (R Z5322 u84 84) u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2323 109),Z5849,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3041,(R (R Z7117 u24 24) u64 64),Z3041,Z3041⟩⟩,⟨⟨Z999,Z4447,Z999,Z999⟩,⟨Z1818,Z5434,Z1818,Z1818⟩,⟨(R u113 Z2557 113),Z6244,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3261,(R (R Z7382 u64 64) u108 108),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3616,(R Z7633 u24 24),(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),Z4679,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1987 39),(R Z5598 u96 96),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2782,Z6676,Z2782,Z2782⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3832,Z7735,(R (R Z374 u16 16) u24 24)⟩,⟨Z1410,(R (R Z4838 u72 72) u96 96),Z1410,Z1410⟩,⟨(R Z2185 u108 108),(R Z5723 u96 96),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u49 Z2895 49),Z6960,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R Z4254 u84 84),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5354 u84 84),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u109 Z2420 109),Z5992,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u60 Z3062 60),(R Z7162 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u93 Z1088 93),Z4511,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1834,(R Z5458 u96 96),Z1834,Z1834⟩,⟨(R u113 Z2605 113),Z6436,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3325,(R (R Z7511 u24 24) u64 64),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,(R Z7521 u64 64),(R u1 Z5 1)⟩,⟨Z1105,(R Z4520 u96 96),Z1105,Z1105⟩,⟨Z1843,(R Z5468 u112 112),Z1843,Z1843⟩,⟨(R u113 Z2616 113),(R Z6452 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z147,Z3632,(R Z7638 u24 24),Z147⟩,⟨(R u93 Z1292 93),Z4692,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z5604 u96 96),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2787,Z6696,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z420 1),Z3860,(R Z7748 u108 108),(R u1 Z420 1)⟩,⟨Z1415,(R (R Z4844 u72 72) u112 112),Z1415,Z1415⟩,⟨Z2197,(R Z5736 u96 96),Z2197,Z2197⟩,⟨(R u113 Z2933 113),(R (R Z6981 u24 24) u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4276 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5363 u84 84) u96 96),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6012,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7176 u24 24),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3399,(R (R Z7551 u64 64) u108 108),(R u65 Z30 65)⟩,⟨Z1137,(R Z4547 u96 96),Z1137,Z1137⟩,⟨(R Z1870 u108 108),(R Z5510 u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6512,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z218 u13 13),Z3688,(R Z7661 u24 24),(R Z218 u13 13)⟩,⟨Z1337,(R (R Z4786 u72 72) u84 84),Z1337,Z1337⟩,⟨Z2044,Z5641,Z2044,Z2044⟩,⟨Z2831,(R Z6805 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u78 Z492 78),Z3883,(R Z7801 u108 108),(R u78 Z492 78)⟩,⟨(R u29 Z1473 29),(R Z4864 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2236 u108 108),(R Z5769 u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2989,Z7058,Z2989,Z2989⟩⟩,⟨⟨(R Z930 u84 84),Z4343,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1735,(R Z5384 u84 84),Z1735,Z1735⟩,⟨(R u113 Z2513 113),Z6088,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3179 u64 64),(R Z7308 u24 24),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3498,(R Z7581 u108 108),(R u65 Z63 65)⟩,⟨(R Z1173 u24 24),Z4594,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1940,(R Z5540 u96 96),Z1940,Z1940⟩,⟨Z2743,Z6572,Z2743,Z2743⟩⟩,⟨⟨(R Z272 u14 14),Z3756,(R (R Z7687 u24 24) u64 64),(R Z272 u14 14)⟩,⟨Z1359,(R Z4804 u72 72),Z1359,Z1359⟩,⟨(R u45 Z2089 45),(R Z5667 u112 112),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2867,(R Z6832 u108 108),Z2867,Z2867⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4008 u72 72) u96 96),(R (R Z7832 u64 64) u108 108),(R u15 Z531 15)⟩,⟨Z1500,(R Z4892 u72 72),Z1500,Z1500⟩,⟨(R u45 Z2300 45),(R Z5807 u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u60 Z3006 60),(R Z7106 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z982,(R Z4404 u112 112),Z982,Z982⟩,⟨(R u39 Z1770 39),Z5418,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2530 49),Z6184,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3237 u47 47),(R Z7335 u24 24),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3566,Z7610,(R u1 Z100 1)⟩,⟨Z1198,Z4620,Z1198,Z1198⟩,⟨Z1968,(R Z5577 u112 112),Z1968,Z1968⟩,⟨Z2771,(R Z6632 u108 108),Z2771,Z2771⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z3803,(R (R Z7717 u64 64) u108 108),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1393,(R Z4824 u72 72),Z1393,Z1393⟩,⟨Z2158,Z5703,Z2158,Z2158⟩,⟨Z2883,(R Z6863 u108 108),Z2883,Z2883⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4034 u72 72),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z5335 u84 84) u112 112),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u45 Z2331 45),Z5858,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3046 u124 124),(R Z7127 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z1011 u24 24),Z4466,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1823,Z5441,Z1823,Z1823⟩,⟨(R u49 Z2578 49),Z6284,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7490,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3352,(R Z7532 u108 108),(R u1 Z18 1)⟩,⟨(R Z1117 u24 24),(R Z4528 u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1850,Z5479,Z1850,Z1850⟩,⟨(R u60 Z2639 60),(R (R Z6468 u24 24) u108 108),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R Z162 u12 12),Z3639,(R (R Z7642 u24 24) u64 64),(R Z162 u12 12)⟩,⟨Z1315,(R Z4702 u112 112),Z1315,Z1315⟩,⟨(R u39 Z2032 39),(R Z5612 u112 112),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u39 Z2797 39),(R Z6708 u64 64),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R Z455 u77 77),Z3866,Z7761,(R Z455 u77 77)⟩,⟨(R u60 Z1422 60),(R (R Z4849 u72 72) u96 96),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2205,(R Z5741 u96 96),Z2205,Z2205⟩,⟨Z2946,(R Z6991 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4288 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5368 u84 84) u96 96) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2493 49),(R Z6028 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7229 u24 24),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3422,(R Z7567 u24 24),Z35⟩,⟨Z1143,(R Z4552 u96 96),Z1143,Z1143⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5521 u96 96),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2705,Z6528,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z232 65),Z3710,(R (R Z7666 u24 24) u64 64),(R u65 Z232 65)⟩,⟨Z1346,(R (R Z4790 u72 72) u84 84),Z1346,Z1346⟩,⟨Z2048,(R Z5646 u112 112),Z2048,Z2048⟩,⟨(R Z2837 u103 103),(R Z6811 u108 108),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R (R Z3986 u72 72) u84 84),(R Z7807 u64 64),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z4870 u72 72),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R Z2240 u108 108),(R Z5781 u112 112),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z2993 u124 124),Z7062,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z934,(R Z4352 u112 112),Z934,Z934⟩,⟨Z1750,(R Z5389 u84 84),Z1750,Z1750⟩,⟨(R u113 Z2517 113),Z6120,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3183,Z7322,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,(R Z7587 u64 64),(R u65 Z67 65)⟩,⟨Z1180,(R Z4602 u112 112),Z1180,Z1180⟩,⟨Z1946,Z5552,Z1946,Z1946⟩,⟨Z2749,Z6588,Z2749,Z2749⟩⟩,⟨⟨(R u78 Z290 78),Z3761,Z7691,(R u78 Z290 78)⟩,⟨Z1369,(R Z4809 u72 72),Z1369,Z1369⟩,⟨(R u109 Z2116 109),Z5674,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2871,Z6839,Z2871,Z2871⟩⟩,⟨⟨(R u76 Z546 76),(R Z4015 u72 72),Z7844,(R u76 Z546 76)⟩,⟨(R u29 Z1505 29),(R (R Z4897 u72 72) u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2314 109),Z5816,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3011,(R Z7110 u24 24),Z3011,Z3011⟩⟩,⟨⟨(R Z986 u84 84),Z4422,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1801,Z5425,Z1801,Z1801⟩,⟨(R u113 Z2550 113),Z6204,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3246,(R Z7340 u24 24),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3585,(R Z7616 u108 108),(R u65 Z115 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R Z4656 u112 112),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨Z1973,Z5583,Z1973,Z1973⟩,⟨Z2775,(R Z6648 u108 108),Z2775,Z2775⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3820,(R Z7726 u64 64),(R (R Z349 u72 72) u103 103)⟩,⟨Z1401,(R Z4829 u72 72),Z1401,Z1401⟩,⟨Z2170,(R (R Z5712 u96 96) u112 112),Z2170,Z2170⟩,⟨Z2887,(R Z6882 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4042 u72 72),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 Z1566 29),(R Z5342 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2337 45),Z5871,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3050 u124 124),Z7142,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u29 Z1050 29),Z4476,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1827,Z5445,Z1827,Z1827⟩,⟨(R u49 Z2588 49),Z6408,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3317,(R Z7500 u64 64),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3370,Z7541,(R u65 Z22 65)⟩,⟨Z1122,(R (R Z4533 u96 96) u112 112),Z1122,Z1122⟩,⟨Z1857,Z5493,Z1857,Z1857⟩,⟨(R u60 Z2648 60),(R Z6484 u24 24),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z166 u12 12),Z3647,(R (R Z7651 u24 24) u64 64),(R Z166 u12 12)⟩,⟨Z1327,(R Z4707 u112 112),Z1327,Z1327⟩,⟨(R u39 Z2036 39),Z5621,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u39 Z2807 39),(R Z6736 u24 24),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z3875,(R Z7775 u64 64),(R (R Z480 u12 12) u14 14)⟩,⟨(R u60 Z1431 60),(R (R (R Z4854 u72 72) u96 96) u112 112),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2212 u47 47),(R (R Z5746 u96 96) u112 112),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u60 Z2959 60),(R (R Z7021 u64 64) u108 108),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z900,(R Z4306 u84 84),Z900,Z900⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5373 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6056 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7237 u24 24) u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3462,(R (R Z7571 u24 24) u108 108),(R u1 Z39 1)⟩,⟨Z1147,Z4567,Z1147,Z1147⟩,⟨(R u109 Z1917 109),Z5528,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2719 113),(R Z6543 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z250,Z3719,(R (R Z7671 u24 24) u108 108),Z250⟩,⟨Z1350,(R (R Z4795 u72 72) u84 84),Z1350,Z1350⟩,⟨Z2068,(R Z5653 u96 96),Z2068,Z2068⟩,⟨Z2841,(R Z6821 u24 24),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z502 78),(R Z3992 u72 72),(R Z7816 u64 64),(R u78 Z502 78)⟩,⟨(R u93 Z1488 93),(R Z4875 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 Z2248 60),(R Z5797 u112 112),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2997,(R Z7094 u64 64),Z2997,Z2997⟩⟩,⟨⟨Z945,Z4370,Z945,Z945⟩,⟨Z1754,(R Z5401 u84 84),Z1754,Z1754⟩,⟨Z2522,Z6136,Z2522,Z2522⟩,⟨Z3205,Z7326,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3528,Z7597,(R u65 Z71 65)⟩,⟨Z1184,Z4606,Z1184,Z1184⟩,⟨Z1951,Z5557,Z1951,Z1951⟩,⟨Z2755,(R Z6603 u108 108),Z2755,Z2755⟩⟩,⟨⟨Z300,Z3765,(R Z7705 u108 108),Z300⟩,⟨Z1380,(R Z4814 u72 72),Z1380,Z1380⟩,⟨Z2136,(R Z5688 u112 112),Z2136,Z2136⟩,⟨Z2875,(R Z6847 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R Z564 u79 79),(R Z4024 u72 72),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z5316 u84 84) u96 96),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2319 109),(R Z5845 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3018,(R Z7114 u24 24),Z3018,Z3018⟩⟩,⟨⟨Z993,Z4434,Z993,Z993⟩,⟨(R Z1814 u103 103),Z5430,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2554 113),Z6220,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3258,(R Z7369 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,(R Z7622 u64 64),(R u65 Z125 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u96 96),Z4670,(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨(R u39 Z1981 39),Z5589,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2779,Z6664,Z2779,Z2779⟩⟩,⟨⟨Z357,Z3827,(R Z7732 u64 64),Z357⟩,⟨Z1407,(R Z4834 u72 72),Z1407,Z1407⟩,⟨Z2182,(R Z5719 u96 96),Z2182,Z2182⟩,⟨Z2891,(R Z6947 u24 24),Z2891,Z2891⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4046 u72 72),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 Z1590 93),(R Z5348 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2363 109),Z5980,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u60 Z3056 60),Z7149,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u93 Z1077 93),Z4500,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,(R Z5454 u96 96),Z1831,Z1831⟩,⟨(R u113 Z2602 113),(R Z6424 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3322,(R (R Z7505 u24 24) u108 108),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3393,(R Z7545 u64 64),(R u65 Z26 65)⟩,⟨Z1132,(R Z4538 u96 96),Z1132,Z1132⟩,⟨(R Z1866 u108 108),(R Z5499 u112 112),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2675 u124 124),Z6500,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3672,(R Z7657 u24 24),(R (R Z190 u72 72) u84 84)⟩,⟨Z1332,Z4720,Z1332,Z1332⟩,⟨(R u39 Z2040 39),Z5634,(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨Z2818,Z6795,Z2818,Z2818⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z3879,(R Z7796 u64 64),(R (R Z485 u12 12) u14 14)⟩,⟨(R u29 Z1468 29),(R Z4859 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2232,Z5754,Z2232,Z2232⟩,⟨Z2965,(R Z7041 u24 24),Z2965,Z2965⟩⟩,⟨⟨Z907,Z4318,Z907,Z907⟩,⟨Z1729,(R Z5378 u84 84),Z1729,Z1729⟩,⟨(R u113 Z2509 113),Z6072,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7271 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,(R (R Z7577 u24 24) u64 64),(R u1 Z43 1)⟩,⟨(R Z1169 u24 24),Z4584,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1930,(R Z5535 u96 96),Z1930,Z1930⟩,⟨Z2736,Z6556,Z2736,Z2736⟩⟩,⟨⟨Z260,Z3735,(R (R Z7677 u24 24) u64 64),Z260⟩,⟨Z1355,(R Z4800 u72 72),Z1355,Z1355⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R Z5658 u96 96) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z6828 u24 24) u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4002 u72 72),(R (R Z7826 u64 64) u108 108),(R u15 Z524 15)⟩,⟨(R u93 Z1493 93),(R Z4887 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2259 60),(R Z5802 u112 112),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3002 60),Z7099,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z962,(R Z4380 u96 96),Z962,Z962⟩,⟨Z1761,(R (R Z5408 u84 84) u112 112),Z1761,Z1761⟩,⟨(R u49 Z2526 49),Z6152,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3209,(R Z7331 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3542,(R Z7604 u64 64),(R u1 Z90 1)⟩,⟨Z1193,Z4615,Z1193,Z1193⟩,⟨Z1961,Z5568,Z1961,Z1961⟩,⟨Z2764,Z6616,Z2764,Z2764⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z3793,(R Z7711 u64 64),(R u39 (R u15 Z309 15) 39)⟩,⟨Z1386,(R Z4819 u72 72),Z1386,Z1386⟩,⟨Z2150,Z5696,Z2150,Z2150⟩,⟨Z2879,(R Z6855 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4029 u72 72) u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5323 u84 84),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2325 109),Z5852,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3042,Z7119,Z3042,Z3042⟩⟩,⟨⟨Z1003,(R Z4450 u112 112),Z1003,Z1003⟩,⟨Z1819,Z5436,Z1819,Z1819⟩,⟨(R u113 Z2558 113),(R Z6248 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3263,Z7390,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3617,(R Z7634 u24 24),(R u65 Z129 65)⟩,⟨(R u29 Z1267 29),Z4680,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z1989 39),(R Z5599 u96 96),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2783,Z6680,Z2783,Z2783⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3840,(R Z7740 u64 64),(R (R Z377 u16 16) u24 24)⟩,⟨Z1411,(R Z4839 u72 72),Z1411,Z1411⟩,⟨(R Z2186 u108 108),(R Z5724 u96 96),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2916,(R Z6971 u24 24),Z2916,Z2916⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R Z4262 u84 84),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5358 u84 84) u112 112),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z5996,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨(R u60 Z3066 60),Z7165,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z1091,(R Z4515 u96 96),Z1091,Z1091⟩,⟨Z1835,(R (R Z5459 u96 96) u112 112),Z1835,Z1835⟩,⟨(R u113 Z2612 113),Z6440,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3327,Z7514,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3339,Z7523,(R u1 Z8 1)⟩,⟨Z1112,(R Z4525 u96 96),Z1112,Z1112⟩,⟨Z1845,Z5471,Z1845,Z1845⟩,⟨(R u113 Z2617 113),(R Z6456 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z148,Z3633,(R Z7639 u24 24),Z148⟩,⟨(R u93 Z1293 93),(R Z4694 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z5606 u96 96),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u39 Z2793 39),(R Z6700 u64 64),(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨(R u1 Z421 1),Z3861,(R Z7751 u108 108),(R u1 Z421 1)⟩,⟨(R u60 Z1417 60),(R Z4845 u72 72),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2198,(R Z5737 u96 96),Z2198,Z2198⟩,⟨(R u113 Z2934 113),Z6984,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4277 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5364 u84 84) u96 96),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6016,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7207,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3412,(R Z7556 u64 64),(R u65 Z31 65)⟩,⟨Z1138,(R Z4548 u96 96),Z1138,Z1138⟩,⟨Z1871,Z5514,Z1871,Z1871⟩,⟨(R (R Z2680 u84 84) u124 124),Z6516,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3691,(R Z7662 u24 24),(R u65 Z221 65)⟩,⟨Z1341,(R (R Z4787 u72 72) u84 84),Z1341,Z1341⟩,⟨Z2045,Z5642,Z2045,Z2045⟩,⟨(R Z2834 u103 103),(R Z6806 u24 24),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z495,Z3884,(R (R Z7802 u64 64) u108 108),Z495⟩,⟨(R u29 Z1474 29),(R Z4866 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2237 u108 108),Z5770,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2990,Z7059,Z2990,Z2990⟩⟩,⟨⟨(R Z931 u84 84),Z4347,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1736,(R (R Z5385 u84 84) u112 112),Z1736,Z1736⟩,⟨(R u113 Z2514 113),Z6092,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3180 u64 64),Z7312,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3500,Z7582,(R u65 Z64 65)⟩,⟨Z1175,Z4595,Z1175,Z1175⟩,⟨Z1942,(R Z5541 u96 96),Z1942,Z1942⟩,⟨Z2746,(R Z6576 u108 108),Z2746,Z2746⟩⟩,⟨⟨(R u78 Z281 78),Z3758,Z7688,(R u78 Z281 78)⟩,⟨Z1360,(R Z4806 u72 72),Z1360,Z1360⟩,⟨(R u45 Z2090 45),Z5668,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2868,Z6833,Z2868,Z2868⟩⟩,⟨⟨(R Z536 u12 12),(R Z4011 u72 72),Z7835,(R Z536 u12 12)⟩,⟨(R u29 Z1501 29),(R Z4893 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2306 45),(R Z5810 u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3007 60),(R Z7107 u24 24),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R Z983 u84 84),Z4406,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1789,Z5419,Z1789,Z1789⟩,⟨(R u49 Z2531 49),Z6192,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3242,(R (R Z7336 u24 24) u108 108),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3572,(R Z7611 u64 64),(R u1 Z102 1)⟩,⟨Z1199,Z4651,Z1199,Z1199⟩,⟨Z1969,(R Z5579 u112 112),Z1969,Z1969⟩,⟨Z2772,(R Z6636 u108 108),Z2772,Z2772⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3810,Z7720,(R u39 (R u15 Z320 15) 39)⟩,⟨Z1394,(R Z4825 u72 72),Z1394,Z1394⟩,⟨Z2159,(R Z5708 u96 96),Z2159,Z2159⟩,⟨Z2884,(R (R Z6868 u64 64) u108 108),Z2884,Z2884⟩⟩,⟨⟨(R u76 Z605 76),(R Z4035 u72 72),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1557 29),(R Z5336 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2332 45),Z5862,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3047 u124 124),Z7137,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z1015 u24 24),(R Z4469 u96 96),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1824,Z5442,Z1824,Z1824⟩,⟨(R u49 Z2579 49),Z6372,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R (R Z3314 u96 96) u112 112),Z7493,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3355,Z7533,(R u65 Z19 65)⟩,⟨(R Z1118 u24 24),(R Z4529 u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1851,Z5488,Z1851,Z1851⟩,⟨(R u60 Z2642 60),(R Z6472 u24 24),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R Z163 u12 12),Z3641,(R Z7644 u24 24),(R Z163 u12 12)⟩,⟨Z1316,(R Z4703 u112 112),Z1316,Z1316⟩,⟨(R u39 Z2033 39),Z5618,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u39 Z2801 39),(R Z6712 u64 64),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z459,Z3868,(R Z7767 u64 64),Z459⟩,⟨Z1424,(R (R Z4850 u72 72) u96 96),Z1424,Z1424⟩,⟨Z2209,(R Z5742 u96 96),Z2209,Z2209⟩,⟨(R u60 Z2947 60),(R Z7009 u108 108),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4292 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5369 u84 84) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2494 49),Z6032,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7230 u24 24),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3424,(R Z7568 u24 24),(R u1 Z36 1)⟩,⟨Z1144,Z4553,Z1144,Z1144⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5523,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2708 113),(R Z6532 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3713,(R (R Z7667 u24 24) u108 108),(R u65 Z233 65)⟩,⟨Z1347,(R (R Z4792 u72 72) u84 84),Z1347,Z1347⟩,⟨Z2049,Z5648,Z2049,Z2049⟩,⟨(R Z2838 u103 103),Z6812,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z3988 u72 72) u84 84),Z7810,(R u76 Z499 76)⟩,⟨(R u93 Z1484 93),(R (R Z4871 u72 72) u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2243,(R Z5782 u112 112),Z2243,Z2243⟩,⟨(R Z2994 u124 124),Z7066,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z935 u84 84),Z4362,(R Z935 u84 84),(R Z935 u84 84)⟩,⟨Z1751,(R Z5397 u84 84),Z1751,Z1751⟩,⟨(R u113 Z2518 113),(R Z6124 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3195,Z7323,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3512,Z7588,(R u65 Z68 65)⟩,⟨Z1181,(R Z4603 u112 112),Z1181,Z1181⟩,⟨Z1947,Z5553,Z1947,Z1947⟩,⟨Z2750,Z6592,Z2750,Z2750⟩⟩,⟨⟨(R u78 Z291 78),Z3762,Z7694,(R u78 Z291 78)⟩,⟨Z1370,(R Z4811 u72 72),Z1370,Z1370⟩,⟨(R u109 Z2121 109),(R Z5675 u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2872,Z6840,Z2872,Z2872⟩⟩,⟨⟨(R u76 Z547 76),(R Z4016 u72 72),Z7846,(R u76 Z547 76)⟩,⟨(R u29 Z1507 29),(R Z4899 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2315 109),Z5841,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3012,(R (R Z7111 u24 24) u108 108),Z3012,Z3012⟩⟩,⟨⟨Z988,(R Z4425 u96 96),Z988,Z988⟩,⟨Z1811,(R Z5426 u112 112),Z1811,Z1811⟩,⟨(R u113 Z2551 113),(R Z6208 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3247,(R Z7341 u24 24),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R (R Z7617 u64 64) u108 108),(R u65 Z116 65)⟩,⟨(R (R Z1249 u84 84) u96 96),Z4666,(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨Z1974,Z5586,Z1974,Z1974⟩,⟨Z2776,(R (R Z6652 u64 64) u108 108),Z2776,Z2776⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3823,Z7727,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1402,(R Z4831 u72 72),Z1402,Z1402⟩,⟨Z2171,(R Z5715 u96 96),Z2171,Z2171⟩,⟨Z2888,(R Z6889 u24 24),Z2888,Z2888⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4043 u72 72),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5343 u84 84),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2360 109),Z5956,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3051,Z7143,Z3051,Z3051⟩⟩,⟨⟨(R u29 Z1051 29),Z4486,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1828,Z5447,Z1828,Z1828⟩,⟨(R u49 Z2589 49),Z6412,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3318,(R Z7501 u24 24),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,Z7542,(R u65 Z23 65)⟩,⟨Z1124,(R (R Z4534 u96 96) u112 112),Z1124,Z1124⟩,⟨Z1860,Z5495,Z1860,Z1860⟩,⟨Z2651,(R Z6488 u24 24),Z2651,Z2651⟩⟩,⟨⟨(R Z167 u12 12),Z3649,(R Z7652 u24 24),(R Z167 u12 12)⟩,⟨Z1328,(R Z4708 u112 112),Z1328,Z1328⟩,⟨(R u39 Z2037 39),Z5623,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2809,(R Z6747 u64 64),Z2809,Z2809⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3876,(R Z7776 u108 108),(R (R Z481 u12 12) u14 14)⟩,⟨(R Z1434 u12 12),(R (R Z4855 u72 72) u96 96),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2229,(R Z5748 u96 96),Z2229,Z2229⟩,⟨(R u60 Z2960 60),Z7028,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z901,(R Z4308 u84 84),Z901,Z901⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5375 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),Z6060,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7240,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3463,(R Z7572 u24 24),(R u1 Z40 1)⟩,⟨Z1148,Z4568,Z1148,Z1148⟩,⟨(R Z1920 u103 103),Z5531,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2720 113),(R Z6544 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z251,Z3722,(R (R (R Z7672 u24 24) u64 64) u108 108),Z251⟩,⟨Z1351,(R (R Z4797 u72 72) u84 84),Z1351,Z1351⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z5654 u96 96),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2843,(R (R Z6822 u24 24) u108 108),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z503 78),(R Z3994 u72 72),(R Z7817 u64 64),(R u78 Z503 78)⟩,⟨(R u93 Z1489 93),(R Z4883 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2250 60),Z5798,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z2998 u124 124),(R Z7095 u24 24),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z957,Z4374,Z957,Z957⟩,⟨Z1755,(R Z5402 u84 84),Z1755,Z1755⟩,⟨(R u49 Z2523 49),Z6139,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3206,Z7327,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z87,Z3531,(R Z7598 u108 108),Z87⟩,⟨Z1186,Z4607,Z1186,Z1186⟩,⟨Z1954,Z5558,Z1954,Z1954⟩,⟨Z2757,(R Z6604 u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u15 Z302 15),Z3767,Z7706,(R u15 Z302 15)⟩,⟨Z1381,(R (R Z4815 u72 72) u96 96),Z1381,Z1381⟩,⟨Z2138,Z5689,Z2138,Z2138⟩,⟨Z2876,Z6848,Z2876,Z2876⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4026 u72 72),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1533 93),(R Z5317 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2320 109),(R Z5846 u112 112),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3037,(R Z7115 u24 24),Z3037,Z3037⟩⟩,⟨⟨Z997,Z4435,Z997,Z997⟩,⟨Z1815,(R Z5432 u96 96),Z1815,Z1815⟩,⟨(R u113 Z2555 113),Z6224,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3259,(R Z7370 u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,Z7625,(R u65 Z126 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),Z4672,(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨(R u39 Z1983 39),(R Z5593 u112 112),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2780,Z6668,Z2780,Z2780⟩⟩,⟨⟨Z360,Z3829,Z7733,Z360⟩,⟨Z1408,(R Z4836 u72 72),Z1408,Z1408⟩,⟨(R Z2183 u108 108),(R (R Z5720 u96 96) u112 112),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2892,Z6951,Z2892,Z2892⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R Z4047 u72 72),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1592 93),(R (R Z5352 u84 84) u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5984 u24 24),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u60 Z3060 60),(R Z7151 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u93 Z1082 93),Z4506,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1832,(R Z5455 u96 96),Z1832,Z1832⟩,⟨(R u113 Z2603 113),Z6428,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3323,(R Z7506 u24 24),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3394,(R Z7546 u108 108),(R u65 Z27 65)⟩,⟨Z1133,(R Z4539 u96 96),Z1133,Z1133⟩,⟨Z1867,(R Z5501 u112 112),Z1867,Z1867⟩,⟨(R (R Z2676 u84 84) u124 124),Z6503,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z194,Z3675,(R Z7658 u24 24),Z194⟩,⟨Z1333,Z4730,Z1333,Z1333⟩,⟨Z2041,Z5636,Z2041,Z2041⟩,⟨Z2820,Z6798,Z2820,Z2820⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z3880,(R Z7797 u108 108),(R u78 (R u76 Z486 76) 78)⟩,⟨(R u29 Z1469 29),(R Z4861 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2233,Z5757,Z2233,Z2233⟩,⟨Z2978,Z7055,Z2978,Z2978⟩⟩,⟨⟨Z908,(R Z4326 u96 96),Z908,Z908⟩,⟨Z1730,(R Z5380 u84 84),Z1730,Z1730⟩,⟨(R u113 Z2510 113),(R Z6076 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7277 u64 64) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,Z7578,(R u1 Z44 1)⟩,⟨(R Z1170 u24 24),Z4587,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1931,(R Z5536 u96 96),Z1931,Z1931⟩,⟨Z2737,Z6560,Z2737,Z2737⟩⟩,⟨⟨Z263,Z3737,(R Z7680 u24 24),Z263⟩,⟨Z1356,(R Z4801 u72 72),Z1356,Z1356⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z5659 u96 96),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6829,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4005 u72 72) u96 96),(R Z7827 u108 108),(R u15 Z525 15)⟩,⟨(R u93 Z1495 93),(R Z4888 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2264 u12 12),Z5803,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u60 Z3003 60),(R Z7100 u108 108),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z979,Z4386,Z979,Z979⟩,⟨Z1762,(R (R Z5410 u84 84) u112 112),Z1762,Z1762⟩,⟨(R u49 Z2527 49),Z6156,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3211,(R Z7332 u24 24),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3543,(R Z7605 u108 108),(R u1 Z91 1)⟩,⟨Z1195,Z4616,Z1195,Z1195⟩,⟨Z1962,Z5570,Z1962,Z1962⟩,⟨Z2768,Z6620,Z2768,Z2768⟩⟩,⟨⟨(R u39 Z310 39),Z3794,(R Z7712 u108 108),(R u39 Z310 39)⟩,⟨Z1388,(R Z4820 u72 72),Z1388,Z1388⟩,⟨Z2151,(R Z5698 u112 112),Z2151,Z2151⟩,⟨Z2880,(R Z6856 u108 108),Z2880,Z2880⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4030 u72 72) u112 112),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1553,(R Z5325 u84 84),Z1553,Z1553⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5853 u112 112),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3043,Z7120,Z3043,Z3043⟩⟩,⟨⟨Z1004,(R Z4451 u112 112),Z1004,Z1004⟩,⟨Z1820,Z5437,Z1820,Z1820⟩,⟨Z2574,Z6260,Z2574,Z2574⟩,⟨Z3292,(R Z7396 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,(R Z7635 u24 24),(R u65 Z130 65)⟩,⟨(R u93 Z1281 93),Z4687,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1993 39),(R Z5601 u96 96),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2784,Z6683,Z2784,Z2784⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3854,(R Z7741 u108 108),(R (R Z378 u16 16) u24 24)⟩,⟨Z1412,(R Z4840 u72 72),Z1412,Z1412⟩,⟨Z2187,(R Z5732 u96 96),Z2187,Z2187⟩,⟨(R u113 Z2921 113),(R Z6974 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R Z4266 u84 84),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5359 u84 84),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2446,Z6000,Z2446,Z2446⟩,⟨(R u60 Z3067 60),Z7167,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z1095,(R Z4516 u96 96),Z1095,Z1095⟩,⟨Z1836,(R Z5460 u96 96),Z1836,Z1836⟩,⟨(R u113 Z2613 113),Z6444,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3331,(R Z7515 u108 108),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3341,(R Z7524 u108 108),(R u1 Z9 1)⟩,⟨Z1114,(R Z4526 u96 96),Z1114,Z1114⟩,⟨Z1847,Z5474,Z1847,Z1847⟩,⟨Z2626,(R Z6460 u24 24),Z2626,Z2626⟩⟩,⟨⟨Z153,Z3635,(R Z7640 u24 24),Z153⟩,⟨Z1304,(R Z4695 u112 112),Z1304,Z1304⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z5607 u96 96),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u39 Z2795 39),Z6704,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u65 Z440 65),Z3863,(R (R Z7753 u64 64) u108 108),(R u65 Z440 65)⟩,⟨Z1418,(R Z4847 u72 72),Z1418,Z1418⟩,⟨Z2199,(R (R Z5738 u96 96) u112 112),Z2199,Z2199⟩,⟨(R u113 Z2939 113),(R Z6985 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4278 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5366 u84 84) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6020,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7215 u24 24),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3413,Z7559,(R u65 Z32 65)⟩,⟨Z1140,(R Z4550 u96 96),Z1140,Z1140⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5516 u112 112),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2682 49),Z6520,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3707,(R Z7664 u24 24),(R u65 Z226 65)⟩,⟨Z1342,(R (R (R Z4788 u72 72) u84 84) u96 96),Z1342,Z1342⟩,⟨Z2046,(R Z5643 u112 112),Z2046,Z2046⟩,⟨Z2835,Z6807,Z2835,Z2835⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z3885,Z7805,(R u78 (R u76 Z496 76) 78)⟩,⟨(R u29 Z1476 29),(R Z4867 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2238 u108 108),Z5772,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2991,Z7060,Z2991,Z2991⟩⟩,⟨⟨(R Z932 u84 84),(R Z4350 u112 112),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1737,(R Z5386 u84 84),Z1737,Z1737⟩,⟨(R u113 Z2515 113),Z6096,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3181 u64 64),(R Z7320 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3503,Z7585,(R u65 Z65 65)⟩,⟨Z1177,Z4596,Z1177,Z1177⟩,⟨Z1943,Z5544,Z1943,Z1943⟩,⟨Z2747,Z6580,Z2747,Z2747⟩⟩,⟨⟨(R u78 Z282 78),Z3759,Z7689,(R u78 Z282 78)⟩,⟨Z1363,(R Z4807 u72 72),Z1363,Z1363⟩,⟨(R u109 Z2110 109),Z5671,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2869,Z6836,Z2869,Z2869⟩⟩,⟨⟨(R u76 Z541 76),(R Z4012 u72 72),(R Z7836 u64 64),(R u76 Z541 76)⟩,⟨(R u29 Z1502 29),(R (R Z4894 u72 72) u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z5812,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨(R u60 Z3008 60),(R Z7108 u24 24),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R Z984 u84 84),Z4414,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1799,(R Z5420 u96 96),Z1799,Z1799⟩,⟨(R u49 Z2532 49),Z6196,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3244,(R Z7337 u24 24),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3575,(R Z7612 u108 108),(R u1 Z103 1)⟩,⟨Z1200,Z4652,Z1200,Z1200⟩,⟨Z1971,(R Z5580 u112 112),Z1971,Z1971⟩,⟨Z2773,(R Z6640 u108 108),Z2773,Z2773⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3813,(R Z7722 u64 64),(R (R Z347 u72 72) u79 79)⟩,⟨Z1395,(R Z4826 u72 72),Z1395,Z1395⟩,⟨Z2160,(R Z5710 u96 96),Z2160,Z2160⟩,⟨Z2885,(R Z6873 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4036 u72 72),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1564 29),(R Z5339 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2334 45),(R Z5865 u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3048 u124 124),(R Z7138 u108 108),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z1042,(R Z4470 u96 96),Z1042,Z1042⟩,⟨Z1825,(R Z5443 u96 96),Z1825,Z1825⟩,⟨(R u49 Z2586 49),(R Z6400 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7494 u108 108),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R Z7539 u108 108),(R u65 Z20 65)⟩,⟨(R Z1119 u24 24),(R Z4531 u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1854,Z5490,Z1854,Z1854⟩,⟨(R u60 Z2645 60),(R Z6476 u24 24),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z164,Z3642,(R (R Z7645 u24 24) u108 108),Z164⟩,⟨Z1321,(R Z4704 u112 112),Z1321,Z1321⟩,⟨(R u39 Z2034 39),Z5619,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2802,(R Z6719 u24 24),Z2802,Z2802⟩⟩,⟨⟨Z469,Z3873,(R Z7769 u108 108),Z469⟩,⟨(R u60 Z1426 60),(R (R Z4852 u72 72) u96 96),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2210 u47 47),(R (R Z5743 u96 96) u112 112),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u60 Z2949 60),(R Z7015 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z883,(R (R Z4294 u84 84) u112 112),Z883,Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5371 u84 84) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2497 49),Z6036,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7232 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3427,(R Z7569 u24 24),(R u1 Z37 1)⟩,⟨Z1145,Z4556,Z1145,Z1145⟩,⟨(R u109 Z1905 109),Z5525,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),Z6536,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3715,(R (R Z7668 u24 24) u108 108),(R Z244 u77 77)⟩,⟨Z1348,(R (R Z4793 u72 72) u84 84),Z1348,Z1348⟩,⟨Z2050,Z5649,Z2050,Z2050⟩,⟨(R Z2839 u103 103),(R Z6817 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u76 Z500 76),(R Z3990 u72 72),(R Z7811 u64 64),(R u76 Z500 76)⟩,⟨(R u93 Z1485 93),(R Z4872 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2245 60),Z5788,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z2995 u124 124),(R Z7083 u24 24),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z936,Z4363,Z936,Z936⟩,⟨Z1752,(R (R Z5398 u84 84) u112 112),Z1752,Z1752⟩,⟨(R u113 Z2519 113),Z6128,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3197,Z7324,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3514,(R Z7590 u108 108),(R u65 Z69 65)⟩,⟨Z1182,(R Z4604 u112 112),Z1182,Z1182⟩,⟨Z1948,(R Z5554 u112 112),Z1948,Z1948⟩,⟨Z2752,Z6596,Z2752,Z2752⟩⟩,⟨⟨(R u78 Z293 78),Z3763,Z7697,(R u78 Z293 78)⟩,⟨Z1374,(R Z4812 u72 72),Z1374,Z1374⟩,⟨(R u109 Z2122 109),Z5676,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2873,(R Z6841 u108 108),Z2873,Z2873⟩⟩,⟨⟨(R u76 Z548 76),(R Z4022 u72 72),(R Z7848 u64 64),(R u76 Z548 76)⟩,⟨(R u29 Z1509 29),(R Z4900 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2316 109),Z5842,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3015,(R Z7112 u24 24),Z3015,Z3015⟩⟩,⟨⟨Z991,(R Z4426 u96 96),Z991,Z991⟩,⟨(R Z1812 u103 103),Z5427,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2552 113),Z6212,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3254,(R (R Z7342 u24 24) u64 64),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,Z7618,(R u65 Z117 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4667,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1975,(R Z5587 u96 96),Z1975,Z1975⟩,⟨Z2777,Z6656,Z2777,Z2777⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3824,Z7730,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1404,(R Z4832 u72 72),Z1404,Z1404⟩,⟨Z2179,(R Z5716 u96 96),Z2179,Z2179⟩,⟨Z2889,(R Z6900 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4044 u72 72),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1568 29),(R Z5345 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2361 109),Z5960,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u60 Z3054 60),(R Z7145 u108 108),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u93 Z1070 93),Z4491,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1829,Z5448,Z1829,Z1829⟩,⟨(R u49 Z2590 49),Z6416,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3319,(R Z7503 u24 24),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,Z7543,(R u65 Z24 65)⟩,⟨Z1127,(R (R Z4535 u96 96) u112 112),Z1127,Z1127⟩,⟨Z1863,Z5497,Z1863,Z1863⟩,⟨Z2660,(R (R Z6492 u24 24) u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u76 Z176 76),Z3651,(R (R Z7653 u24 24) u108 108),(R u76 Z176 76)⟩,⟨Z1329,Z4714,Z1329,Z1329⟩,⟨(R u39 Z2038 39),Z5624,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2815,Z6793,Z2815,Z2815⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z3877,(R (R Z7781 u64 64) u108 108),(R (R Z482 u12 12) u14 14)⟩,⟨(R u76 Z1442 76),(R (R Z4857 u72 72) u96 96),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2230,(R Z5749 u96 96),Z2230,Z2230⟩,⟨(R u60 Z2962 60),Z7029,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z904,(R Z4311 u84 84),Z904,Z904⟩,⟨Z1712,(R Z5376 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2507 113),Z6064,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7242,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3464,(R Z7575 u24 24),(R u1 Z41 1)⟩,⟨Z1160,Z4576,Z1160,Z1160⟩,⟨Z1924,(R Z5532 u96 96),Z1924,Z1924⟩,⟨Z2731,Z6548,Z2731,Z2731⟩⟩,⟨⟨Z257,Z3726,(R Z7675 u24 24),Z257⟩,⟨Z1353,(R (R Z4798 u72 72) u84 84),Z1353,Z1353⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5656 u96 96),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2846,(R Z6823 u24 24),Z2846,Z2846⟩⟩,⟨⟨(R u78 Z504 78),(R Z3998 u72 72),(R (R Z7822 u64 64) u108 108),(R u78 Z504 78)⟩,⟨(R u93 Z1490 93),(R (R Z4884 u72 72) u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2254 60),Z5800,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z2999,Z7096,Z2999,Z2999⟩⟩,⟨⟨Z959,(R Z4377 u96 96),Z959,Z959⟩,⟨Z1756,(R (R Z5403 u84 84) u112 112),Z1756,Z1756⟩,⟨(R u49 Z2524 49),Z6140,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3207,Z7329,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z88,Z3536,Z7599,Z88⟩,⟨Z1187,Z4608,Z1187,Z1187⟩,⟨Z1957,Z5566,Z1957,Z1957⟩,⟨Z2762,Z6608,Z2762,Z2762⟩⟩,⟨⟨(R u15 Z305 15),Z3769,Z7709,(R u15 Z305 15)⟩,⟨Z1382,(R Z4816 u72 72),Z1382,Z1382⟩,⟨Z2145,Z5691,Z2145,Z2145⟩,⟨Z2877,(R Z6849 u108 108),Z2877,Z2877⟩⟩,⟨⟨(R u76 Z593 76),(R Z4027 u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5320 u84 84),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2322 109),Z5848,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3038,(R Z7116 u24 24),Z3038,Z3038⟩⟩,⟨⟨Z998,Z4442,Z998,Z998⟩,⟨(R Z1817 u103 103),Z5433,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2556 113),Z6228,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3260,(R Z7381 u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,(R Z7631 u64 64),(R u65 Z127 65)⟩,⟨Z1254,(R Z4675 u112 112),Z1254,Z1254⟩,⟨(R u39 Z1984 39),Z5596,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2781,(R Z6672 u64 64),Z2781,Z2781⟩⟩,⟨⟨Z366,Z3830,(R Z7734 u108 108),Z366⟩,⟨Z1409,(R Z4837 u72 72),Z1409,Z1409⟩,⟨(R Z2184 u108 108),(R Z5721 u96 96),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2893,(R Z6959 u24 24),Z2893,Z2893⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R Z4048 u72 72),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1594 93),(R Z5353 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5988,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u60 Z3061 60),(R (R Z7157 u64 64) u108 108),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u93 Z1083 93),Z4507,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1833,(R Z5457 u96 96),Z1833,Z1833⟩,⟨(R u113 Z2604 113),Z6432,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3324,(R Z7509 u24 24),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3395,(R Z7547 u108 108),(R u65 Z28 65)⟩,⟨Z1134,(R Z4545 u96 96),Z1134,Z1134⟩,⟨(R Z1868 u108 108),(R Z5502 u112 112),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2677 u84 84),Z6504,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u1 Z195 1),Z3680,(R (R Z7659 u24 24) u64 64),(R u1 Z195 1)⟩,⟨Z1335,Z4732,Z1335,Z1335⟩,⟨Z2042,Z5637,Z2042,Z2042⟩,⟨Z2822,(R Z6799 u108 108),Z2822,Z2822⟩⟩,⟨⟨(R u76 Z488 76),Z3881,(R Z7799 u108 108),(R u76 Z488 76)⟩,⟨(R u29 Z1470 29),(R Z4862 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2234,Z5759,Z2234,Z2234⟩,⟨Z2979,(R Z7056 u24 24),Z2979,Z2979⟩⟩,⟨⟨Z926,(R Z4328 u96 96),Z926,Z926⟩,⟨Z1733,(R Z5381 u84 84),Z1733,Z1733⟩,⟨(R u113 Z2511 113),Z6080,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3158,Z7285,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3493,Z7579,(R u1 Z45 1)⟩,⟨(R Z1171 u24 24),Z4588,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1936,(R (R Z5537 u96 96) u112 112),Z1936,Z1936⟩,⟨Z2738,Z6564,Z2738,Z2738⟩⟩,⟨⟨(R Z268 u14 14),Z3738,(R (R Z7681 u24 24) u64 64),(R Z268 u14 14)⟩,⟨Z1357,(R (R Z4802 u72 72) u96 96),Z1357,Z1357⟩,⟨Z2083,(R Z5661 u96 96),Z2083,Z2083⟩,⟨(R (R Z2865 u24 24) u64 64),Z6830,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4006 u72 72) u96 96),(R Z7830 u108 108),(R u15 Z529 15)⟩,⟨(R u93 Z1497 93),(R (R Z4889 u72 72) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2298 45),Z5805,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3004 60),Z7101,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨Z980,(R Z4401 u112 112),Z980,Z980⟩,⟨Z1763,(R (R Z5411 u84 84) u112 112),Z1763,Z1763⟩,⟨(R u49 Z2528 49),Z6160,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7333 u24 24),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3563,Z7606,(R u1 Z92 1)⟩,⟨Z1196,Z4618,Z1196,Z1196⟩,⟨Z1963,Z5571,Z1963,Z1963⟩,⟨Z2769,Z6624,Z2769,Z2769⟩⟩,⟨⟨(R u15 Z314 15),Z3799,(R Z7715 u108 108),(R u15 Z314 15)⟩,⟨Z1390,(R (R Z4821 u72 72) u112 112),Z1390,Z1390⟩,⟨Z2156,(R Z5700 u112 112),Z2156,Z2156⟩,⟨Z2881,Z6857,Z2881,Z2881⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4031 u72 72) u112 112),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1554 29),(R (R Z5329 u84 84) u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2329,(R Z5855 u112 112),Z2329,Z2329⟩,⟨Z3044,(R Z7121 u108 108),Z3044,Z3044⟩⟩,⟨⟨Z1005,(R Z4452 u112 112),Z1005,Z1005⟩,⟨Z1821,(R Z5438 u112 112),Z1821,Z1821⟩,⟨Z2575,(R Z6268 u108 108),Z2575,Z2575⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7397 u64 64),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨Z139,Z3619,(R (R Z7636 u24 24) u108 108),Z139⟩,⟨(R u93 Z1286 93),Z4688,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1996 39),(R Z5602 u96 96),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2785,Z6684,Z2785,Z2785⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3858,Z7742,(R (R Z379 u16 16) u24 24)⟩,⟨Z1413,(R Z4842 u72 72),Z1413,Z1413⟩,⟨(R Z2188 u108 108),(R (R Z5733 u96 96) u112 112),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2927 113),(R (R Z6975 u24 24) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4270 u84 84) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5361 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6004 u108 108),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨(R u60 Z3068 60),(R Z7171 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z1101,(R Z4518 u96 96),Z1101,Z1101⟩,⟨Z1837,(R Z5462 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2614 113),(R Z6448 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3333,Z7516,Z3333,Z3333⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39382 ok39382)
