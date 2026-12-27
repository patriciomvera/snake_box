import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s35639 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7986815065) (lf 7231916401692590342182) (lf 57349)) (node (lf 11611185285) (lf 878297596391964716) (lf 11611185285) (lf 11611185285)) (node (lf 4228309039) (lf 8265060175009817395246) (lf 4228309039) (lf 4228309039)) (node (lf 123159866687688) (lf 7674737324360576057356) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 4899086345) (lf 3211535) (lf 9076734929752535203888) (lf 4899086345)) (node (lf 130304007577771) (lf 123151745450051) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933166964805) (lf 8855401031261475225664) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990887) (lf 9076734911060837531662) (lf 1990887) (lf 1990887))) (node (node (lf 1433743) (lf 3227975) (lf 8707800059272789360708) (lf 1433743)) (node (lf 12953460909) (lf 7896071233846752313360) (lf 12953460909) (lf 12953460909)) (node (lf 100344827939107644646129676) (lf 7969660047360073564168) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 109412288176133265261412394) (lf 9076843000750429503508) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 14429905047) (lf 3178869) (lf 1153049062452035672) (lf 14429905047)) (node (lf 135802102669463) (lf 8855355975473992138780) (lf 135802102669463) (lf 135802102669463)) (node (lf 132506252353737) (lf 7969930263337716285448) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510992464) (lf 8781397866791225835556) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 1597579) (lf 16443613373) (lf 1153029267886997542) (lf 1597579)) (node (lf 12282290311) (lf 1008901984982138926) (lf 12282290311) (lf 12282290311)) (node (lf 11806208975238779568176) (lf 7527136372163099492404) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1007691) (lf 6124994650483552600078) (lf 1007691) (lf 1007691))) (node (node (lf 1155085) (lf 3227943) (lf 7674728341350577111096) (lf 1155085)) (node (lf 1433647) (lf 6715317483540607893520) (lf 1433647) (lf 1433647)) (node (lf 48933703852041) (lf 1144037459110920276) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693637) (lf 6125057704176870785044) (lf 7315693637) (lf 7315693637))) (node (node (lf 44533509398541) (lf 3342673) (lf 1153051260133146692) (lf 44533509398541)) (node (lf 12148170899) (lf 1143993478645710864) (lf 12148170899) (lf 12148170899)) (node (lf 8117504253868195217548) (lf 7305649318299359805448) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057873069) (lf 8781388851895389683734) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3825377289) (lf 3441023) (lf 1153056760375722092) (lf 3825377289)) (node (lf 3825655861) (lf 7084360466799689891884) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726248130400632900) (lf 9003074032256896827400) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856689) (lf 7305739405685070168100) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 11074084997) (lf 1153061708850118846) (lf 1153049059096592422) (lf 11074084997)) (node (lf 11879620745) (lf 963870381587324982) (lf 11879620745) (lf 11879620745)) (node (lf 1728707) (lf 9371810780636921724982) (lf 1728707) (lf 1728707)) (node (lf 15101304989) (lf 7231871352502177021966) (lf 15101304989) (lf 15101304989))) (node (node (lf 95118293082253) (lf 3195187) (lf 8707800052675719594040) (lf 95118293082253)) (node (lf 105015105872015) (lf 7895981161854204739600) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311039013061) (lf 1108015258624950299) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449944167) (lf 9002803822876323872788) (lf 7449944167) (lf 7449944167))) (node (node (lf 936828446616682632) (lf 3490139) (lf 1153040265150922822) (lf 936828446616682632)) (node (lf 93091568025198314593337364) (lf 9371720694350722990108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130855844003982) (lf 7231916385199915925512) (lf 130855844003982) (lf 130855844003982)) (node (lf 69826572574767) (lf 9076626829067826954262) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 120958896808084) (lf 79170474893328) (lf 120958896808084) (lf 120958896808084)) (node (lf 516147) (lf 8855337969871575646252) (lf 516147) (lf 516147)) (node (lf 119311441748167) (lf 1153003977374351372) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662515) (lf 9076680879959936892964) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4764852231) (lf 3187075) (lf 7674728336952530599984) (lf 4764852231)) (node (lf 3154485291) (lf 1080969471201927232) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504451858498) (lf 7527172407557188288576) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 140752589652184) (lf 7674728318260832927758) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 9961448974183116652550) (lf 3522875) (lf 9003074058645175894072) (lf 9961448974183116652550)) (node (lf 62126769446957) (lf 810727103401459728) (lf 62126769446957) (lf 62126769446957)) (node (lf 1663051) (lf 7231763262812585050120) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 7674737328758622568468) (lf 16577781959) (lf 16577781959))) (node (node (lf 46732801187861) (lf 3359083) (lf 1153040265822011472) (lf 46732801187861)) (node (lf 1499191) (lf 7379517370382741323804) (lf 1499191) (lf 1499191)) (node (lf 12396716473473078722576) (lf 7674728314962298044424) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17114718443) (lf 9076770944255903072278) (lf 17114718443) (lf 17114718443))) (node (node (lf 794641) (lf 864780749122306076) (lf 794641) (lf 794641)) (node (lf 4094074909) (lf 7084369475098456277038) (lf 4094074909) (lf 4094074909)) (node (lf 53332287348821) (lf 7969786150348663422988) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798679) (lf 1153035864822644772) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 77978150488493595035746308) (lf 7852597305) (lf 1153018272770555942) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 963864884029186092) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 1008901980485746734) (lf 12953575599) (lf 12953575599)) (node (lf 123159866687688) (lf 7969930265536739541004) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 13490004103) (lf 3375389) (lf 8781623053369664536624) (lf 13490004103)) (node (lf 130304007577765) (lf 1008923970718318659) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874311) (lf 9372026958916594040896) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925315) (lf 8781623034677966864398) (lf 1925315) (lf 1925315))) (node (node (lf 44531361898509) (lf 3408201) (lf 1153035866970128452) (lf 44531361898509)) (node (lf 132504104607917) (lf 900799095949033488) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912724082829) (lf 1153002877594271752) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 9076870022348193775636) (lf 16040943819) (lf 16040943819))) (node (node (lf 1543675913) (lf 3375481) (lf 9076870059731589120088) (lf 1543675913)) (node (lf 135802505322663) (lf 8265105201110486532124) (lf 135802505322663) (lf 135802505322663)) (node (lf 8855446076609772716176) (lf 9002947931467330224136) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192107241) (lf 6789194542823244169252) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1089541) (lf 140753327849660) (lf 8707755006783841157158) (lf 1089541)) (node (lf 8486322024707295297670) (lf 1080971124630487086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9445602264933595545776) (lf 8855301945472603127860) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1810635) (lf 6493992582353198022670) (lf 1810635) (lf 1810635))) (node (node (lf 42334217805837) (lf 3375405) (lf 8781532985775163473976) (lf 42334217805837)) (node (lf 25841409253391) (lf 702640712344371216) (lf 25841409253391) (lf 25841409253391)) (node (lf 99135164195684672269221896) (lf 882780298318929928) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6778560549) (lf 7674584206371291693076) (lf 6778560549) (lf 6778560549))) (node (node (lf 5436219409) (lf 3473749) (lf 7969930297422576746566) (lf 5436219409)) (node (lf 16308920467) (lf 8855446040869469945872) (lf 16308920467) (lf 16308920467)) (node (lf 14027415751) (lf 8781388844198808289288) (lf 14027415751) (lf 14027415751)) (node (lf 16175177957) (lf 7305658333195195957270) (lf 16175177957) (lf 16175177957))) (node (node (lf 729097) (lf 734172510832263184) (lf 729097) (lf 729097)) (node (lf 4362543157) (lf 7527091331768779194412) (lf 4362543157) (lf 4362543157)) (node (lf 102762974726248130400518164) (lf 9076870015751124008968) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141303419314353) (lf 8707691955289546227748) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 13221601413) (lf 17249067249) (lf 1153052357631524902) (lf 13221601413)) (node (lf 15637717129) (lf 1080963977066709046) (lf 15637717129) (lf 15637717129)) (node (lf 97926681079912863791333380) (lf 8855337975369133785142) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338135) (lf 6789194530728616263694) (lf 6510338135) (lf 6510338135))) (node (node (lf 112710479093893) (lf 3506485) (lf 1153035866164822072) (lf 112710479093893)) (node (lf 8781442908838841073806) (lf 6715398548333900709904) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119310502109321) (lf 6493884492663606050824) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927751) (lf 7969822183543728963604) (lf 7449927751) (lf 7449927751))) (node (node (lf 936845489248239752) (lf 3440993) (lf 9003074066341757288518) (lf 936845489248239752)) (node (lf 134702322573461) (lf 7527055294175667142684) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750395977) (lf 8560081958509419560968) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503584177088541573166) (lf 7969876227838769135638) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 12751913102) (lf 1008913528579162128) (lf 12751913102) (lf 12751913102)) (node (lf 1564861) (lf 9371864818334892130348) (lf 1564861) (lf 1564861)) (node (lf 119311441649815) (lf 7231862344203410636812) (lf 119311441649815) (lf 119311441649815)) (node (lf 1108019665060905138) (lf 8560181053094384680996) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9002893910262034235440) (lf 9597689991)) (node (lf 15772000427) (lf 918844280247222339) (lf 15772000427) (lf 15772000427)) (node (lf 12027736550504384708614) (lf 8855337980866691924032) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 876645) (lf 9002893891570336563214) (lf 876645) (lf 876645))) (node (node (lf 9731956875) (lf 3440961) (lf 1153052358839484472) (lf 9731956875)) (node (lf 11216124835161333678124) (lf 9371756716550672252944) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1925323) (lf 8707502788712033533960) (lf 1925323) (lf 1925323)) (node (lf 1908841) (lf 1153030366190682132) (lf 1908841) (lf 1908841))) (node (node (lf 85771907383428) (lf 3162479) (lf 9076843033735778336848) (lf 85771907383428)) (node (lf 30239992635415) (lf 7379562406379015110684) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948557) (lf 8781532959386884407304) (lf 16174948557) (lf 16174948557)) (node (lf 9372026984762366017710) (lf 1153049058022850582) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 352291) (lf 85767544659996) (lf 352291) (lf 352291)) (node (lf 12953559197) (lf 8855256906177794457646) (lf 12953559197) (lf 12953559197)) (node (lf 6510288983) (lf 7231952416195958210572) (lf 6510288983) (lf 6510288983)) (node (lf 140204310421687) (lf 9002983975657512042532) (lf 140204310421687) (lf 140204310421687))))) (node (node (node (node (lf 1335429) (lf 1693418338862694456) (lf 1153022670817132582) (lf 1335429)) (node (lf 10846928735012479320070) (lf 1080958476085649452) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1564855) (lf 8855401021365870575662) (lf 1564855) (lf 1564855)) (node (lf 761931) (lf 8560262104693537964044) (lf 761931) (lf 761931))) (node (node (lf 13490069641) (lf 3522845) (lf 9076843016143592292400) (lf 13490069641)) (node (lf 130304812884133) (lf 1080987068958376032) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259986953) (lf 9371954905720602493000) (lf 57729259986953) (lf 57729259986953)) (node (lf 1597603) (lf 9076842997451894620174) (lf 1597603) (lf 1597603))) (node (node (lf 3288473615) (lf 3539273) (lf 9002983993249698086980) (lf 3288473615)) (node (lf 16174686353) (lf 9371846788543219826704) (lf 16174686353) (lf 16174686353)) (node (lf 114912724033677) (lf 7674521149379438624776) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 6125057705276382412822) (lf 1941613) (lf 1941613))) (node (node (lf 466967) (lf 3506553) (lf 9003074085033454960744) (lf 466967)) (node (lf 9076653869361651925158) (lf 9372026939125384740892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309215443) (lf 8707836055084459556872) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363561) (lf 7969786163542802956324) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 4630585349) (lf 14093884496544902529086) (lf 8707800042780114944038) (lf 4630585349)) (node (lf 15637733541) (lf 900818886352986164) (lf 15637733541) (lf 15637733541)) (node (lf 1153027620096901296) (lf 8855446060660679245876) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6510321749) (lf 7674584203072756809742) (lf 6510321749) (lf 6510321749))) (node (node (lf 86321394720907) (lf 3506477) (lf 7674737348549831868472) (lf 86321394720907)) (node (lf 91277957943850287122169894) (lf 9371648630159615164432) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119310502125765) (lf 738671711003901972) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241445) (lf 9076536755975767752724) (lf 15638241445) (lf 15638241445))) (node (node (lf 97316511015049) (lf 3408215) (lf 9002947965552190685254) (lf 97316511015049)) (node (lf 31339638579221) (lf 6641602571436743295004) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027382927) (lf 7231871349203642138632) (lf 14027382927) (lf 14027382927)) (node (lf 16175177901) (lf 7674638250666331865110) (lf 16175177901) (lf 16175177901))) (node (node (lf 237595) (lf 783715955024183312) (lf 237595) (lf 237595)) (node (lf 106115288719541) (lf 8855256905078282829868) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426915254295) (lf 6051198665889813790732) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445818464107209818288) (lf 1153022670682914852) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 7231862348606289805445) (lf 141304358904001) (lf 7969822198936891752496) (lf 7231862348606289805445)) (node (lf 15637880969) (lf 105564055699520) (lf 15637880969) (lf 15637880969)) (node (lf 112713432342661) (lf 8855355989767643299894) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510288977) (lf 9076590795872761413646) (lf 6510288977) (lf 6510288977))) (node (node (lf 7526974222789667537028) (lf 3424567) (lf 9076770962947600744504) (lf 7526974222789667537028)) (node (lf 1450033) (lf 783705505637187600) (lf 1450033) (lf 1450033)) (node (lf 128107132035209) (lf 7674476113383164837896) (lf 128107132035209) (lf 128107132035209)) (node (lf 6912794663) (lf 9076626827968315326484) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161191059) (lf 3162467) (lf 1153052359779008582) (lf 14161191059)) (node (lf 134702591025301) (lf 8855220867485170778140) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750395921) (lf 7231952413996934955016) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194347) (lf 9076680872263355498518) (lf 16175194347) (lf 16175194347))) (node (node (lf 12751913102) (lf 1144003925214478352) (lf 12751913102) (lf 12751913102)) (node (lf 1564843) (lf 8855446056262632734764) (lf 1564843) (lf 1564843)) (node (lf 135804116164759) (lf 8560027917512914272268) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852433461) (lf 9076689887159191650340) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 10134610055) (lf 3227913) (lf 8560181059691454447664) (lf 10134610055)) (node (lf 1417261) (lf 1080973869248479299) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 8265060184905422045248) (lf 127008023060679) (lf 127008023060679)) (node (lf 876579) (lf 8560181040999756775438) (lf 876579) (lf 876579))) (node (node (lf 11745239183) (lf 3547567) (lf 7969885260326791331908) (lf 11745239183)) (node (lf 11879702701) (lf 819734302656217104) (lf 11879702701) (lf 11879702701)) (node (lf 59928820162629) (lf 1152999579059339272) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282160193960349040712) (lf 9002947938064399990804) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1237015) (lf 3342703) (lf 9076861048134287851600) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 8265006121918684200988) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027399313) (lf 7674737322161552801800) (lf 14027399313) (lf 14027399313)) (node (lf 62129856946225) (lf 1153056754604359702) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1400995) (lf 1008913529384468508) (lf 1400995) (lf 1400995)) (node (lf 1548469) (lf 864786791604420654) (lf 1548469) (lf 1548469)) (node (lf 6510288981) (lf 8707691942095406694412) (lf 6510288981) (lf 6510288981)) (node (lf 1144050111280365782) (lf 8781695104366632828964) (lf 1144050111280365782) (lf 1144050111280365782))))) (node (node (node (node (lf 1335431) (lf 17248985325) (lf 8707745999584586399782) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 864786790463569966) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 2089151) (lf 7084369478396991160372) (lf 2089151) (lf 2089151)) (node (lf 778315) (lf 9076861010750892507148) (lf 778315) (lf 778315))) (node (node (lf 11476770955) (lf 3309861) (lf 1153052358302613552) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 1144046255204073539) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745221) (lf 9371954907919625748556) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852597349) (lf 7969669061156398088212) (lf 7852597349) (lf 7852597349))) (node (node (lf 26939175837705) (lf 3490125) (lf 9076843027138708570180) (lf 26939175837705)) (node (lf 3691421747) (lf 9371864802941729341456) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629957) (lf 6125057697579801018376) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722466349) (lf 7305649325995941199894) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5973155863) (lf 3416479) (lf 1153055660595642472) (lf 5973155863)) (node (lf 9076653868811560468630) (lf 7895990184446622285868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 46734814781461) (lf 1153040260990173192) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419363505) (lf 9002803831672416895012) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 4630683653) (lf 141304358953199) (lf 8781623047872106397734) (lf 4630683653)) (node (lf 12416508041) (lf 864791194952532022) (lf 12416508041) (lf 12416508041)) (node (lf 680003) (lf 864791189650931766) (lf 680003) (lf 680003)) (node (lf 6241820701) (lf 9002749776382260445198) (lf 6241820701) (lf 6241820701))) (node (node (lf 112710479093899) (lf 3178801) (lf 9076689898154307928120) (lf 112710479093899)) (node (lf 131404458762415) (lf 7084324422609508073488) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912455614601) (lf 1107986671322202139) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 7305703368091958116372) (lf 16443547845) (lf 16443547845))) (node (node (lf 114908697043081) (lf 3539287) (lf 8707836089169320017990) (lf 114908697043081)) (node (lf 64325255864341) (lf 774704903452196892) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040681615) (lf 8781397851398063046664) (lf 16040681615) (lf 16040681615)) (node (lf 15906480301) (lf 7231952421693516349462) (lf 15906480301) (lf 15906480301))) (node (node (lf 103914386137229) (lf 864780748316999696) (lf 103914386137229) (lf 103914386137229)) (node (lf 105565532897460) (lf 8855301941074556616748) (lf 105565532897460) (lf 105565532897460)) (node (lf 103367511432038939215151126) (lf 8707529812508821061644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896947) (lf 8560172045895129923620) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 2617319431) (lf 17248821441) (lf 9002839867066505691184) (lf 2617319431)) (node (lf 1044936279761125512) (lf 1008911880586788928) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1026930679425286276) (lf 8855401025763917086774) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141302345474257) (lf 7674674275065304383502) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 7527046286980976582788) (lf 3391803) (lf 9003056044246666379320) (lf 7527046286980976582788)) (node (lf 35737416622097) (lf 9371729694952907980816) (lf 35737416622097) (lf 35737416622097)) (node (lf 8560226109437932765320) (lf 5460875831733246869512) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 7969876226739257507860) (lf 15638257831) (lf 15638257831))) (node (node (lf 1220629) (lf 3211625) (lf 8707836094666878156880) (lf 1220629)) (node (lf 9002857885867424759956) (lf 810733700471226396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62128917192721) (lf 8560117987306438590472) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192058031) (lf 1153030366324899862) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 4362313745) (lf 783715955829489692) (lf 4362313745) (lf 4362313745)) (node (lf 4362575925) (lf 7896017207143898185774) (lf 4362575925) (lf 4362575925)) (node (lf 1108004270019068054) (lf 7674593209172499939340) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 134706416615604) (lf 8707800041680603316260) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 13355901063) (lf 3195149) (lf 8560226095687728234544) (lf 13355901063)) (node (lf 59926403915789) (lf 1008918473160097859) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503777927) (lf 1008911876090396736) (lf 15503777927) (lf 15503777927)) (node (lf 1990885) (lf 8560226076996030562318) (lf 1990885) (lf 1990885))) (node (node (lf 11745222795) (lf 3293509) (lf 9076689904751377694788) (lf 11745222795)) (node (lf 12953460911) (lf 9371765723749927010320) (lf 12953460911) (lf 12953460911)) (node (lf 100344827939109294114947140) (lf 6789068426640514777096) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175145161) (lf 9076770943156391444500) (lf 16175145161) (lf 16175145161))) (node (node (lf 14429642899) (lf 3457393) (lf 1153056758496673872) (lf 14429642899)) (node (lf 101717107957911) (lf 8855337961075482624028) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085556937) (lf 8781541966586139164680) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722695761) (lf 7305658340891777351716) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10773348927599370608674) (lf 1144003926019784732) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1564735) (lf 9371810776238875213870) (lf 1564735) (lf 1564735)) (node (lf 6510288969) (lf 7674728317161321299980) (lf 6510288969) (lf 6510288969)) (node (lf 1144050110474928310) (lf 9076861023945032040484) (lf 1144050110474928310) (lf 1144050110474928310)))))) (node (node (node (node (node (lf 90117) (lf 7986815033) (lf 7674638259462424887334) (lf 90117)) (node (lf 12148056197) (lf 864785697394393132) (lf 12148056197) (lf 12148056197)) (node (lf 8523341879) (lf 8855355985369596788782) (lf 8523341879) (lf 8523341879)) (node (lf 123159866687688) (lf 7969885229540465754124) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 9740205138888510980100) (lf 3244303) (lf 1153035865627951152) (lf 9740205138888510980100)) (node (lf 130303739125925) (lf 123158389325908) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259987013) (lf 9371909865326282195008) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892547) (lf 1153035863346249742) (lf 1892547) (lf 1892547))) (node (node (lf 1187857) (lf 3293511) (lf 8781587035567761784900) (lf 1187857)) (node (lf 11879686289) (lf 8265006115321614434320) (lf 11879686289) (lf 11879686289)) (node (lf 100344827939109294114897932) (lf 8559955857719852957704) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 1153049057888632852) (lf 16040960235) (lf 16040960235))) (node (node (lf 118209782145159) (lf 3195253) (lf 9003074076237361938520) (lf 118209782145159)) (node (lf 100617327796375) (lf 9371864809538799108124) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709085524113) (lf 8560226073697495678984) (lf 123709085524113) (lf 123709085524113)) (node (lf 13577312605488510795824) (lf 9002758795676143108132) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 1335443) (lf 140753864851676) (lf 7674737338654227218470) (lf 1335443)) (node (lf 15503646887) (lf 1008913530592428078) (lf 15503646887) (lf 15503646887)) (node (lf 141300197728433) (lf 864790090139303988) (lf 141300197728433) (lf 141300197728433)) (node (lf 614427) (lf 8707538820807587446798) (lf 614427) (lf 614427))) (node (node (lf 24740957921293) (lf 3260711) (lf 7969876246530466807864) (lf 24740957921293)) (node (lf 26941189316623) (lf 7084252365015470014480) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874249) (lf 1144046255204073556) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693605) (lf 6493992585651732906004) (lf 7315693605) (lf 7315693605))) (node (node (lf 3288473609) (lf 3375445) (lf 9076870048736472842308) (lf 3288473609)) (node (lf 16308936883) (lf 8265105194513416765456) (lf 16308936883) (lf 16308936883)) (node (lf 8707800064226900869260) (lf 7674584199774221926408) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726093) (lf 9076536757075279380502) (lf 15906726093) (lf 15906726093))) (node (node (lf 5972860937) (lf 3473791) (lf 1153056760912593012) (lf 5972860937)) (node (lf 4362543159) (lf 7527082324569524437036) (lf 4362543159) (lf 4362543159)) (node (lf 102762089264516544363790356) (lf 9076861008551869251592) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419347153) (lf 7674674287159932289060) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 13221568645) (lf 140754603131070) (lf 8781713119864653971494) (lf 13221568645)) (node (lf 15637815461) (lf 1008906383028650038) (lf 15637815461) (lf 15637815461)) (node (lf 1613893) (lf 900819986669961270) (lf 1613893) (lf 1613893)) (node (lf 1810637) (lf 7674593210272011567118) (lf 1810637) (lf 1810637))) (node (node (lf 112710479126669) (lf 3375413) (lf 8781587028970692018232) (lf 112710479126669)) (node (lf 131403384938639) (lf 8264916043329066860560) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035269) (lf 1108015258960576620) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274567) (lf 1153018271562596372) (lf 7047274567) (lf 7047274567))) (node (node (lf 7674638247921714299016) (lf 3318163) (lf 8707908146763358076998) (lf 7674638247921714299016)) (node (lf 101716973740197) (lf 6715398554930970476572) (lf 101716973740197) (lf 101716973740197)) (node (lf 130855843971214) (lf 7305703361494888349704) (lf 130855843971214) (lf 130855843971214)) (node (lf 69826438324271) (lf 1153022669743390742) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 120958896808076) (lf 963849490866397200) (lf 120958896808076) (lf 120958896808076)) (node (lf 516139) (lf 9371846803936382615596) (lf 516139) (lf 516139)) (node (lf 135804250415315) (lf 6125057699778824273932) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880275) (lf 1153029267752779812) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2617434119) (lf 3350935) (lf 7969876242132420296752) (lf 2617434119)) (node (lf 7181033515) (lf 1080971125838446656) (lf 7181033515) (lf 7181033515)) (node (lf 12027664485213765386246) (lf 900825484228100160) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 140752589652176) (lf 7969876223440722624526) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1215997189231337482) (lf 3350935) (lf 9076861034940148318264) (lf 1215997189231337482)) (node (lf 62125695672337) (lf 7896017190651223769104) (lf 62125695672337) (lf 62125695672337)) (node (lf 7181279307) (lf 7305550239107557474312) (lf 7181279307) (lf 7181279307)) (node (lf 16577781927) (lf 7969885233938512265236) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516339626131) (lf 3391851) (lf 8707908152260916215888) (lf 99516339626131)) (node (lf 31339772796967) (lf 7527091322972686172188) (lf 31339772796967) (lf 31339772796967)) (node (lf 101553901350691461164236816) (lf 7969876220142187741192) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114718439) (lf 1153040261929697302) (lf 17114718439) (lf 17114718439))) (node (node (lf 794689) (lf 864776894858919964) (lf 794689) (lf 794689)) (node (lf 4094009373) (lf 819750795330633774) (lf 4094009373) (lf 4094009373)) (node (lf 48934106603593) (lf 8707655913298387664908) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986667575) (lf 8560262117887677497380) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 1106053) (lf 7852466233) (lf 7231952430489609371686) (lf 1106053)) (node (lf 8412526040113556504708) (lf 1008900885470511148) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581247) (lf 1080959575597416494) (lf 1581247) (lf 1581247)) (node (lf 15034163400) (lf 8560226075896518934540) (lf 15034163400) (lf 15034163400))) (node (node (lf 9731907717) (lf 3440925) (lf 9002983982254581809200) (lf 9731907717)) (node (lf 103915728511117) (lf 1080981565829988419) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120453641) (lf 9371864833728054919240) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925283) (lf 9002983963562884136974) (lf 1925283) (lf 1925283))) (node (node (lf 1140973577) (lf 3424585) (lf 8560262135479863541828) (lf 1140973577)) (node (lf 132503030833297) (lf 7896107262643771342864) (lf 132503030833297) (lf 132503030833297)) (node (lf 130305886871749) (lf 6124994647185017716744) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 1153052356423565332) (lf 16040943787) (lf 16040943787))) (node (node (lf 3825393685) (lf 3408249) (lf 1153052360986968152) (lf 3825393685)) (node (lf 135802505322647) (lf 8855401011470265925660) (lf 135802505322647) (lf 135802505322647)) (node (lf 1728595) (lf 9076734907762302648328) (lf 1728595) (lf 1728595)) (node (lf 141303419363565) (lf 7231916400593078714404) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 872488965) (lf 134156258083004) (lf 1153030367398641702) (lf 872488965)) (node (lf 11879637157) (lf 1144009973803499566) (lf 11879637157) (lf 11879637157)) (node (lf 1153027620231151800) (lf 9371810779537410097204) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1728715) (lf 6789140487533087719438) (lf 1728715) (lf 1728715))) (node (node (lf 80999653353768227677749252) (lf 3391789) (lf 9002893914660080746552) (lf 80999653353768227677749252)) (node (lf 61026049810471) (lf 7895909104260166680592) (lf 61026049810471) (lf 61026049810471)) (node (lf 99135754491495030974873608) (lf 891787497707888648) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15906709733) (lf 7969732111551181389844) (lf 15906709733) (lf 15906709733))) (node (node (lf 79724190736521) (lf 3490133) (lf 8560226107782356140102) (lf 79724190736521)) (node (lf 8929043885775664726162) (lf 9371954874934276915216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040730827) (lf 9002749773083725561864) (lf 16040730827) (lf 16040730827)) (node (lf 132507057823949) (lf 1153012774138593302) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 729145) (lf 702640711203520528) (lf 729145) (lf 729145)) (node (lf 4362543157) (lf 819749695819005996) (lf 4362543157) (lf 4362543157)) (node (lf 1761367) (lf 1153052355618258952) (lf 1761367) (lf 1761367)) (node (lf 141303419117745) (lf 8781478931584518651940) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 11074183301) (lf 17249067233) (lf 7231952435987167510576) (lf 11074183301)) (node (lf 12416589961) (lf 900825483422752832) (lf 12416589961) (lf 12416589961)) (node (lf 97926681115941660810297348) (lf 9371846809433940754486) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8523620447) (lf 7674638246268285353998) (lf 8523620447) (lf 8523620447))) (node (node (lf 112711552835717) (lf 3522869) (lf 8560262128882793775160) (lf 112711552835717)) (node (lf 8781505959783715651726) (lf 7084333429808762830864) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128106595131529) (lf 6789032397843495747592) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 8560117993903508357140) (lf 7449927719) (lf 7449927719))) (node (node (lf 1204243) (lf 3473761) (lf 9076861042636729712710) (lf 1204243)) (node (lf 103916265447573) (lf 783712102706954268) (lf 103916265447573) (lf 103916265447573)) (node (lf 62127843418185) (lf 8707655911099364409352) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503584177088541540398) (lf 8560172038198548529174) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1228942) (lf 1080953530431176720) (lf 1228942) (lf 1228942)) (node (lf 1548467) (lf 1008900880974118956) (lf 1548467) (lf 1548467)) (node (lf 135804250415255) (lf 7305649320498383061004) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 8707755005684329529380) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 1153029268558086192) (lf 10134560903)) (node (lf 11745452171) (lf 109962102210632) (lf 11745452171) (lf 11745452171)) (node (lf 14430052551) (lf 9371846814931498893376) (lf 14430052551) (lf 14430052551)) (node (lf 827459) (lf 1153029266276384782) (lf 827459) (lf 827459))) (node (node (lf 9731956871) (lf 3473729) (lf 1153055657374416952) (lf 9731956871)) (node (lf 11216124826914795126800) (lf 7084369458605781860368) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1663115) (lf 8781289765007005958152) (lf 1663115) (lf 1663115)) (node (lf 7584161895) (lf 7969930269934786052116) (lf 7584161895) (lf 7584161895))) (node (node (lf 98966516703378) (lf 3211631) (lf 1153049061915164752) (lf 98966516703378)) (node (lf 65424633258023) (lf 7527136358968959959068) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027432081) (lf 9002893888271801679880) (lf 14027432081) (lf 14027432081)) (node (lf 1974385) (lf 9076861016248450646038) (lf 1974385) (lf 1974385))) (node (node (lf 417827) (lf 963856087936163868) (lf 417827) (lf 417827)) (node (lf 1581245) (lf 9371765740242601426990) (lf 1581245) (lf 1581245)) (node (lf 5973401673) (lf 7305739392490930634764) (lf 5973401673) (lf 5973401673)) (node (lf 140204310323415) (lf 9076770951952484466724) (lf 140204310323415) (lf 140204310323415))))) (node (node (node (node (lf 1597573) (lf 1693418338057388088) (lf 7305793449980110340134) (lf 1597573)) (node (lf 10847144912193109418018) (lf 1080971124496269356) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 17114325175) (lf 9371909855430677545006) (lf 17114325175) (lf 17114325175)) (node (lf 1007709) (lf 8707836057283482812428) (lf 1007709) (lf 1007709))) (node (node (lf 900799099506311300) (lf 3178789) (lf 1153049059767681072) (lf 900799099506311300)) (node (lf 130303739076749) (lf 1144037461594194016) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852101) (lf 8855401037858544992332) (lf 48933703852101) (lf 48933703852101)) (node (lf 8929278100447367282850) (lf 1153049057485979662) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5435957263) (lf 3391821) (lf 9076770969544670511172) (lf 5435957263)) (node (lf 132504104607889) (lf 918813494458548240) (lf 132504104607889) (lf 132504104607889)) (node (lf 130306960662733) (lf 7969669054559328321544) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129722712141) (lf 6493992586751244533782) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 729111) (lf 3539321) (lf 9076861061328427384936) (lf 729111)) (node (lf 9076653869361651925142) (lf 7084333445201925619756) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134419) (lf 8781623031379431981064) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074449) (lf 8560081973902582349860) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 2483134469) (lf 14093884496544902398014) (lf 8781587019075087368230) (lf 2483134469)) (node (lf 12416589991) (lf 918833285130903604) (lf 12416589991) (lf 12416589991)) (node (lf 565315) (lf 9372026952319524274228) (lf 565315) (lf 565315)) (node (lf 6510321741) (lf 7969732108252646506510) (lf 6510321741) (lf 6510321741))) (node (node (lf 95117487743115) (lf 3359023) (lf 7969885253729721565240) (lf 95117487743115)) (node (lf 91277957943850287122169870) (lf 6420241635954756255760) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595147973) (lf 792714906532446228) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 8560036929110215540756) (lf 16443613413) (lf 16443613413))) (node (node (lf 114908697059465) (lf 3424599) (lf 9076734941847163109446) (lf 114908697059465)) (node (lf 29140480991253) (lf 6715389547731715719196) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040730767) (lf 7305658325498614562824) (lf 16040730767) (lf 16040730767)) (node (lf 15906676941) (lf 7969786155846221561878) (lf 15906676941) (lf 15906676941))) (node (node (lf 1286173) (lf 783705504496336912) (lf 1286173) (lf 1286173)) (node (lf 12416639157) (lf 7379562415175108132908) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 6789068428839538032652) (lf 65426780905495) (lf 65426780905495)) (node (lf 1990771) (lf 7305793448880598712356) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1105927) (lf 141304358772929) (lf 8560118009296671146032) (lf 1105927)) (node (lf 828759099600830600) (lf 105558753960000) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1026932878649893058) (lf 9371864823832450269238) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 12986944728738600517712) (lf 1153018271159943182) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7527046280383705464964) (lf 3506487) (lf 1153040264211398712) (lf 7527046280383705464964)) (node (lf 35737416622125) (lf 7895990169053459496976) (lf 35737416622125) (lf 35737416622125)) (node (lf 128107668906121) (lf 7969624018563054534664) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 1153022669609173012) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013723795) (lf 3195235) (lf 1153055658313941062) (lf 12013723795)) (node (lf 134702322458773) (lf 9371729701549977747484) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843418129) (lf 7305739390291907379208) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192090799) (lf 1153029266813255702) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 237585) (lf 1143993478645571600) (lf 237585) (lf 237585)) (node (lf 1466539) (lf 9371954890327439704108) (lf 1466539) (lf 1466539)) (node (lf 135804116066455) (lf 8781388846397831544844) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724904574675183108148) (lf 1153030367264423972) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 11208351879) (lf 3293449) (lf 8707755012281399296048) (lf 11208351879)) (node (lf 26941055082509) (lf 1144024264971190339) (lf 26941055082509) (lf 26941055082509)) (node (lf 118210990497927) (lf 8855355995265201438784) (lf 118210990497927) (lf 118210990497927)) (node (lf 106994141370981130044981282) (lf 8707754993589701623822) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1187983) (lf 3178821) (lf 8560181070686570725444) (lf 1187983)) (node (lf 106114751783085) (lf 7896026197850478526480) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388872717) (lf 5534689829625983565832) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257865) (lf 1153035863748902932) (lf 15638257865) (lf 15638257865))) (node (node (lf 5838921751) (lf 3375473) (lf 1153051260938453072) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 8855301932278463594524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16175079633) (lf 7969885227341442498568) (lf 16175079633) (lf 16175079633)) (node (lf 62129856913489) (lf 6494001601647080685604) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1466531) (lf 1080953531236483100) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 7896071250339426730030) (lf 12684992669) (lf 12684992669)) (node (lf 5973385289) (lf 8781478918390379118604) (lf 5973385289) (lf 5973385289)) (node (lf 1144050111280365750) (lf 9003056033251550101540) (lf 1144050111280365750) (lf 1144050111280365750))))) (node (node (node (node (lf 1597575) (lf 17248985309) (lf 8781532975879558823974) (lf 1597575)) (node (lf 12282355879) (lf 900815587818102830) (lf 12282355879) (lf 12282355879)) (node (lf 1581121) (lf 8264961099116549947444) (lf 1581121) (lf 1581121)) (node (lf 778267) (lf 6051198666989325418510) (lf 778267) (lf 778267))) (node (node (lf 13624254603) (lf 3326245) (lf 9076897059339120836656) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 6346382602065745772560) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933166948361) (lf 9372026965513663807564) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258181) (lf 8559964871516177481748) (lf 7047258181) (lf 7047258181))) (node (node (lf 44531361882121) (lf 3178833) (lf 1153049061109858372) (lf 44531361882121)) (node (lf 7717969971) (lf 963849490866536464) (lf 7717969971) (lf 7717969971)) (node (lf 121509793800333) (lf 6493992579054663139336) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016382146554406048989228) (lf 7674584207470803320854) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 172041) (lf 3359103) (lf 1153056760107286632) (lf 172041)) (node (lf 1515577) (lf 8264925065921484406828) (lf 1515577) (lf 1515577)) (node (lf 64327403610181) (lf 8707908112678497615880) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507191877809) (lf 9076590807967389319204) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 4630814725) (lf 141304358887615) (lf 9076770953051996094502) (lf 4630814725)) (node (lf 15637880999) (lf 864791188510081078) (lf 15637880999) (lf 15637880999)) (node (lf 1614019) (lf 7896071254737473241142) (lf 1614019) (lf 1614019)) (node (lf 6241755165) (lf 9076536752677232869390) (lf 6241755165) (lf 6241755165))) (node (node (lf 86321394720901) (lf 3211569) (lf 1153030368606601272) (lf 86321394720901)) (node (lf 131403519221903) (lf 7379472327789397770256) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107668906183) (lf 891820483057057819) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547813) (lf 7674638249566820237332) (lf 16443547813) (lf 16443547813))) (node (node (lf 114910844559501) (lf 3359067) (lf 8781623065464292442182) (lf 114910844559501)) (node (lf 33538661720085) (lf 7895981168451274506268) (lf 33538661720085) (lf 33538661720085)) (node (lf 16040648847) (lf 9002758780282980319240) (lf 16040648847) (lf 16040648847)) (node (lf 8855504637150434525356) (lf 7305739397988488773654) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 121506572181645) (lf 864770297789153296) (lf 121506572181645) (lf 121506572181645)) (node (lf 516157) (lf 9371810775139363586092) (lf 516157) (lf 516157)) (node (lf 103367511405016791359471638) (lf 9002677717688710758412) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 111830139851395719213236274) (lf 8707745998485074772004) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 4764803079) (lf 141303419248833) (lf 9076626843361478115376) (lf 4764803079)) (node (lf 1044936280432230536) (lf 1008911876090257472) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1026932878448541828) (lf 8855446061760190873654) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 141302345441489) (lf 7969822180245194080270) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1171471) (lf 3440955) (lf 9076843020541638803512) (lf 1171471)) (node (lf 62126769446959) (lf 7084360451406527102992) (lf 62126769446959) (lf 62126769446959)) (node (lf 8560262138234951729288) (lf 6051171642093026263048) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577847527) (lf 8560172037099036901396) (lf 16577847527) (lf 16577847527))) (node (node (lf 3557007381) (lf 3228009) (lf 8781623070961850581072) (lf 3557007381)) (node (lf 9002839869819446395028) (lf 8264952078723155656732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396716473473078755400) (lf 8781478916191355863048) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 17114734831) (lf 8560226081394077073430) (lf 17114734831) (lf 17114734831))) (node (node (lf 6509797393) (lf 783712101566103580) (lf 6509797393) (lf 6509797393)) (node (lf 4362575917) (lf 8264952088618760306734) (lf 4362575917) (lf 4362575917)) (node (lf 1108004270018969750) (lf 6789194529629104635916) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2023543) (lf 8781587017975575740452) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13356032135) (lf 3244301) (lf 8707800048277673082928) (lf 13356032135)) (node (lf 90671650296583557193433100) (lf 1080976068271767619) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8486466154191170060422) (lf 1080969471202066496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876163) (lf 8707800029585975410702) (lf 1876163) (lf 1876163))) (node (node (lf 11745222791) (lf 3342661) (lf 1153030369411907652) (lf 11745222791)) (node (lf 11879702673) (lf 7379562399781945344016) (lf 11879702673) (lf 11879702673)) (node (lf 100344237589254090412032012) (lf 7231790284410349322248) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080992019110461640) (lf 1153040261795479572) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 118209782145171) (lf 3482023) (lf 8707908156658962727000) (lf 118209782145171)) (node (lf 135802102669491) (lf 9371846795140289593372) (lf 135802102669491) (lf 135802102669491)) (node (lf 132506252353741) (lf 9002902895471056437256) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722695729) (lf 7674593222366639472676) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10773348923200854310916) (lf 1144000075715338268) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592311) (lf 8855337970971087274030) (lf 4362592311) (lf 4362592311)) (node (lf 794713) (lf 7969876222341210996748) (lf 794713) (lf 794713)) (node (lf 7986913385) (lf 9076897052742051069988) (lf 7986913385) (lf 7986913385)))))) (node (node (node (node (node (lf 90119) (lf 7986683961) (lf 7969786164642314584102) (lf 90119)) (node (lf 15369412773) (lf 900814494413422636) (lf 15369412773) (lf 15369412773)) (node (lf 8523341871) (lf 9371864819434403758126) (lf 8523341871) (lf 8523341871)) (node (lf 15034163414) (lf 8560181039900245147660) (lf 15034163414) (lf 15034163414))) (node (node (lf 9731907719) (lf 3277079) (lf 8560262124484747264048) (lf 9731907719)) (node (lf 130303739125901) (lf 131948912214083) (lf 130303739125901) (lf 130303739125901)) (node (lf 40136939708425) (lf 8855446067257749012544) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892515) (lf 8560262105793049591822) (lf 1892515) (lf 1892515))) (node (node (lf 9346855575561) (lf 3342663) (lf 9002947964452679057476) (lf 9346855575561)) (node (lf 16174686381) (lf 8855301925681393827856) (lf 16174686381) (lf 16174686381)) (node (lf 114912724082885) (lf 8707529810309797806088) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 9003074038853966594068) (lf 15906726091) (lf 15906726091))) (node (node (lf 963870385950048390) (lf 3277173) (lf 9076861052532334362712) (lf 963870385950048390)) (node (lf 135801968418983) (lf 1008892084881096732) (lf 135801968418983) (lf 135801968418983)) (node (lf 132505178546321) (lf 8707800026287440527368) (lf 132505178546321) (lf 132505178546321)) (node (lf 13577312605488242360368) (lf 9076545771971115532324) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 1597587) (lf 140753864851644) (lf 7969885243834116915238) (lf 1597587)) (node (lf 100617059360903) (lf 1080959579020197934) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197695665) (lf 7896071253637961613364) (lf 141300197695665) (lf 141300197695665)) (node (lf 104576584825608356753915930) (lf 1153003977508569102) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 42333143965709) (lf 3309863) (lf 8560172056890246201400) (lf 42333143965709)) (node (lf 61026184060967) (lf 7379400270195359711248) (lf 61026184060967) (lf 61026184060967)) (node (lf 57730333745161) (lf 9371954913417183887446) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852564549) (lf 6789140490831622602772) (lf 7852564549) (lf 7852564549))) (node (node (lf 5435957257) (lf 3391829) (lf 1153052359644790852) (lf 5435957257)) (node (lf 12282388627) (lf 8855401004873196158992) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132620) (lf 7969732104954111623176) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726061) (lf 1153011674626949142) (lf 15906726061) (lf 15906726061))) (node (node (lf 5973155861) (lf 3506559) (lf 5973155861) (lf 5973155861)) (node (lf 4362543159) (lf 810742496564248620) (lf 4362543159) (lf 4362543159)) (node (lf 102762974726248130400632852) (lf 1153051256106614792) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347121) (lf 7969822192339821985828) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 10000375941) (lf 140754603065534) (lf 9076861025044543668262) (lf 10000375941)) (node (lf 12416491657) (lf 1008906378532118582) (lf 12416491657) (lf 12416491657)) (node (lf 46734412161093) (lf 7896107283534492270646) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832738461) (lf 7969741115451901263886) (lf 14832738461) (lf 14832738461))) (node (node (lf 112711552868493) (lf 3391797) (lf 9002947957855609290808) (lf 112711552868493)) (node (lf 7010555477762724118670) (lf 8855211853688846254096) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912455598217) (lf 140753461166107) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 7231952420594004721684) (lf 7047274535) (lf 7047274535))) (node (node (lf 936845489248256140) (lf 3375457) (lf 9076843028238220197958) (lf 936845489248256140)) (node (lf 101716973740181) (lf 7084333436405832597532) (lf 101716973740181) (lf 101716973740181)) (node (lf 130855441318030) (lf 7674638242969750470664) (lf 130855441318030) (lf 130855441318030)) (node (lf 110621361578709332567834670) (lf 7305793441184017317910) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 990895282651824268) (lf 1008895936393117712) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 417835) (lf 8265060173910305767468) (lf 417835) (lf 417835)) (node (lf 119311441748119) (lf 6493992581253686394892) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880243) (lf 7674737337554715590692) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4764917767) (lf 3449251) (lf 8560172052492199690288) (lf 4764917767)) (node (lf 11745468587) (lf 1144019869408149568) (lf 11745468587) (lf 11745468587)) (node (lf 12027736542807803314182) (lf 7896107289032050409536) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 140752589619408) (lf 8707745986390446866446) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 1215997189231337478) (lf 3375425) (lf 1153051259327840312) (lf 1215997189231337478)) (node (lf 62126769446929) (lf 8264952072126085890064) (lf 62126769446929) (lf 62126769446929)) (node (lf 1679563) (lf 7674485120582419595272) (lf 1679563) (lf 1679563)) (node (lf 15503777959) (lf 8560181044298291658772) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516339626117) (lf 3457387) (lf 8781695128555888640080) (lf 99516339626117)) (node (lf 31339772698647) (lf 8264961085922410414108) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027432137) (lf 8560172030501967134728) (lf 14027432137) (lf 14027432137)) (node (lf 16040911023) (lf 8707908120375079010326) (lf 16040911023) (lf 16040911023))) (node (node (lf 303139) (lf 900805692213452828) (lf 303139) (lf 303139)) (node (lf 12953559221) (lf 7896026214343152943150) (lf 12953559221) (lf 12953559221)) (node (lf 5973401685) (lf 9002803818478277361676) (lf 5973401685) (lf 5973401685)) (node (lf 69826975031351) (lf 8707836070477622345764) (lf 69826975031351) (lf 69826975031351))))) (node (node (node (node (lf 1138821) (lf 7047159865) (lf 7674674288259443916838) (lf 1138821)) (node (lf 1368103) (lf 1008913530458210348) (lf 1368103) (lf 1368103)) (node (lf 17114341567) (lf 1144009971320127534) (lf 17114341567) (lf 17114341567)) (node (lf 778333) (lf 8707800028486463782924) (lf 778333) (lf 778333))) (node (node (lf 110510650499205) (lf 3473693) (lf 9076770958549554233392) (lf 110510650499205)) (node (lf 130304812916909) (lf 1144031961552699459) (lf 130304812916909) (lf 130304812916909)) (node (lf 57730333745223) (lf 1008916274136907848) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990851) (lf 9076770939857856561166) (lf 1990851) (lf 1990851))) (node (node (lf 26939175854089) (lf 3457353) (lf 8707836088069808390212) (lf 26939175854089)) (node (lf 12953460881) (lf 8265042144118633463824) (lf 12953460881) (lf 12953460881)) (node (lf 112713566560397) (lf 7231799291609604079624) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 1153055654958497812) (lf 15772246187) (lf 15772246187))) (node (node (lf 5972877333) (lf 3424633) (lf 1153055659521900632) (lf 5972877333)) (node (lf 135801968320663) (lf 8855446047466539712540) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839167571) (lf 1153035862943596552) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107217) (lf 7305703376888051138596) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1409359877) (lf 2089087) (lf 7969930279830390702118) (lf 1409359877)) (node (lf 12416508069) (lf 1144009971319988270) (lf 12416508069) (lf 12416508069)) (node (lf 1153027620231151792) (lf 918833285667848244) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 14765670602) (lf 7231862345302922264590) (lf 14765670602) (lf 14765670602))) (node (node (lf 81000833945388945089052676) (lf 3440941) (lf 9076680890955053170744) (lf 81000833945388945089052676)) (node (lf 34637770711055) (lf 8264843985735028801552) (lf 34637770711055) (lf 34637770711055)) (node (lf 99135754527527676485861384) (lf 972852292208517128) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443580645) (lf 8560027921910960783380) (lf 16443580645) (lf 16443580645))) (node (node (lf 97316511015053) (lf 3539285) (lf 8707800060372300988486) (lf 97316511015053)) (node (lf 1482805) (lf 9372026932528314974224) (lf 1482805) (lf 1482805)) (node (lf 14027415695) (lf 1153011673687425032) (lf 14027415695) (lf 14027415695)) (node (lf 132507057823917) (lf 7231916392896497319958) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5973155849) (lf 878287698908119056) (lf 5973155849) (lf 5973155849)) (node (lf 466997) (lf 7896026213243641315372) (lf 466997) (lf 466997)) (node (lf 65426915254343) (lf 1153056753664835592) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445818464107210014896) (lf 9002839860469435924516) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 13221666949) (lf 17249067201) (lf 7305739412282139934768) (lf 13221666949)) (node (lf 15637881009) (lf 900827140743299136) (lf 15637881009) (lf 15637881009)) (node (lf 97926681115943859833552900) (lf 7896125297933001785398) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8523604055) (lf 7969786151448175050766) (lf 8523604055) (lf 8523604055))) (node (node (lf 112711552966797) (lf 3359031) (lf 8707836081472738623544) (lf 112711552966797)) (node (lf 8781505959783715618958) (lf 7379481334988652527632) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107668971721) (lf 7231754255613330292744) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986798663) (lf 8707691946493453205524) (lf 7986798663) (lf 7986798663))) (node (node (lf 10134659219) (lf 3490145) (lf 1153051260267364422) (lf 10134659219)) (node (lf 101716973625493) (lf 7895990175650529263644) (lf 101716973625493) (lf 101716973625493)) (node (lf 44535388905489) (lf 9002803816279254106120) (lf 44535388905489) (lf 44535388905489)) (node (lf 13503584176538450182190) (lf 8707745990788493377558) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1556630) (lf 1080943082922860560) (lf 1556630) (lf 1556630)) (node (lf 1548459) (lf 1080958476085788716) (lf 1548459) (lf 1548459)) (node (lf 135804116164807) (lf 7674584201973245181964) (lf 135804116164807) (lf 135804116164807)) (node (lf 7852679221) (lf 8781541981979301953572) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 11208302727) (lf 3178761) (lf 7674737344151785357360) (lf 11208302727)) (node (lf 15772016811) (lf 109956800512067) (lf 15772016811) (lf 15772016811)) (node (lf 15503794375) (lf 918839882737614912) (lf 15503794375) (lf 15503794375)) (node (lf 827427) (lf 7674737325460087685134) (lf 827427) (lf 827427))) (node (node (lf 96216999387271) (lf 3506497) (lf 1153056756886061112) (lf 96216999387271)) (node (lf 11216124835161333678096) (lf 7379517363785671557136) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1679437) (lf 9002650693891923230728) (lf 1679437) (lf 1679437)) (node (lf 7584161893) (lf 8560226080294565445652) (lf 7584161893) (lf 7584161893))) (node (node (lf 98966046916740) (lf 3244399) (lf 8781713142954398154832) (lf 98966046916740)) (node (lf 65424633159703) (lf 864776895999770652) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101206729) (lf 9076680864566774104072) (lf 15101206729) (lf 15101206729)) (node (lf 62129856946281) (lf 1153051257046138902) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1351843) (lf 1008895937198424092) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 7379562416274619760686) (lf 12685058221) (lf 12685058221)) (node (lf 729175) (lf 7674674273965792755724) (lf 729175) (lf 729175)) (node (lf 140204310323383) (lf 1153040262869221412) (lf 140204310323383) (lf 140204310323383))))) (node (node (node (node (lf 1138823) (lf 1040507) (lf 7674728331454972461094) (lf 1138823)) (node (lf 10847144907794593103878) (lf 1144008871808360492) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1564847) (lf 8855446057362144362542) (lf 1564847) (lf 1564847)) (node (lf 761883) (lf 9002983962463372509196) (lf 761883) (lf 761883))) (node (node (lf 1006739467) (lf 3195173) (lf 9076861030542101807152) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 1144037459110920259) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874309) (lf 9371909871923351961676) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876069) (lf 9076861011850404134926) (lf 1876069) (lf 1876069))) (node (node (lf 44533509398543) (lf 3440973) (lf 1153040265016705092) (lf 44533509398543)) (node (lf 8855301943827497320592) (lf 7896125277042280857616) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 121510062301325) (lf 8707538817509052563464) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129722712109) (lf 6789140491931134230550) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 3825393673) (lf 3187075) (lf 1153051262549065832) (lf 3825393673)) (node (lf 9076626847213796245654) (lf 7527055302971760164908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16309182611) (lf 9002983960264349253640) (lf 16309182611) (lf 16309182611)) (node (lf 132507192074417) (lf 8707655926492527198244) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 4630618117) (lf 14093884496544365527102) (lf 1153035864956862502) (lf 4630618117)) (node (lf 11879637129) (lf 1008913530995081268) (lf 11879637129) (lf 11879637129)) (node (lf 581699) (lf 7379562420672666271798) (lf 581699) (lf 581699)) (node (lf 6510321693) (lf 8560027918612425900046) (lf 6510321693) (lf 6510321693))) (node (node (lf 112709673787531) (lf 3440943) (lf 8560181064089500958776) (lf 112709673787531)) (node (lf 97318524510351) (lf 6641602564839673528336) (lf 97318524510351) (lf 97318524510351)) (node (lf 110514274869385) (lf 828743699054944276) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 6789194534027151147028) (lf 15906676933) (lf 15906676933))) (node (node (lf 114910844559503) (lf 3473751) (lf 1153035867104346182) (lf 114910844559503)) (node (lf 31339638464533) (lf 7084324429206577840156) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040681671) (lf 7674593206973476683784) (lf 16040681671) (lf 16040681671)) (node (lf 15906676909) (lf 8707655918795945803798) (lf 15906676909) (lf 15906676909))) (node (node (lf 1946329101) (lf 819744752043212816) (lf 1946329101) (lf 1946329101)) (node (lf 12953526455) (lf 7527136367765052981292) (lf 12953526455) (lf 12953526455)) (node (lf 103367511432038939215151174) (lf 7231790286609372577804) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913395) (lf 7674728330355460833316) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1006706695) (lf 17248952545) (lf 8707691961886615994416) (lf 1006706695)) (node (lf 1044936280432230564) (lf 107215269298240) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 918844288368394372) (lf 1080963973643927606) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709890961617) (lf 7231952417295469838350) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 7527046286980976582794) (lf 3522871) (lf 8707908139066776682552) (lf 7527046286980976582794)) (node (lf 26941189365777) (lf 8264925050528321617936) (lf 26941189365777) (lf 26941189365777)) (node (lf 8560262142083443769540) (lf 8707493781512778776584) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 7305793440084505690132) (lf 16577798375) (lf 16577798375))) (node (node (lf 14161207443) (lf 3342691) (lf 1153056757825585222) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 7084360458003596869660) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62128917192777) (lf 7674674271766769500168) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735783) (lf 7674737329858134196246) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 532509) (lf 774708756574732316) (lf 532509) (lf 532509)) (node (lf 104466222563498) (lf 9372026947921477763116) (lf 104466222563498) (lf 104466222563498)) (node (lf 1108004270019068102) (lf 9076536751577721241612) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16443662517) (lf 7969930278730879074340) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 13355835527) (lf 3326217) (lf 1153030368069730352) (lf 13355835527)) (node (lf 59926672416805) (lf 112155823800387) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503909063) (lf 9371864829330008408128) (lf 15503909063) (lf 15503909063)) (node (lf 1892581) (lf 1153030365788028942) (lf 1892581) (lf 1892581))) (node (node (lf 11745239183) (lf 3195205) (lf 8707755023276515573828) (lf 11745239183)) (node (lf 97318524526737) (lf 8264961079325340647440) (lf 97318524526737) (lf 97318524526737)) (node (lf 59928820162573) (lf 6051198663690790535176) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145189) (lf 8560262109091584475156) (lf 16175145189) (lf 16175145189))) (node (node (lf 10256777044238822162438) (lf 3408241) (lf 9076897076931306881104) (lf 10256777044238822162438)) (node (lf 93696104703966975552176150) (lf 9371810766343270563868) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101206673) (lf 8560181037701221892104) (lf 15101206673) (lf 15101206673)) (node (lf 62129856913457) (lf 6789149506826970382372) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1351717) (lf 1080949679992627228) (lf 1351717) (lf 1351717)) (node (lf 1548461) (lf 8265006131814288850990) (lf 1548461) (lf 1548461)) (node (lf 5973385289) (lf 9076626823570268815372) (lf 5973385289) (lf 5973385289)) (node (lf 1144050111280234678) (lf 9076843009546522525732) (lf 1144050111280234678) (lf 1144050111280234678))))) (node (node (node (node (lf 1204363) (lf 17248919773) (lf 9002893904764476096550) (lf 1204363)) (node (lf 11745419399) (lf 918829986596020270) (lf 11745419399) (lf 11745419399)) (node (lf 4362575921) (lf 8855256909476329340980) (lf 4362575921) (lf 4362575921)) (node (lf 680011) (lf 9002677718788222386190) (lf 680011) (lf 680011))) (node (node (lf 11476787339) (lf 3162407) (lf 1153056756349190192) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 6420169578360718196752) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 1008923970718318676) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258149) (lf 8707538824106122330132) (lf 7047258149) (lf 7047258149))) (node (node (lf 3288473613) (lf 3211601) (lf 9003074065242245660740) (lf 3288473613)) (node (lf 92487031301390908245950482) (lf 1008885487811330064) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130305886822541) (lf 6789140484234552836104) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177963) (lf 7969732112650693017622) (lf 16175177963) (lf 16175177963))) (node (node (lf 466965) (lf 3383707) (lf 9076870070726705397868) (lf 466965)) (node (lf 35737953558581) (lf 8855220876281263800364) (lf 35737953558581) (lf 35737953558581)) (node (lf 48933972254741) (lf 9076842994153359736840) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419347177) (lf 1153018272636338212) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 9463472261) (lf 140204310388927) (lf 1153040263003439142) (lf 9463472261)) (node (lf 15637733513) (lf 900819985864613942) (lf 15637733513) (lf 15637733513)) (node (lf 1630403) (lf 8265006136212335362102) (lf 1630403) (lf 1630403)) (node (lf 15101305037) (lf 1153011674090078222) (lf 15101305037) (lf 15101305037))) (node (node (lf 95117487743109) (lf 3244337) (lf 7969930289725995352120) (lf 95117487743109)) (node (lf 96218744414351) (lf 7527046280379342618640) (lf 96218744414351) (lf 96218744414351)) (node (lf 119310502125705) (lf 972885277557686299) (lf 119310502125705) (lf 119310502125705)) (node (lf 15369543845) (lf 7969786154746709934100) (lf 15369543845) (lf 15369543845))) (node (node (lf 114910844559497) (lf 3391835) (lf 9002983994349209714758) (lf 114910844559497)) (node (lf 64324987297813) (lf 8264916049926136627228) (lf 64324987297813) (lf 64324987297813)) (node (lf 130855844004038) (lf 1153012773199069192) (lf 130855844004038) (lf 130855844004038)) (node (lf 1957999) (lf 7674674279463350894614) (lf 1957999) (lf 1957999))) (node (node (lf 103364630315148) (lf 900799095143686160) (lf 103364630315148) (lf 103364630315148)) (node (lf 499763) (lf 7896107278036934131756) (lf 499763) (lf 499763)) (node (lf 103367511432038939215052822) (lf 1153002877862707212) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577896691) (lf 8781532974780047196196) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1543626759) (lf 1157564758318907584) (lf 1153022671488221232) (lf 1543626759)) (node (lf 1044936280432214152) (lf 1008913531800387648) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1630279) (lf 9371954895824997842998) (lf 1630279) (lf 1630279)) (node (lf 1153045214430691536) (lf 8781478919489890746382) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 9961448974183116652550) (lf 3473723) (lf 1153049060304551992) (lf 9961448974183116652550)) (node (lf 62125695688721) (lf 7379508356586416799760) (lf 62125695688721) (lf 62125695688721)) (node (lf 8560262142083443769480) (lf 6124958618387998687240) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 8707745989688981749780) (lf 16040911047) (lf 16040911047))) (node (node (lf 5704491029) (lf 3309929) (lf 9002983999846767853648) (lf 5704491029)) (node (lf 9002857884217955877012) (lf 8855247889082935050268) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396716465226405969936) (lf 1153022668803866632) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 140203907735727) (lf 8707800033984021921814) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 6510092317) (lf 819744752848519196) (lf 6510092317) (lf 6510092317)) (node (lf 4362575901) (lf 8855247898978539700270) (lf 4362575901) (lf 4362575901)) (node (lf 1108003719927611542) (lf 7305703363693911605260) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523800663) (lf 9002947946860493013028) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1122313) (lf 3293453) (lf 8781587024572645507120) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 1144026463994478659) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1646665) (lf 1144019866924777536) (lf 1646665) (lf 1646665)) (node (lf 1876131) (lf 8781587005880947834894) (lf 1876131) (lf 1876131))) (node (node (lf 1171591) (lf 3162439) (lf 7969930296323065118788) (lf 1171591)) (node (lf 16174686383) (lf 7527136352371890192400) (lf 16174686383) (lf 16174686383)) (node (lf 100344827885064449117683724) (lf 7305577260705321746440) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1925227) (lf 8707908119275567382548) (lf 1925227) (lf 1925227))) (node (node (lf 12282159239) (lf 3506545) (lf 8781695132953935151192) (lf 12282159239)) (node (lf 101717107859607) (lf 918820091528314908) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085556881) (lf 9076689871766028861448) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129722499121) (lf 7969741127546529169444) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10773348927598900822020) (lf 783720904101576748) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592303) (lf 9371846805035894243374) (lf 4362592303) (lf 4362592303)) (node (lf 729161) (lf 9002893890470824935436) (lf 729161) (lf 729161)) (node (lf 7986913369) (lf 1153056755543883812) (lf 7986913369) (lf 7986913369)))))) (node (node (node (node (node (lf 155659) (lf 7852597337) (lf 9076590809066900946982) (lf 155659)) (node (lf 99517413499013) (lf 918828887084392492) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575607) (lf 963865983540953134) (lf 12953575607) (lf 12953575607)) (node (lf 14564376776) (lf 8707754992490189996044) (lf 14564376776) (lf 14564376776))) (node (node (lf 110510650499207) (lf 3424537) (lf 8707836077074692112432) (lf 110510650499207)) (node (lf 97318390243469) (lf 139646433132611) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933703852103) (lf 9371954901322555981888) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990891) (lf 8707836058382994440206) (lf 1990891) (lf 1990891))) (node (node (lf 26939175854093) (lf 3375433) (lf 9076734940747651481668) (lf 26939175854093)) (node (lf 106114751766673) (lf 9371810759746200797200) (lf 106114751766673) (lf 106114751766673)) (node (lf 130306155323595) (lf 8781316786604770230280) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726059) (lf 9076861015148939018260) (lf 15906726059) (lf 15906726059))) (node (node (lf 188437) (lf 3252619) (lf 1153051261475323992) (lf 188437)) (node (lf 135801968418967) (lf 1080949679992766492) (lf 135801968418967) (lf 135801968418967)) (node (lf 132506252353681) (lf 8781587002582412951560) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312604388730732592) (lf 1153012775078117412) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 7158066364012550996100) (lf 140753864720572) (lf 8560181054193896308774) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 1080959575597277230) (lf 127005875364007) (lf 127005875364007)) (node (lf 869299194305118384) (lf 8265006135112823734324) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1810643) (lf 6125057700878335901710) (lf 1810643) (lf 1810643))) (node (node (lf 42334217707533) (lf 3326247) (lf 8707746009480191049784) (lf 42334217707533)) (node (lf 61026184060943) (lf 7526974222785304559632) (lf 61026184060943) (lf 61026184060943)) (node (lf 99135754527527676485877828) (lf 9372026976508780085344) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564517) (lf 7305649324896429572116) (lf 7852564517) (lf 7852564517))) (node (node (lf 44533509398537) (lf 3424597) (lf 1153056757691367492) (lf 44533509398537)) (node (lf 16308953267) (lf 9371909838938003128336) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898083468) (lf 8707601867903835865096) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307900154029) (lf 7231871356900223533078) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 466953) (lf 3539327) (lf 466953) (lf 466953)) (node (lf 466999) (lf 8855247897879028072492) (lf 466999) (lf 466999)) (node (lf 102762974708232082422267924) (lf 9003083039456151584776) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303419314385) (lf 8560118002699601379364) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 11074117765) (lf 140204243271870) (lf 9076870032243798425638) (lf 11074117765)) (node (lf 15637880997) (lf 1008913531129298998) (lf 15637880997) (lf 15637880997)) (node (lf 42336097181701) (lf 8265042165009354391606) (lf 42336097181701) (lf 42336097181701)) (node (lf 1810589) (lf 1153012773601722382) (lf 1810589) (lf 1810589))) (node (node (lf 95118293049477) (lf 3424565) (lf 9076734934150581715000) (lf 95118293049477)) (node (lf 8781505959783715651750) (lf 9371720687753653223440) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107668906181) (lf 140753998102555) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986864231) (lf 7674674278363839266836) (lf 7986864231) (lf 7986864231))) (node (node (lf 936845489248256136) (lf 3408225) (lf 1153049061244076102) (lf 936845489248256136)) (node (lf 134702591025331) (lf 7379481341585722294300) (lf 134702591025331) (lf 134702591025331)) (node (lf 1712209) (lf 7969786148149640167432) (lf 1712209) (lf 1712209)) (node (lf 13503521126143666995246) (lf 7674728322658879438870) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12819030159) (lf 1008885487811190800) (lf 12819030159) (lf 12819030159)) (node (lf 94905178124558540946620442) (lf 8855355984270085161004) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804250415303) (lf 6789140486433576091660) (lf 135804250415303) (lf 135804250415303)) (node (lf 16309182643) (lf 7969885242734605287460) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 8707746005082144538672) (lf 4765048839)) (node (lf 11611234443) (lf 1144019866924638272) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821732469624815622) (lf 8265042170506912530496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843877) (lf 8781532962685419290638) (lf 843877) (lf 843877))) (node (node (lf 9731956875) (lf 3408193) (lf 9076870042139403075640) (lf 9731956875)) (node (lf 11215908654132681342992) (lf 8855247882485865283600) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13758980235) (lf 7969633025762309292040) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 9076689878363098628116) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 810733704834072708) (lf 3195245) (lf 9003056057440805912656) (lf 810733704834072708)) (node (lf 65424767508519) (lf 8855256896282189807644) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101206733) (lf 8707745983091911983112) (lf 15101206733) (lf 15101206733)) (node (lf 17114718383) (lf 9076843001849941131286) (lf 17114718383) (lf 17114718383))) (node (node (lf 319523) (lf 918820090991370268) (lf 319523) (lf 319523)) (node (lf 12953559213) (lf 8264961095818015064110) (lf 12953559213) (lf 12953559213)) (node (lf 5973401685) (lf 9076590794773249785868) (lf 5973401685) (lf 5973401685)) (node (lf 140204310421719) (lf 8781623046772594769956) (lf 140204310421719) (lf 140204310421719))))) (node (node (node (node (lf 1204357) (lf 1693418338862825560) (lf 7969822193439333613606) (lf 1204357)) (node (lf 56628540203047) (lf 1080958479508570156) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819292335) (lf 8265105211006091182126) (lf 12819292335) (lf 12819292335)) (node (lf 761939) (lf 9002947933666353479692) (lf 761939) (lf 761939))) (node (node (lf 13490004101) (lf 3490077) (lf 1153040263674527792) (lf 13490004101)) (node (lf 130304007577741) (lf 1080987066810892384) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933166964745) (lf 8855401035659521736776) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990819) (lf 1153040261392826382) (lf 1990819) (lf 1990819))) (node (node (lf 44531361898505) (lf 3490121) (lf 8781623064364780814404) (lf 44531361898505)) (node (lf 16174817457) (lf 8855337954478412857360) (lf 16174817457) (lf 16174817457)) (node (lf 121510062301381) (lf 7305586267904576503816) (lf 121510062301381) (lf 121510062301381)) (node (lf 1071986469458493610) (lf 1153056754470141972) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 188425) (lf 3449251) (lf 1153056759033544792) (lf 188425)) (node (lf 7010591510958326464662) (lf 9371954881531346681884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7718232147) (lf 8560262102494514708488) (lf 7718232147) (lf 7718232147)) (node (lf 132507192107185) (lf 7674638258362913259556) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 2483101701) (lf 14093884496544902529118) (lf 8560226090190170095654) (lf 2483101701)) (node (lf 11208532105) (lf 864790088998453300) (lf 11208532105) (lf 11208532105)) (node (lf 1153027620231119024) (lf 8855401024664405458996) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1810525) (lf 7305649321597894688782) (lf 1810525) (lf 1810525))) (node (node (lf 81000834017446539126980612) (lf 3457325) (lf 1153029269094957112) (lf 81000834017446539126980612)) (node (lf 61026049777679) (lf 8855139796094808195088) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614661) (lf 792710503452598284) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 8707601874500905631764) (lf 15638241477) (lf 15638241477))) (node (node (lf 114908697059469) (lf 3359063) (lf 8781587036667273412678) (lf 114908697059469)) (node (lf 31339638579237) (lf 6420241642551826022428) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040730823) (lf 6789149491433807593480) (lf 16040730823) (lf 16040730823)) (node (lf 16175177933) (lf 7305703369191469744150) (lf 16175177933) (lf 16175177933))) (node (node (lf 10330573028832359645192) (lf 774708755769425936) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 532537) (lf 8264961094718503436332) (lf 532537) (lf 532537)) (node (lf 48934106488855) (lf 7969633027961332547596) (lf 48934106488855) (lf 48934106488855)) (node (lf 8892402629997261095088) (lf 9076626836764408348708) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 13221798021) (lf 141304358904033) (lf 7674674293757002055728) (lf 13221798021)) (node (lf 15637815433) (lf 918839882200670272) (lf 15637815433) (lf 15637815433)) (node (lf 125907840344261) (lf 8265060179407863906358) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843297) (lf 9002803819577788989454) (lf 1843297) (lf 1843297))) (node (node (lf 6346382602072256233604) (lf 3408183) (lf 9002983986652628320312) (lf 6346382602072256233604)) (node (lf 8781505959233624260750) (lf 7527055287578597376016) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311039013001) (lf 7305541231908302716936) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986798631) (lf 8781478922788425629716) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013707411) (lf 3514795) (lf 9076870049835984470086) (lf 12013707411)) (node (lf 134702591025317) (lf 8264925057125391384604) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192781) (lf 1153018270757289992) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735787) (lf 9002893895968383074326) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1556622) (lf 1080971122617221136) (lf 1556622) (lf 1556622)) (node (lf 1564851) (lf 8265105209906579554348) (lf 1564851) (lf 1564851)) (node (lf 118211661586583) (lf 7969732107153134878732) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564533) (lf 9002902910864219226148) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 13355786375) (lf 3211529) (lf 7969885249331675054128) (lf 13355786375)) (node (lf 8633859947400709554314) (lf 963880277192015939) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512007) (lf 7896125303430559924288) (lf 13490512007) (lf 13490512007)) (node (lf 876647) (lf 7969885230639977381902) (lf 876647) (lf 876647))) (node (node (lf 9731956871) (lf 3522881) (lf 7674737355146901635140) (lf 9731956871)) (node (lf 11216124835161333661712) (lf 7527091316375616405520) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 44535388921925) (lf 9076437670186895654920) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584161865) (lf 8781587009179482718228) (lf 7584161865) (lf 7584161865))) (node (node (lf 98966516703364) (lf 3285391) (lf 9003074071839315427408) (lf 98966516703364)) (node (lf 93694038668630720082395158) (lf 7896071240443822080028) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16174948553) (lf 1153029265873731592) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946257) (lf 1153052356557783062) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1368227) (lf 1008892084880957468) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 7527136368864564609070) (lf 12685058205) (lf 12685058205)) (node (lf 6510288981) (lf 7969822179145682452492) (lf 6510288981) (lf 6510288981)) (node (lf 135805189939383) (lf 8707908128071660404772) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 1204359) (lf 1007723) (lf 7969876236634862157862) (lf 1204359)) (node (lf 10847144912192639614982) (lf 864786796906020910) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 17114325167) (lf 9372026949020989390894) (lf 17114325167) (lf 17114325167)) (node (lf 778323) (lf 9076770938758344933388) (lf 778323) (lf 778323))) (node (node (lf 9597722763) (lf 3227941) (lf 9076870037741356564528) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 1144037463741677664) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120437257) (lf 8855446073854818779212) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315726437) (lf 1153052356020912142) (lf 7315726437) (lf 7315726437))) (node (node (lf 1140957193) (lf 3457357) (lf 8707908145663846449220) (lf 1140957193)) (node (lf 1466419) (lf 8265060158517142978576) (lf 1466419) (lf 1466419)) (node (lf 130306155323533) (lf 1153003977105915912) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722662989) (lf 7231862349700968775702) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5972877321) (lf 3219847) (lf 9076897090125446414440) (lf 5972877321)) (node (lf 9076653869361651826838) (lf 783720898799976492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1089988771729391762) (lf 9076770936559321677832) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303419363537) (lf 8781442902787499622436) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 2483200005) (lf 115457101795695841518534718) (lf 8560262118987189125158) (lf 2483200005)) (node (lf 15637815463) (lf 1080962874132160564) (lf 15637815463) (lf 15637815463)) (node (lf 614467) (lf 7527136373262611120182) (lf 614467) (lf 614467)) (node (lf 6241820749) (lf 8781388847497343172622) (lf 6241820749) (lf 6241820749))) (node (node (lf 95118293049483) (lf 3457327) (lf 8707755016679445807160) (lf 95118293049483)) (node (lf 131403519221927) (lf 6715389541134645952528) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311039013063) (lf 828743703551475732) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906676901) (lf 7231916391796985692180) (lf 15906676901) (lf 15906676901))) (node (node (lf 97316510998665) (lf 3490135) (lf 8560262136579375169606) (lf 97316510998665)) (node (lf 64325255864357) (lf 7379472334386467536924) (lf 64325255864357) (lf 64325255864357)) (node (lf 13624729743) (lf 7969741112153366380552) (lf 13624729743) (lf 13624729743)) (node (lf 130307497500845) (lf 1153018271696814102) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 85837127663780156267462668) (lf 819734301515366416) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953526453) (lf 8265006130714777223212) (lf 12953526453) (lf 12953526453)) (node (lf 103366625961301253300994070) (lf 8559955859918876213260) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852679219) (lf 7969876235535350530084) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1543577607) (lf 17248952513) (lf 8781478938181588418608) (lf 1543577607)) (node (lf 1044931881714614408) (lf 963875879145463872) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8412634141899923931268) (lf 8265105215404137693238) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345474265) (lf 7305739393590442262542) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 7527046286980775231620) (lf 3359035) (lf 8781695115361749106744) (lf 7527046286980775231620)) (node (lf 62125695688749) (lf 8855220860888101011472) (lf 62125695688749) (lf 62125695688749)) (node (lf 7969930299079227113608) (lf 9002641686692668473352) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 7674728321559367811092) (lf 15638257863) (lf 15638257863))) (node (node (lf 945853788350218387) (lf 3178857) (lf 8560262142076933308496) (lf 945853788350218387)) (node (lf 9002857885867424759972) (lf 7527082315773431414812) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62127843385361) (lf 7969822176946659196936) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194343) (lf 8560181045397803286550) (lf 16175194343) (lf 16175194343))) (node (node (lf 794653) (lf 774704902311346204) (lf 794653) (lf 794653)) (node (lf 1548349) (lf 7084360467899201519662) (lf 1548349) (lf 1548349)) (node (lf 972895731106496662) (lf 1153011673955860492) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16443547829) (lf 8560226089090658467876) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 11208417415) (lf 3178765) (lf 7969930285327948841008) (lf 11208417415)) (node (lf 59926672416781) (lf 963882476215304259) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430036103) (lf 963875879145603136) (lf 14430036103) (lf 14430036103)) (node (lf 1925349) (lf 7969930266636251168782) (lf 1925349) (lf 1925349))) (node (node (lf 1171595) (lf 3227973) (lf 9002902928456405270596) (lf 1171595)) (node (lf 132503030849709) (lf 8855256889685120040976) (lf 132503030849709) (lf 132503030849709)) (node (lf 59928551661581) (lf 6124985639985762959368) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241481) (lf 8707836061681529323540) (lf 15638241481) (lf 15638241481))) (node (node (lf 12282159251) (lf 3441009) (lf 1153055658985029712) (lf 12282159251)) (node (lf 93696104730989123407757334) (lf 8265042150715703230492) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16174948497) (lf 8707754990291166740488) (lf 16174948497) (lf 16174948497)) (node (lf 62129856716849) (lf 7231871364596804927524) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 55528894341157) (lf 1080971123422527516) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548445) (lf 8855301942174068244526) (lf 1548445) (lf 1548445)) (node (lf 729173) (lf 7305793435686459179020) (lf 729173) (lf 729173)) (node (lf 1112522164304265398) (lf 1153049058962374692) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1335435) (lf 17248919741) (lf 9076680881059448520742) (lf 1335435)) (node (lf 15503581351) (lf 963865983540813870) (lf 15503581351) (lf 15503581351)) (node (lf 4362543153) (lf 7379562419573154644020) (lf 4362543153) (lf 4362543153)) (node (lf 679963) (lf 6051207674188580175886) (lf 679963) (lf 679963))) (node (node (lf 909820592747806859) (lf 3211559) (lf 7305793459875714990136) (lf 909820592747806859)) (node (lf 8707709976289488437388) (lf 6641530507245635469328) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57730333810761) (lf 1080987063388209236) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852630117) (lf 1153003977911222292) (lf 7852630117) (lf 7852630117))) (node (node (lf 5435957261) (lf 3244369) (lf 9076861041537218084932) (lf 5435957261)) (node (lf 12282405043) (lf 1080943082922999824) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132676) (lf 7231862342004387381256) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873101) (lf 8560027923010472411158) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 729109) (lf 3408255) (lf 9076897092324469669996) (lf 729109)) (node (lf 3825655861) (lf 9371729710346070769708) (lf 3825655861) (lf 3825655861)) (node (lf 64327135043605) (lf 1153049057083326472) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856721) (lf 7231952429390097743908) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 10000343173) (lf 140754603131118) (lf 9076843010646034153510) (lf 10000343173)) (node (lf 12416589989) (lf 918834384642531382) (lf 12416589989) (lf 12416589989)) (node (lf 1663171) (lf 8855301946572114755638) (lf 1663171) (lf 1663171)) (node (lf 1843421) (lf 6789149494732342476814) (lf 1843421) (lf 1843421))) (node (node (lf 112709673787525) (lf 3309873) (lf 8560226100085774745656) (lf 112709673787525)) (node (lf 131403384971407) (lf 774698306382430224) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595147913) (lf 972886377069330459) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 8560081965106489327636) (lf 1892455) (lf 1892455))) (node (node (lf 792713258540826760) (lf 3440987) (lf 9076770970644182138950) (lf 792713258540826760)) (node (lf 93089501971846011145191444) (lf 8855211860285916020764) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114362766901390) (lf 6789194527430081380360) (lf 114362766901390) (lf 114362766901390)) (node (lf 62129856929839) (lf 7969822184643240591382) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 120956816359564) (lf 918813493921603600) (lf 120956816359564) (lf 120956816359564)) (node (lf 499755) (lf 8265042159511796252716) (lf 499755) (lf 499755)) (node (lf 103367511432038389123694614) (lf 7231799293808627335180) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443662547) (lf 9002893903664964468772) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2617368583) (lf 3162371) (lf 7305793455477668479024) (lf 2617368583)) (node (lf 1400875) (lf 1080969474624847936) (lf 1400875) (lf 1400875)) (node (lf 56630687899719) (lf 9372026953419035902006) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709823844560) (lf 1153022669206519822) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1215980696489771014) (lf 3506491) (lf 8781713129760258621496) (lf 1215980696489771014)) (node (lf 35737416605713) (lf 7527082309176361648144) (lf 35737416605713) (lf 35737416605713)) (node (lf 8560262142083443753096) (lf 6789041405042750504968) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 1153029266679037972) (lf 16040911015) (lf 16040911015))) (node (node (lf 5704687637) (lf 3342697) (lf 9076770976141740277840) (lf 5704687637)) (node (lf 9002857885867424645268) (lf 7084369465202851627036) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12396716473473078755344) (lf 7305793433487435923464) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16175194287) (lf 1153035863883120662) (lf 16175194287) (lf 16175194287))) (node (node (lf 532497) (lf 819740898585133084) (lf 532497) (lf 532497)) (node (lf 4094074925) (lf 9371756733043346669614) (lf 4094074925) (lf 4094074925)) (node (lf 1777753) (lf 7674638245168773726220) (lf 1777753) (lf 1777753)) (node (lf 8523800631) (lf 9076734923155465437220) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4899020807) (lf 3162383) (lf 9002947953457562779696) (lf 4899020807)) (node (lf 97318390292621) (lf 117653516222531) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453701) (lf 8265105220901695832128) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925351) (lf 9002947934765865107470) (lf 1925351) (lf 1925351))) (node (node (lf 11745222791) (lf 3211591) (lf 8560226106682844512324) (lf 11745222791)) (node (lf 132503030849681) (lf 864770298930003984) (lf 132503030849681) (lf 132503030849681)) (node (lf 100344827939109294114947084) (lf 7674512142180183867400) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 9003056024455457079316) (lf 7449976939) (lf 7449976939))) (node (node (lf 14429642887) (lf 3359091) (lf 9076843038133824847960) (lf 14429642887)) (node (lf 135802102669479) (lf 8265060165114212745244) (lf 135802102669479) (lf 135802102669479)) (node (lf 132505178579089) (lf 1153030365385375752) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129454063665) (lf 8560036937906308562980) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12148121765) (lf 783720897659125804) (lf 12148121765) (lf 12148121765)) (node (lf 8523358271) (lf 7896125293534955274286) (lf 8523358271) (lf 8523358271)) (node (lf 123709622509769) (lf 9076680866765797359628) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986913337) (lf 6789194543922755797030) (lf 7986913337) (lf 7986913337)))))))
set_option maxRecDepth 524288 in
private def p35639 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f829a2c2a304294d0e41c86d103ce10d494f87f50d0e16ac3b4846705424d06481932f04294cfe43a933d91c6241441d533b886a1b342d68466a6734c347ee880926694c2e98b930aa5a310640e6428b88224b4213fc28b04fe0f5299bd21b1fb94cd61258fa2a62f4c5c45353338016005c998c35102d94cbe4a188a4a65b2184479530b83ce085c985821506c23f7c15086db10724a7c995c6870ed14ca6147851d01a517162e2862ca64f25c43a35325a4b6255a991c0771ef601e47e286d100e238c4001800125f94c860d48fd48ce319c4337931f854a085298ec4330d4a166c225531b9a46131c98cc1ad1fa94c5e471890508c94c564058fdca4d310f425a9268a6271ef435c8692a6231674225530f8c1611ac302530d8d7249aa8e2c43b23894c2e1b692f2a61320344038fa306a23f72983c02f00563732982c6cd0b66119a981c94310e50e5e370806f08f50e561ca83cf072d4c0601e812b257549260f29248a5e7079c97952ff830a003c0798092a5fb079c151821501bb037497dc8a125f3261c44152f78d1a1a0497ac5c908f54bce3628063042d0d7e2ba865e86b70d7c1e5835aa5e311ac2ea52ef8ae6198a903c417240d4bb626186af0df54bae2098842a5d3139429f52e7829a059a972c01d01724722971c661099e198a2c0c63f0b024b8642a8662915f25ec45752df84c20aca96ec6bd04154b6e1c6838104a94b663818768a5af025c06752d58792073a969c17702a64b461ae83b8a59f104420a8228a59b103c1c752cb8cea19dc3b452c9a17e430c3b690c0a58f034c04d853ea58b102c0e751b9856620548dc52c38c220732960c8e312bd22560f3846511fe240c4cb8943112a22940fe83a1042d4afe430895683f70794019827903f54af60a6816ca577025c06952b9812e073a3fcc7bd0fb11fd63fa86810ff14ade0f792b58dc608a2959c65f256318a429e52af829a0732956c40b08594aae1e683d125530c0421652a78c82197a952c9a711c30f1c47888e0a5470dcc950c9a111a3263c468529f8db620e43f9529d88761ae422d51d9a3b218b294dc297053e099c0685209882a482294cc4090ed1490e0f09242a52f025c068498391fe265c4c1523d8a7218b2840d08120f1414e91e9052a52b07c41338026a4e3016c938529386ce085a948c05b005e49c2947c86d10c3218447e846490771b44232c43508c9114e21d845285730ae441d8768a51b01640338d7a930b25bc4c2528b863e0f52944c04d02d14a1e0f786df0d254a168e0886ca50705440b4528182aa17142cb527f891649d293ec99710dd22f64c388bca4f71bc410a9279a382255a93bc995117149d6933926f010549ce92d891aa4e310d4232808311fa49be4ca886c924f263c493526d81fa03dc0135081a0fe1fec840526b88761324934c04308b1499e21a81e7113a23f410b87e308cd499626386faa4c7013422c4ed19bea06d47685261874e0ebc61a525f87fa10824c6c81110cb21944c6525d88661122230c43508c1496e4ca88fca4b3078492bc1d3169d49560f281faa4a701ac0495251822e04940918ddea49f10cc34d8495089149362728520a4971efc3165249866a1a7401b81fc8c2305340b440d98832211206ac0d5001a0362281c40d10a6210c36d83eb0c7e20a4381843089fb13f43088502a48f214c922c40d1089490e0e981df16e1490632188288863209c41487bd02df1acc349416b82d6003c0b7442f88620f24217523f809a1152284c09b0a12034a8f2d1b312890bce17991e4910f263c4435053a10a414c4029090a47b48f48288803211948f6406880120b548ee3578452a4731a740fd5219887a486291bc413108148d62e3847aa4670e3490d52318dc21ef41c087f6a45f0c9c1ea522d863e0e42915c04d02d948a60a68184a44f10ec0f6804f004d48964ab8969932a25a2911c5292443173c316521f8d7a013c22b48f9928623e290ec9971129486e3de87f6a433172425b847a9137053c1ea486390c6226a90bc63d09ca159c29052158a6214bc165521383de08a2908c5790cbd483e32091a6a41b099417882caa417040416552098202073a903c767108948160f786e5045121ee4c3887aa4070fac21648cb8c7a1482435c86b119548064cb88f4925f267449748ab933222aa49bc94f126d47fe4328932a3fb24dc4a788d2a3f70fa40e151f991f2250c44c51a98c8a46a28fbc8c7131e222a8fac64723e147ce47a899712b147c61fb81c292f325e43c151ef934205c48f6c86511a20dca8f5c265058d47a636a86faa3cf19d43f9499b8f0a25e64cd899d12e5219e4338978a3cb0f9c21342cf87a60b3a8f1c0c9038547860f881f307a9477e132829aa3bb0fd439c882aa38f0fec8e351db83fe0fb414a51d982aa0732462c9991189475e21f84410c5947561d083190681474e2f2858d0b49474618f91cf84ca0fb41ea51cd8b2e18b28e5c1d503be2a928e4c1c3037e0fbc0b651c786320dca8e2c6b908b1470e44991c1932a22728dfc9a7237b1084477c86b11dd254643089510ce546e68dc8834a3770acc8dcc9a3116f25ec45b48b3933a22ca8dbc14d004d46d61018258a36726744cd51b1884e0f2c1c851af876e0f9421351ad87da0a5a8d5c99b133a23928d4c0cd234f0fcc0e1486990d2223a8d2c4e90a79) (ReplayFast.packedGroup 6 0x118a9c3c365117d4e160c58ea8a6f700fc04953478fee0d8499ec067267a22fa114c2291a463f5c9bd934704a23e8a9a3c6d7087a12fc23d93850ba63f7c97a9346a70b09449c1cf1b03223e8a993c8a71fb6238c36582a5264d4cee033933aa67b4cf4453537b8452348c7eb825126f54e060c38ea8a6ff10ec22c537ba6f63f129bec7891fb14dee7d1823d1ef64dec26981ab1fa94dee7d1806703223c6c0ce81ab1d523f540a6937b0f5322fc94983610f523f7a9bdc6d100ce10d445388e3120a119c2d58606a6f31ffc7ee537787d206f29bac09525f94dce36a87f88ce323d44cb80670ce14dc63ff8fdea6df08541769277a4ee22729b4c3cd05894d8e203838f0796109a9a3c8051fa91d269a38fda84533f5c3a48228a6bf0d9410b52758c5617521a5c43b009249d21a2c34b068a0f5299dd33b26424a4a9acc4e50a814a4e0f39292a69b0d9c1b2935f1fbd4d2e0ca81ad1e364bd47ea53498dfe1c6a97ac6d7087a12ec97a532f8a721712982c43506da4c1445f9321a65e240a93ac51d08ad499628d850d0c5948d6357936e9043173431647a98b9606123a4c1231f1e093434fc1a71f4519b621e86d5097648d2335cfdb07131b2423242299fae0e2411442b5856a0a0404e826e8c0318fc1af43898cda199c33583891fbe18047bd805926d221cc4a188a524c918061c48fdf0d2a1804335869f0f523f52224c7c107a90e2633386950c0219ac34f8fd50cda0e247bd805926d221bc4398997128623d44528217042a0d849b193591f46174c98c43898c0211240f786950c0219ac36b843d0df612cc7da86a51fba1ef434987030e0e20841c292050fe6105c40c8844870b0e141c483d48d3f1b5c25d93488cd73f1499086672695180634a866d0cce3f6434f86a11fba3ed4300866b1faa1d247ef927500b21ea47bd5275a6d221cc4a188a50f523dec932c217042a0d9c9b18fa28f5308ec4028fa28e931b5c21d84b308f61bec7ec87bd0ba6173478d805726d221d443988e3128625c445287a91ef6065410b8fa306c209343f987491f1d1ea621d81ef046e4c4c27487510c5a206c3d8466b896610ec22c923b00921394292863d0c1518063338fc500b6180436c86d51ef63f7c990934d24e918067ec86a11f6a1a5433586672642016c21d807d269a131c932931d0106116491d8ea910ea01244718dcd120a119c2d586010c7a06fc33181b50f520524552536d932e254c339536b86a21f629b2c7a91fc14cfe1a8931b83363aa2338c8ff107508a67eb8229263619c47ef933f1f4608ec7bd81e700b21b3c9b48873128622949b652938d9e4a4a99fd36b1faa19c43fcc8051fbd1e86381873a8ce34dac7ea86d70d564cfc7bd805926d221bc43a8873132e238c4a188f512e222949b28fa30ff23ed425986fb0ed61e243d08fdb1f1e1b2c33882a50e8d4dbe25986faa67f4cfc9b58fd526cb202c9b2536b8dae12ec3559348a6373f5c98d8228a693112437d531d88764d2298dcfc526363e8c11d8f7b263a4d34990531d8da249c298dc05b035a3f549a6808310ea238c482931b035a3f5498e8fdf0ffe4d967ee935b90323f8298ed31d032a068478d8ea926a3172c914531d871a4c660ca8f1a88931e747f042299fae3f6411493511faa4d6c7bd805926323e8c9b4887312862294437899711ea4d949b584b31f6a10cc018844b08924c742ce87f909ee3f747548fdf1b9a0d441b68045257a3c6a9b5c05903ce1b5c9b58fdf0d9e4db610a9363a6c63f6c12682a51f1d4dae02c81e70ff23ed435786fb049a3e3c7f087911fb61b2c98f47498ed620b43ad8fdb0dfe0a943a447f988661fe29b4c43d010600a40188fb509664d9e3578458a6cb01640f388731286229410b82110d964d8c7ed47f98062112c98e859d0ff23f741a88ea8a6c714ec71882a326c309347c7535f8ba63c6a9aec1e70dae085c3658fdb0f2220e437d846b0fe14d6e98c933ea6b31b5c21e847b0fee12cc3de8fb526b23f7293ed27d11e94d66018931c8ff300c498e8fdd0d5a1fe298cd31926a31b5c21e84bb08f617242e38f1b1fbe015c9a78873128622949a88f7b26a7079c367836d042d4d4636b843d097611ec2e48f1b032a4cfe11d8fa284533f647e293211fae016c9a6808310e6250c452822906c222fc7bd86d910ea238c4828435267e3c6c9828fdf26a21b247ed8fe110721e4410d84350ed21a1c23185ab0fe14d467eb934ba69a49c29a4c04d26954cfe02d934d010621cc4a188a504520d8445f8f7b10ea238c4b893511fbe1b3493848bf83ce1b4410b422980b64d34041887511c625c4482843500fa08a478d93051fbe4d4c98d422990e6250c45f887511c625c4437899711ea254c436899504523e8c99f9348a63720ec7bd4229886a4d647ef86cd24ce1ffc7bd8fdd0d5a08dc7c7841f0db207bc11b8f8f04520a8417682e70ed61c6437d931b08923ed29acc4350daa4d442e58f7b0fea1fdc0f386d10f6619cc37f93579fb64d5641c8fe0a6a71b640f78435045208dc1508f8f1fc24d4c3648fdb10721fd42d58462a6a710d423385ab0fea20b441c8fdb0dfe1dc43a253518db207bc1c685cb04521fd411b82a1105a3e3c7f088391fb61bfc3b886c90e894d3e041934d805200c47da843b0d5e4d2e2638458a69308ec7bd53478f22)) (q (ReplayFast.packedGroup 6 0x254e9148952a69f20047ef40f981f2009a9a6c80d1f454c7e0f3931ea39b18f423d801709ca4732499c5b50c4a24cc4c7893ea6971b149a2532790063f7a43fc87f1fa94c1e3fd8fdea5eb01c40e752c1932a2274979526f8f7a1ae49b5487f85a208a4374825d04ae348c7eb8f1b00ee0df4960843d0dca1724902847b0542040423e84b11c623ed402a810d00620394041926f10fd4b0616882290dd209747eb8f1b04ae01dc0f78d231f8a10d4361849100b64b0426c843b25ea16ac23388fd132a21b40cd8ea9029a01340918611004e020c98381bb0136171297ac37d00ee48d2960c05b04521244361843506fa01dc0f792350b56119c47e899510da066c754814d0246020c01480311f6a10ec22a80270c16184431e92e4a46b06140a6931a9faf063c69147f990ea4b0437847b3a58221d23a4c77b0de11a9631e936e84531ecc7eb93a51fae1d2421e822908fa1a9478d807925ea3f5424d8fb50d5e4c9a352c6a50ff20db47ef934f0d4a0d843fc805903ce1ecc7eb87490dae08a423e866d0b8e01d43fb87f51c6219e437d824d0eb63e3c91a8fdb05461b2c10a46a58f661d241148fd7049a3e3c35286af1f6a126c7ea818f1e364cce03c92f48d4b1d2421e822908fa1a947ea849b1f6a4c9e931895383463aa2352c7f903ce01649938fdf0d9e085c44f899712a608a423e8fd70e921b5c37d87b3269601e478d81891d524ccc98e8fdd1f6a1ed4352843327514d2e7eb874925ea4e42993c22908fa3f5c3a486d7262a3c6c9a787f900b2079c3a48fd70cda48d403a934b04214c5621e80790ba611ea91ac8a1130e220c3fc80591fae1d2433680751c6204349cc47f99fae3dec11d87b3a6c23f547d1931526c23f547d187f91fae1ab43de8fe10f663dec3a48fd70dae08a423e843d246a01bc23d85d31e36018c1278f8f0df61dac7d1934d26ba1e449ca9326a6c33f5c3a4923500de19b47ef8fa326f21ecc7bd8fd70e9248d403792f51e36018c3368fdf0dae08a423e8fa30d5a1bec127818b25263e3c754889d26f6265408188b926fa4d849a5c2a31c6148d66918749246a01e49c8474d83ce1b2c15786ff042e4dc43a652358f663e8c6918fd70e9208a49b28fdd0ffe3f7c3368fd509363ed49a59234a6cb1d24114847d1fae1b5c3d986ad0df64d2e9b282528f673f5c11e8d231fae1d247d1807b26951d267eb93a71a4609443a447a99142261c44180e48e933f143d493a71a4601b47bd86d100d63c6c02984351fae3e8c9c388a711c624143d98fd50e921b549c547b38f52002c00d8fc5045211f47eb848126ce3ed23a4c7a9274e348c0358f1b1f461ecc7c78fd70e923ed498e93848f674e9c691824f1fad1d263d493a71a4601b47bd806b1e363e8c7e286d100a610d49c388a711c624149c587a900a63f149d38d2300d63c6c0368f7b270e229c4718971120a01a471882a30da23f5c3a486ab1fb21ecc7ed93550cf210d49cd87f08f671bfc3b887468e931ea49d38d2300a63f140358f1b00da3dec9c388a711c625c444f899712a601a471882a30da2079c00c801b086a08a423e8fd70df61d243d987bd1fba1a949d4c6731fc24e563c8879d27291d263b586930dfa1d1c3a453a78f5208a47e284851f6a3f5c23e86af0036002c22c4967932e259a9b7c4e50c591ea67e282291fae1ea49b78fd5091e4e961288d22a747265443f496d930e25b29b7cfd704a24dba9b9c2770d4213dc9a4536f9a463f5c11484851f6a4c7498d4873a4ee0baa3d4cfc504523f5c3d48fd5091e348c1278fa31faa3f5c9b9822908fa3f5c7ea84811f6a1abc37d876b10e63dec7c786d100ce4dbc08e8dcd06963f643a493a18da2019c0f382a527414dbe7d18f8f083e1dac99182a50e914c8e0f3936e8f533f147eb87a92646093c69153239f8a08a47eb84851f6a4c7499153a18dfe08549cec74726e3229c4718970a63b1abc98e53239f46068475453198876012422c47a99fae1ea43568fdd27063e8c114847d26464dc23d4c8732632348c7bd8f8f0da2019c0f3822908fa1ea471882a3042a22844c3888301ca040c0838093007a37323d4c8732632348c9c18f7b1f463e3c114847d1fae4e740a6803f26f61ea444e899511724d8437d86830d0a4e7e07380268f53019c3d4539d9f460674754539b8b5611a29ccc2a301c94e2e7ef85b308d14df63b5841f05d94d863b581030256373420f82ed05de0a9413b937d1fb54c6603e825290e74c644398fd4a63308a47eb848f263121ce7eb8fa310e64d847ef938b0d5a4de29c5cfd71f4608a411e8d23090a3ed40d0931d1d51235e4ce88d7078d4d86114847d2647172c3035319847a348a439cfd7047a4c62114cfd704524c8c9c580751c6201bc69180791e3601ec7bd805310e64d3e0cb8fd490e74d8425d81e70dae0434151934f10e6250c452934504221b3c36583611fbe3f6c2e387f50fee1d6c33c86faa71701e40379319a632348a91ac6d724694c8e1148fd7271609449915397881a2144216538da4d63ed2991cfd704524e2c691938d1ef63f14368939326c201c47188053021a4d1444e899510da4c8c04153959fb61bfc7ec534583ce4d129c9cd232723063c78d538f8f7a1fc29c6c23b27171a7c03593828d3f1a7c6915319a6323e8a9c4c6ab0e061e2439d4463886a) (q (ReplayFast.packedGroup 6 0x2594380493b92c61c02339c9550ce5189649f862491bb24ec31248db9282189246cc93d0c490f1e46d83c6918323741e3485f91b20f1a18ec8c10639002642f8008871301841c44ea980f24bda45fc067117d38c60f692dc83f71a8c0fd4dcd88824a0241dc067107525c621d923e85e71024179496f887648ea47ac079243109be0f8826e841707b410544558876115222dc43b08b511ee21e847a865707cc19545978882165a22bc43b08ad229e3709314856b07c415a489d80f64812335c43b243d112e32191dc872301840338e268453144422b421787a60f441c8417584523f1410b80671ef605d422582390cd63e8a114c175113a08a44a98fd4913b112c25e8fd5045305d4114880d1002201c7d18fdf1fba174c918429f829a4cc20bac17527050a6614c83cd053d22163148540909f1ae49344175889608e478d8f7b109e05d40c98fd482eb112c1148063042e0e5c7ef836d113a3e3c97988a711c625c447a87fb1fba228c4b78885030e3aa401f9331029605d247ac22908960e5c7ef84bd00de10f436285ab08f61b747ed8775054a1f743a5489d8496112a427c2291f464b6c78d8f7b1f4608a4031821708960e5c993476d807223d23a4c4bd00de10f436e847b0b8214d43168657261d0e5e25e843d0b8e0e5a10bc44b04523f1410b806b0e9211f424684830dde3f547da8043261a024c7ee88090ff63e8c7ef8fe10eda08e412585cb07023aa47bd8f8f030a1fd430493550832213c92381cf1fb64b4c1dc812b01e20a941f78dcd036a2d423a4c2171f8a112c114889d1f461d247ea8801100e3f7c7ee8fe104720e043de92b51ef51d2644e8fa308964d349a782291f8a1b0c7188fdf0ff63f847ee91cd1ef6499c4ca89570e9220647ec51cd913a4c1a718d34f113a3e8c10b82291f8a1b0c22582390b960e047bd87f524f64d5a44ec21704523f1436183a70cd63dec98b88be8cd708a440692cf1fa9085e78d821727010a2e1e783c90515085e7e2844b045219ac7c7889d1faa085c24193391f6922762258229101a4cd210bc66b1f1e112c7e2889d1ef6085c99a489d8cd63e3c11a844a8cd7112c01f8fc5045219ac23e848d09063f547da843b261a3f7498584548cd73c6c7e282290cd63dec9828fdf113a1a5434c934f1fba3f543de93090fb122767e282290d8610d49b288e3114e22fc0b984671206250c4ae8e311fc119ae225889d04523f14361880d1faa19ac992934f045220243a491cd1fb919ae7e2866b260f4c1c7d153858c5214fa1a5c6b50695474620791d091bf22f4176488f911e0f1c4a788dea6a30cb40b6530b8c0e182c31e87fb1fbe170c9b74e3184521b0c93d86f11fb61dac985495f91c6229a47ec8390fe91db6225803f045201ac0a693311fba1fec7ef838126a1085e9a782290d8610d440488031fba3f7c7f087bd10323f6410b8f1b2456229c471890512be119c37885ab0eda4c6c7ed4217a69e112c11486c300d605342e58217263626547ed89571c61227611c8fa28cd708a44018fdf10123f743de8fe10d8610d423385ab263619aa10bc1e7086a227447e821708ce4de61b085ab03094d6e01f806b0126139e0a68611004e030c32284e70a49220e48089871106037a9a7c44b04521a5434d938ca56b112c114929f1fb64d343a2c1e70d8610d43ba82a524f6085433488a711c624144b88467256a1d129a6c24b1f1d4ad62d592b4a66f1394292531b8db64de293dc1e7054a1dd493d53118e064692983c23908954b9636192bea5b720347ea52cfa64e112c11a82290dd2172c96d86e3266d48d60f792cf039147c699286f0a39b4d6c7ec4d238c561772492c4e50a79116632292e48897348c114844b093a3ed421d84a51faa12447e2847d124a013491f84590cf219d435c8fdd239a171c98351cda39a180a492cd230452112c2528fd509223f1423e892512a7172430349259a463aa40c48f1a8d3f2664492444b8896254c34f8fd5269e348a718c76d0de123d6219869b2621112e8f889530b561a7c7ea8d2304523f1421a86c300b6119c47f899711ea201c7ee81a31d5208a44008fdf24de3ed434d80310bee112a4a9d1f10d3e3f5469182291002201c7ef8fdd1fc21ef491a8f7b0d8a01640cb8f1b0702486c94f86e11fb63f149a08e3100e2254a91ac6e306fe486a8f8c69f269a3f5243fd24b0c5a05542cb469f9a461a7c43f85c927213f5e0f382af04291a7e7eb8f1b0d3e348c11492351fbe1fec7f08fdd263605341a8860502da05ac32b804523e148d643f8fd71e3601e434f8d23070248d29afc43308954cfe0f38216a457079c362935e90ff348c7e2805b0d3e08a43618435245616ac23389031286229443f8f8f2726172c7ef87fb1fba3f8421282331ef6079c10b8361267e0ee215ac70705694df61f883d4a4571a7c9c28f1b26fa3f7c69182290dd21fec7ee819b1d520d440a68607245613629c2d37d1fbe3f1434f8d2300b621fc7c7930504663dea9becfc50d3e4e4c1c087f526aa1a7c1c08d2300b608a4361887f1f1e3f6c1198f7b268238c40389234a683079c1c482af26814de641c87f0a6cf041404152b5905a1fd21c6c07703de0e3495a53378452202499b5365920a08a49b0c6c308c921fe69181a910fd4d3e0cb8f1b0ba64d3c114535d8cd21bc29a6d34d0451) (ReplayFast.packedGroup 6 0x3a947d48039051e3aaa6e4c05f02ea372499f821525260d841578dd09d5749746ebc4ed01a537464048dd11076496c4ab8dd5256a3f047de88fd1f8537560ba87791baa3f143fa4dd59ffa3fe440c8ffa9ba33f447e688fd1fa5372645291c11206255c41d8fb3256a1de44048fd31f9620647e74dc3910600241258db101120244047847d0992370c7e48f7f1f4e3f8c030933b107625949a0933d1fea24147f883610db6257c0c28215003a054c0aa827f85424e14974862d01a61c24182827f08321da26e1c24b01120244047847d02ea37247d08f750d8620ec99e925b06c2255c0c2801d2652370c7d44dc98992052c26480890122023c23e8175268220347e3883b267a496c1b08957030a00749948fe51b871a5c3bc86f09107092c6d8808908fa12f425a88831eea017c8ee8fa70d8a3e947cf8ea524f61db437088f3100e47047d6933f0f7a0d843fb488382ea220c0d58fe29107220c0d58f7c9107017c4068fb7074e04220a5c80d1ef904264018feb0d8a4cfc40491c11fd23fb44ab87bd256a4c6c3b98fe68013092c6d8808908fa05d40a588831d5637446e180091ef24c4c7bb400983ce042400484331f65370e6e58dc31b920184361883b12ca4cf492d8dd310060d844ab8dd5256a1dac4ca8dd68013025402f934102123ecc01a80089ba311f444184c9101a3742755cfa11eea04246e34dd19f8e3df40848dce91073f247bf8dd10213017c04a8109110620ea0a5c24b1b62022425e8eaa801348ec47991c100124cfc0a5836103093aae8ee93731d5606ac7525373833a067c7d253658de24ad434c880d1c5a38e49868e32a6bb49cc2ae523b806a48ea9abcfcf1fa64d563de931aa69f06447c44f219e3e3c44790805f055e1dcc10a88a1238225b44ab935d0e8d4d3602186af08ad4d2e3af8542a47f48fc07253438d5e49aa9a0c6c50da23f223d4c1150f514ce61f481c0a66b3c4402f8f191fb23c4a996c80d1c654c9e1b2933ca64b0c840ab53218f221bea98bc6d5271d4c5643b93a301bd4c4e3618061006a4cb491d530b923e23da6d8cdb10395499e35a93369d43010c0378ea0a40b4814933530980de2662983c043260b1abc9bf52ff88220742791c36506ce3c8a97bc4f324b949e60358fa29b6301ac6d8800f1f4547ce8f992b49f7349e495a4e1b9f723f2424a8fb29b6301ac70d89991b6205d4127823d04a23dd47158f891f42017c7ec847f1f3e1abc9748456a5bb0d8491452cfa59e38d47178e270efe3a9c41d52cfa59e158448d91c124b64b747e4883b1efd4b7696d8f7907224d8296dc05f26954b4e3628214a59f3e3c3bf8f7f0da21ea295ac69b0de13f8636e847a97f71dcc1578bfa9c37181c70d4ea188f619d49bf4e1b9b62386c95a8ea09ef71b0c3bf84651d4f49cc2b04ea180d63e8c0a68ea71ef608e47508fa49d4f3f1c0cf8ea69ef705d47bd9239033e3f8295ace1b1b6205d47bd806b049608d47d28f751f424cf41b08185029a3a860cf8ea49c3736c4035847b114e3c6c35f927b01263e8c081824b029a4ad475087a91c66067c70d4ea19efa067c75052b59f224a060cf8ea28f53017c15187a9042949fe3bf87771fe149ee7d292679f5e20047d35263a64222fa91fd2fb042148ee279924e9f73122423f8fb8a4730e447198f911fb23df290fc0611fb13f567ea883aa4331ad422b5205900a20347fa51e38efe1df47f751dd829a3e8a8e6c62b0a7d471e05880269fc30e447518e1b1fb23a827efc2a326453f7642d842e9fb719040df4f7b9ef63f1c2448fe29fb320ec36882a31fab24144af82149f6b221432f4eb19d623f1c23f8fb69d63124c2438fb29b6301ac0ba809302063e8c0a681ab1b623ac411e8f1b033a3aac7518e1b1d5a3a9c030877f0d8612242328901123e158432786089f1f3e343bf8fc89d63181c1cd8f8f083e3e426d8c06b01263e8c0a6810302ea093c11a81371d623ed40ce8ea11c363a9c6d8805f107602544414fc58832073a7dac19d1d5a12247534eb19f4605344538fb5033a200c7584fb5833a3ab27d1c1850822073a7c7cf911c6605d412a8f7d13320a8c02f85431f8e1b4c36893230ed61df47f286ab0df53dee24f84871f913c6e372847a933b044c0948e2893331b5c23d4997a70a197a4cac6db2685263e367927e8e8b019c3a2487fa3ae21fa4c3c43b24c51d3602f874c92ff01c497f497b8d8a49ea4b2c6c9268108a621d822892c701549a549618ee24dca4aac0592689253e21d9312929b019c982494380ce4e1a15cc799057125060f292388a07140c923493f8c8a478a0fcc1e503f107f60f281fc836f06c40db444d88661132478c39d238d08660f382188423079c1084467886a119a10ac1e70429084e0f38212906320544184837902a20da419c815106520be40a882e88d310d42344835902a20d23b6c4990ed9235647888d4912323c444848db929e236a495c94f129924664a7892a921f253c48c48e3929e243a43ac8e310e9240e4a1890290fb250c43e493d92f624f248bc97b122d24364bd890c9217263c48548c7931e231a49dc999127523664cc88d890bf266442f49139332244a3ddc99d0f751c064ce870091bb267446e48cd933a233248fc987123d0c764cb831c90f3265c43c4009932a00223ddc97f0f751c064b08700927b)))) (q (q (ReplayFast.packedGroup 6 0x3fd436687ff08ca3fcc480891f11fa15847fb881923c519a603086c30efe1194480925b12da255c95a86f11f863e7c33486991006389c7df8fc126aa3ef20a5cf931f163e243618803101211940a5925b1d491bf6030817508ba07bc23e84d51f4a3f8c7c8880310121b0c3bf8feb1fd23fb423286e3129e4d5448086fd1fce25b4713474b9b62002411a839100c205d423e85fb0e963dec71e4e27854e1d1a3a6d20907191d2e11e8f10872300246d8847d02ea389c3a683911d561a6c78a82390efe3e8440188091fa23f3c7e986e30f7a4d543f8874b1f993c663858f17813209ba78ac1750efe1a6c0048db108fa12f43728f1504723e9278ac80310123fac7f48fed0f7a4d543f88fe70e9720b436082a70e964894378474d80121d3478a823d1f913c560048db1097e3c4611c81ab1f4d1d3600486e91e2208e43a64f1182ea389c0048db1096a3c4202ec05d01c93c463bf86e9022a11f411c85fb0ac2247c4ad880d100e48147cf8fb11f5a4ad49aa86c11f553aae7558fc909a63f1a755c4bd097e3f8a713cdb11c4e002475582351f193aae25e82351f2138f640682391f11389e71380089c6f48ec27987449c4f08f411c82351f2637564068f889b93201c7cc4965883e3f7a47ec64f0c091d367e4880d1f411d16985855c87230e4425e8f1087233f1c25a8fb686f3146c22d427f8c7e208a084c379030900266d8847d0012134c25f824f0de609440848f751efa202c4028f831f0a0e447c34109821238ac7198e2f1016201471c8e3b0f7a4d1a084c05f02123f1c7ec8f908213042490f8fa1101620147e787450e9904267c68f892676202c6e4874c801305d400481091c6a3dfc7c98115054623f436586cf1fe23fd413f8e3500be0d8491f494d8f864c6a47ec7a91efd09fe47e8ff6821300246d8847d02ea042413f8e271c52018c362877f12ca38bc4a68e3b1baa38cc2648e2d0d364ad44bd89571c6e4704979836111fa38f26eac8071c720e4471e496588fa12f425a8e331c5a2004403869b1c7638e471e897b26aa38da13fc1751b620024084847d00ba09fc4b28f731ef204543bf86c308ca240492d891f12ae3aac2b049659b6211f40ba86c51baa259496d877f114a4704481895710764ad47e38f1189923eca4b2c05d08fa3e344a68965267a1d347cb836111fa3e726eac47d1002201c3a68dc925b62294481883b1f9e1d167e98391a6aa150a13fc47d097a12d413f8f731efa3ddc3bf8801100e3e147c18f870dc21ef49aa87f11f0220b436082a70e96489495a427f8d8a09fc3628801100e052c1c892db2382255c95a86f11f7e3f0c34b88191f750e463628f8b1f363e6495a86e12436255c1b092c08213002412a8db108fa05d40848dd51c3e389c7148e2f0d8a1dfc1c887451c66132471692bf25691d1640088071c7638e471e838126aa1d1471b4dd582ea36c40048255021211f499a8dd51ee63de408a877f00c21b0c23292cf24b6255c755d2b51eee13242fd92389d4b255c95a4dd582ea11f46ea805f0d8a0224752836124521ea47c68f911d4620ec26488ff24b63e2c90089570d3600e495a935f0ef2167c7ce8f9510323e62752c6c508fa4cfc99e91c11f1e3f1c4ab84c9256a3eca6eac6c51002201c3a687a91b93017c7c68f991f3a25949aa8f968e9b017c7e88fd91f350426044847d097a12d43a681091c3e38cc40088071c7648c471c474d9e223df440088071f0a48c47c141098d8a042413fcf911f6e05be96d877f1f710426362805f1002201c084869b02961bc44ac8957240247043b692db267e3a8c96e8f1282971dcc3bf8f971f363e649aa8f9c82133c5c7e092311f7d00266d8847d049600240b881091c6a3dfc7d38365264e3f2421e84bd1fc6481440586e11fe63fdc3de93550fee1fc47f8882d08261d341c785411fde07cc274816e821300241258db108fa04247138e2b06ca4cf413f8e2e821300241258db102ea04247ba8dc90d863de425e814a9b93092c7ba8dc91eee1a6c02e847d101a200c4048f7d1f0a3e0c7c384bd0f7a3de498d8f811ba311943b991f09b9313240a5410980ba092c23e8dc9021237447d0894d12ca4cf47d78fab06c21fd441c8fb09ba31b1425e8fa5240a201c3708fad1f621ef43fb931b0fe20d847d5882d25e60abc3b993710e950426362805d08fa48ac1b288a52382240c4ab883b101a042425e8fb3256a200c3b98fd110124d5c7e6410982123eda6e4c05d049611f425a84c91b923e847d2894d12ca4cf47d78fab06c21b6c403921b1f59372602e922b114a240c41d880d1f8d00261258db108fa00247138e351c561b1413f8e2f0722200c99e8361257e4d944048dd49b8719c491d499592ae220e92d883a84ff12f49964009849636c423e817500123c7c7888f1500be1b144418f1910764cf4790925b06c23c8c4ab827f1e2e4ad43b5899484ff132413f4995932a3c92441cf1f04963c5425e827f901a3c72004c24b1b620224048808f08fa00244418dc31b923f247bf8fa700c220ec4b29341267a24147f8836106ce257c0c28ff5042a00740a981550db609fa6e4c1751b923de47ba8f7700c21b0c232925b12ae4ad43b9880310123e047c38f8526aa3e0a6e4c175268237247d08f9f10761a6c99e88ff24b60d849008957030a4ad400e814d0ef2) (ReplayFast.packedGroup 6 0x3eac78a911f029a00ec783921b11f6218c0fe83351fa1481614f91931ff20cb4902522580ce1b4498f521b8b3a4d7a902c06b012608f42659045223e00ec0fe888311253c560358f15113e23fc11e904500ce1b4445f937908cd3c560359201240a3c5488f520580764d7c2ce816d1e0d3eae0358f158996024a14fcff91f560a7c78a4fab912a42540148043007e00f488f8f071c3216741398faa853f1a7424686c300d6225484a8093047241140338807233e0a7c88f84c522e21dfc4cac9950de10a7e902859d053e3c1a902c03b0d3a3eac9af88f3240247044ac821505ae1bc28f1d1e323093c768c28895212a3c740148043008200fc01e911f1ff23c1c70c82990b3a09cc7f98dd71d2a041c55f4fab89323fca78ec97b230a3c7474a843d00d6225484a8fab208a494c23e84b5097e12e488f919322e21a6c362877f0de236c44ac8e192402025c7c1876d1ff23c1c0f691b69f57225484a8fab0a6208f48b891930a761dfc24f87af02522c3a7d5c23921c612fc7d54f1d92f6461406d9253097e464c78e8f749f5f017c15186c526453dfe3bf877517f645c27bacf7520893c7623e8f1c9e4714448b8497b92f63c8a7bed171223e1abc1144f7584723c52791cf171ed525ee7bf8e191ed646147be897b1e3f411411c823d1e3d25ee23e91e31ff225ec8a584b5097e447c8c98f230d8a3e0a4bdc06323c63fe444a90950da23ebc441825112ae464c34e897b0de246747ba91f98a6645c27becf7f1efa38628f9c03d012547c629891709fe31b4c9904f21854a3c848a54fd9847a41127bfd1851efe3a547ec8ff123c709141248f1e9fe33fc403480a1112a42547fc829904e62aec6eb911f1ffb010c0494ffb80820a627f9c6a924aa47e49af4ff1912a047484a4fd9a30a11f47b58895212a3f64822819921c609141288ff9232600cc139869d0d8a2504449921d110625648a586f109723fbe3bf91709fb308e47d74fd184a2438a7bfc0db0395225644a8f7e9f9b010c22a4f1d896a12e478e4fc18f3246827d6c42523413e1e0fe8ff89b8725047fc48958496438c6e18e9500be2254783824f0482464c7fc86c52492224c8e083a7267d2fee297919c912b370c74a803f1f5a461444a914b087a01bc25e937b027a04dc1278235049609048b88e19232641148718ff900be1a740198bfb092a447c8e2919f24d6115419b867d09ce07f47c38f6a97f722548a5806f1f5a461425e824b21c608d4822824f23264dec09e917106220bec6e18e9517f646747f085c91f81225644a8f7e9f7b4c7488f48958da2370c74a8fbd027a45c409b8e1900c2093c12582412326438c7fc84890d3a00cc44a4fbd846a41147de937b049601ac8718fc183223daa7decfad230a132488f84d32326370c74a80610d8611f423288ff120a257c90e869b0496090487188bf1ff20e8401d81fc9f7708dc8c94fb9a43a07f27d7c19921c53eb6127824b1e3f3c548c94f1782e2072a6ebc49309023eb26e1c24f23263c5c88f8dc3092a120c7d64dc39e2e447c1208ff9049e464c6eb824b21c608d48228dc31e3e00fc8b88f072492224c4418f849f0f470c9154f178496438c12791931f0e3c5a7d6cf8522e13eae40691929baf1b147bf4dc3826201a4049824f046a464c8228dd71c323c5c26784bd22e2370c8a54fa78cb646827c0c80d2309375e0988dd722e23dd411a824b048241147fc86c51f02447c24a8f829f03438c7c0849f230a3e1e9868809233d3e0634e86c521c601a4378895912ae4874441924922963c1c25a937a9baf14cc8ce86c1007a3e041208dd71ff23e1c7d0d11f1f1f144422a4f879f06120c7c2c53122953e0e01d869d0de22564900921d24ba4954276827126013e062678f169eff08d48224dd7846a41147bf847d098a375c88f4f7f827a3df601e8f7980d2024a7bac12b007a01a4049877f212a3dd488f84c91e2f3c5c8c24f758efe42543b9919d046a411429d914b0912375a791c4b922e21dcc790c53b2339375e0958097007a1a6c79091710972133c8a591851106203444988f321c609147fc803b24aa49741388dd69e431a6c3b9877f233a4254125824121c63fe429d803b22964cf444183a1112607f278fc041007e00f47fc8f071c3248ec6d888fb0efe218c84a92490496438a78ed171223e461474a816f212a3c5e1258f15901a438a788c03b26a207f20b7c6c502dd3aae403919e9d4b11f425884b7223e45c43b992b49c7b0df4080889c866721bc436921d238207f492a8215267e0f7c19982610802217c293c8cf06e5148e29186290a4d38ee3688067054a3f5271ac2c31c5f1b7c9094e27829a4e7a70fc177004d36c68f9923a91fb10441c9414b8b2a1f140ab4009829600240ba823513391d3637192328297052c0048db102ea1d3471788fd1c3e019423e823d047208d471a8e2b1c521b0c3bf92bf26c923f60a5874d1c5e00246d8847d02ea08f411c82351c6a38ac71486c30efe107c9b2895b117a0bb4150838d100638ea3a6c009029636c425f8e35097a38cc11c880d1c551d2e1ea82850dfb1c1c78b4669915e2302136c77f0ee63e5a072c26d0d25038e3158540800b039400280e28297002411c814a87234d74232414b82ea044c1c88061001236c423e823d046a1d2c37e84c9029619a47d381cb0e9a)) (q (ReplayFast.packedGroup 6 0x4ccc1b2474980ba368c01782471ff1001602e8da3000a00c4016911f1e0e4c743a45285845245c293dc6cb12a948e619b9238a47f1ab437d40059f4242548ce82a700ba368c0868055247e21b49d18004a47f01746d18083035a06540d091851ed63c1c999931d2296121488f4bfb8d9600ac0828bfaa4731a9c0fe52318d524bda915c6c9240b00ac08d927095772aec8a551f9a08a1b2c10a4fa7835246127d0c24d1f0b3c848714f7d9efa452a0b7c05d1b4605bc2428049223d3df602e8da30a62042c74a4f2180ba069c6d14f1f824a020a5fdc2af01064a1410a4bc180ba045c6d14abb8a623a524bdc05d1b4606240d18f6b2666461244ac05d1b4608ec999887da1c61d260d6918486cb063c7b5429f8966115a0b7c05d1b4611f424584851ef9017614f83650e92452c037803d02de438c25e8093027245c41289193112a42547bf8239208a1b145e0812b1d2a4b6c8e089570de2125488f930d233e228497c889f243a017c15182451ff2040c97e805d00063dac0fe85c9067a4774783474982de438c3a486c312f51d260b790e312f60d9401e829f112a42545e0887d00da01a48228e9525b647044ab874922e2133c55d84831f412aee14f8895212a2f0443e806d208a01a474a92db2382255c3a49171099e2294481805308ce16ac7d3860890fb0d9401e816f21c6225484a887d012608e409c812b208a45c474a88838912487a43ecbc1053e225484a847d099e13248b8911f0e9221f4441895686cb05bc8718239208a225484a83651ed6018c12891930d8a09147fc8e19006609cc4a0889323824d1474a8215054a467490e8959178214ec8a591f90e931dfc24486f086cb38640b790e3112a4254122825104723fe48c990450d3a09cc3628f831126225c90e91c1117a256496d8e9506ca45c43bf81210de20bac2448f2086cb0a7c26781331e3e3e120b7c29f112a42540b784d3240a45c491587491c32048412483651ff20a647b582732666494c55d914b008611fc88f436582e2225484a920522e21d2470c8121245605bc1cd8249047a3fe414c9045072a09cc1b28ab68e9348ac14f816f09a600f49298f6b0e924d0c88f474982de09247fc803b0d5208f482287491e2a227c90e8bfaa45748148b8816f112a4254124823d1ff241149158e950256386414c8273083e48c488f852309e62ed41d383ad17462ea4919c407235d48c60b79343053d48ae90291710e9222543d49094a437017c8e19344a40b0a7c7d3829f02de478e269860a9fb3196c305416fa326468414f816f22e2196c267860a9f57017c9ba4a0580be28120b7c29f1012467c986911f112a42543a4877f092a4ad44ab816f097a452c43e88839106411243ec495112a42543bf8db11c324ad44ab925b08ca018443e8e9482df3eac7fc816f045e41120b7c895212a0a7c404919f261a447c3a484950efe36c470c803d02de3a547e8c0690256024a7d5c749112a425414f8809233e4c3488f84950efe4ad44ac921d178200ec5fdc3ad03f91d2614f8bfb23261b0436191a1233a1d248a54bfb97f63eac8b84bfb9fb21b443658bfb22953eae14f8895212a3eac11e90450da21b2c8a5919d266614ec7b58e9500c60d9415182109f57228497c8fd9053e225484a86d10d96452c8ce93330a763dac74a82a3022a01727c1c03304e649527bac039066a07f278fc06700d6225484a80930052010401e8ff91c3209cc92a88932382496c45f836112fe3c762d584689e2b018c1b2933e97830a7c34d8699223e4c348cf4a05812a041c97e487d9f0608bc7fc4625924e189214fc29f23c63fe22cec409235d0a7e14f9185112a42540fa859d10fa04cc09591711c320a6401982731782452c2438a050996464c34e877f12821b0c5ded21d12b21bc2502d185053e21f409991710b3a04ac44a81f50532425470c82731782452c243804308762ef45028f6b033e3c1c9ad84549783010c44a84b50a764c1484a9171233a1ddc8c987af093e2f0243ec59d053e040c44a90951d2a3c548b881391c3200cc139887d22963c7c8c98f7f1282224c44b91c1117a4b6c1779045083e3c7278fc4c50ad64d3243ece95053e3c548b881391c32025444a909504e600cc2ce84c5020646140308f1f23264d3427680af10ee21f48e0889924aa199c9a28fd89e3f2504361848d1126496c2f684669e2b3a542ce91850ca2461478a805f1e3d3c5614f81031e2a3dd498391929eeb0a7c0819185112a425424f877f0ac2246c8e092db1ee93c7611c90e29e2b225484a847d096a132c8a58f7b23252ef60b891852296176c2d78487177916762ce8f6b032646126ebc12b0395167688f829f230a167470c812b02723a546eb81ab21c5375e88f918522e2124c6eb82392089375e44a909502de25ee12891928b3b225484a859d00761aa414f8103230a09cc92a8893112e22649d1887b11f225ec90d925d1e0e13cc3089171036604cc05580951d2925ee14f8103230a225484a84810926375c8a591711d2a14bc8ce82a700091676045829fa30a225484a8f1d2296478c7fc829f0052010c01f803d223e3c1c70c84810b3a09cc7f9429fa30a25ec78e914b23c60a7c8c98f1508fa1204982911e9e2b46144bd8f1d2296478c14f91931ff23c5435486a7223e467c26591c49e2b0a7c8c98ff9240a) (q (ReplayFast.packedGroup 6 0x368c4ae930310fa3a540388fa700ba368c0978e1901ba25749819296977b1a743608775177a3e0a1bcc05d1b46467402c80dd025e38645fd8e95000a464c0298ff90d3a47e48b8813500561b04378876b23424b04437886d243a47044a081fd04e20de21c4c0052326014c7fc869d23e23dac06e812f1c32467402e8da300aa21f48fc886d22e2496c1c4914b101a1b9447a918490fb00ac02a936680a74674002919310fa1dd484a9285233a00148c9887d0ee645c402980dd025e386402e8da300b22fec93d8e9490fb4a448c280532606257406e812f1c32467400291930d8201746d192b50de221f488f869522e2013c9028ea522954a46029886d23824674002919300ba368c967904500b206e494852cf800a464c4068e3080a747c47b580dd025e38648ce800523261b0402e8da32582014c7d3c05900b641148a592cf22e21dcc6d8911f1f4e4b762e484b11e354b3e372805d1b4623d47d352c181ba01746d1812f1c324a5e015811701053a96752937ea5234254406823f21c521f606e919d000a464c36086f1256a1a5488f84c110f94a161159044a4f721b492d80dd233a00148c986c10a6211948a551f980561b0408d87730ff31fe404140dd81ba47c47b54bc18d7a21f6027937e81bb04bc70c8005232601746d184a322e212448a584a5230a2f048ce88f50dca14c48228e9500b20abc04a80dd10f947c602e818f1b453ef62948f8f8b8218b2097c005232601746d1812f08fa128c24e9171223e21de0248f8e86f3467400291930d824b4c99f82a107420c5421290e2825f00148c9812f1ff21a741bc919d0d823ef443b886f10da4c0c90e91c112ba25040fe86f104e21dac3ba8773075a42548b891a121c604ec8fc4fbd9f7a452c02e8da300ae016402a8f6b208a3a540d38e3d21c521de1bc805d1b4621dc0414f7d8246425243bc05d1b4621dc092917090ef3ef47be412f825e21da718c22d21c504be02381ed06f23ef48a5843d233a00148c986c100ba368c7188e95012e01d4013814d1ed6015c8f8808326062574942812f22e21dcc95a86f1223e1a6493d919ea50b01746d180471f7a452c21e81ed1c623a5403a8097004e05347b5805706f247c40418871123e05447de914b000a464c8ce8531057a45c40dd87730aba13b494b51f1a52247c2718c04706f238c494290949c6301746d18055233a00148c986c10eea0a9c086808310e24c0c45e895d05d64ad43788271223e1a647188353233d4a1602e8da300aa0de494292bf8216020a942c05d1b4601540029193233a21b48e0822b208a21f615792d286f33ef48a580052326467402e8da3000200a4001802f006200b47fc911f1e0e1af41149171250a4a441bc8e9510fa08ac82282af01c24bec969487da33a00148c991710ee61b0402e8da3212a1ebc97e8b0f208a12c4116887ca44f06b487143798d7a025c03a922702a20de415e529180ba04946d152859f7a452c02e8da30062447c0178ff90d7a08a49429170845312bc1145285800a464c014805d1b4600bc7fc8031223e00b4783927b233e1a640818fbd2296467436087730de2256c48f855d0ac213b433584b10ca2461293dc6bd06a6116c062820a9f7b3ef40228876a3f3109418a823305424b4c8224fbd80ba368c8ce800523261b047de8e9523f2042c93851f988ba47e42a14fbda33a01746d1805b000a464c36084651f7a45c404b805d1b46016c482887523f2020c09181a7031e066c0ef81e1035242548718f6b1e0e4614038814d2342196c2128a5914ba009a8fcc05d1b4600bc0188ff9223e1af4288845a9f7b01746d1805b233a00148c986c10ee6225409284650d2a1a6c480911f123e38ee2ae84ed08b5374611f8f84912b1b046e8400580ba368c7d09095024600121ccc6af098608a2002c05d1b4600148a58399091e12148c2911f263a21de783805d0336368a1ccd19d000a452c7d09095073238ec8224399a33a00148a586c900ba368c11892911ff10d9602691c484530124114429f806249c2002c05d1b46001402b80591ed622548224005800a25ec783416f8476438a002c0050a6245c402e8da3053e05bc014802f00623fe488f86b1058312cc9bf429f80ba368c25084971f7a46120b7cfa1212a4674002853122e21ddc03a843d00ba368c041886f10da21c490091c1117a247c0dc904503de0a7c70c8097008a05bc013814d1ed50a7e14f804b009a3fe4918911e853f157427684f3223e1abc14f416f82e246747d09095037241140f780050a6245c43bb80750dae10f404b804502de484c013823102a20c9411d82c107260f241e882970aba13b406b42c183760af629b862c83731b2c98f416f808a3e8484a919d000a14c48b8877705420bac1768271083605bc20f90e303720b048fc41b98372011404b8075087a4784013814f02c60f5415e8399077105be07a92d6800b3e8484a919d00ba368c74a800521c605bc8e0927b047641120b7c00521c61d2402e8da31f4242540868055233a21b443b808302de386404a83651e0e25ec8a586c904764bf4822436582de386423e805d1b464a1488f848509360d948a552858e921abc026824708ae3fe42768273015d05be23e805d1b4605bc8a5897b1e0e011495f911f263a461425086af25094afe0b7914b00ba368c24d8365a30a) (ReplayFast.packedGroup 6 0x21b48e0812f268a3e8484a412f9f0a02b402e8da31d2a0154001911f00620cec041886d24b621bc90e92010342014c82286670d8a49748c984ed048e3fe492a8271049a42547c18e19008a0adc00e80d3028e0014297844e815b001402e8da30006447c242914b092e04ba001c1a100a6411402e8da31d2a01546608cc3015a38640d69185263a464c0018ff9005e0a7c0b7808308fa128c7918970853f1a7401786c500aa21bc436921d238225040fe896325a64cfc18c83df05520ab411fc8d7115209f2001c053208a068402681ad230a4c748c986c5015a386402e8da31d2a015435e8ea5053e4dfc288914b08fa45c441d810f120249c497c800301bd06b602e81a91b4502b60d691930342013411f91c5233e1a6402e8da31d2a041404a802b00aa00149bf84550d7a13b47fc80ad10de0de404140ad80ba368c0158879243a02b40fe81b3065a05aa11fc053208a01746d18e9508fa21f4436925b047e4614258844e847f014c822805d1b4606b48c986c51d2a11f4082802b101a438c11f84af06d108fe029904500ba368c74a8055035a464c362887d10da47044aa9095042a0a84981895d10de487401580a10b321bc43b591a1084a050411f41ad9d2a01746d18105005606840299045263a46140d6914b0da2123c93842c18d5e261a0d6c1a10d5e013416041a180ba368c78381ad0342438a1b4d271229506b602e8da31e0e06b40d19184847f0c5411f82711b850cee0b78e94835b01746d18e95021606b2199c67124b906b62ef851b2326157484a8053208a1b1402e8da3073600b40f38e9500aa001439e8cc3035a020c437886d240248748e092d3267e0aa4156850d22961f048b8833306d213bc88f84b10676166634e88f486770e6c19d8599067a23d22ccc05d1b4600b40fe8bc11ff10cee2ef805d1b4600b46608cc3233e204435c898926fe235c0278ff9067607f2277c4330d364d7c92e859f0b3213bc40889890e021eec4a843339d2a146c8c9855d212a01746d1802d00aa014c82281ad01060e6c362850d229600146608cc31ed601e42e48fe10962447c34d833311eb08fc7fc47c18a5e00122aec053208a01746d1802d1d2a0154002810d25b6229498180830312068c25184911ed646148b8914b0dba23d228dc05d1b4600b402990451d2a015400286d312f6452c368824d212a04349a288a52606020c245848522e2447c3c992ec889f20ec8a5416f80ba042c6d1405380a6464c790816e856f1aa478842298f820caa0d6c05d1b46124415b914a80a700140d6914b0a5e06b48a582b700ba368c74a805500a642540868229223e00c404191710efe1a6c437920124ba13bc9af863710e2247c2278cc1198615842f7851b028e2c3c2358b248a3719242c68932845300140d6914b00f60adc227805d1b463a540299095021a01547bf8229230a12c478d8b0f0a5e14d47c781430a360e46024845484530adc02e8da30722020c7bf8871123e21bc90e880d100e438c8cf822d0d723fe47d38e19045245c402486b91c750e4602e8da3005200bc7fc822d0d7a438c7c0829f89624dfa0d6c05d1b46014c84a8e95021a06b48c2829f223e1574017802b1ff2386475285111fde0e422aec6c300ba368c2488053212a3a540869270853f1b0c02e8da30922014c84a8e95021a0a7a0d6c05d1b4612443618e9500aa014c84a810d251e06b2227c05d1b463a540299095021a01543b58abb177a113c8a586c11ff208b48718f81072301746d180550d823fe402786bd0d86124475284ed26fe13041c891708a1b00b4938444f977a157470c8049089e14348c28e3189621152286c44f177a157470c8049100e4a748cf444f8aba38645de843b0a1a146c7dd844f09623aac8c241ad80ba368c041802f035a38c47fc4eab800a1d4431692870f7e3aaa7ddc07b00ba368c78d8f8f0c5a46142e781971ed5157600282b7177a1dac84a805d1b4600ac0418fbb10e213b448f91a10f2e15748b842b7800a017415b8da29f7701746d1802b010621bc90e8fa71ff208b433590e309623e027d3c69d1f053a9635e804f08b52ef63b5805d1b46447c24e80310d36020c43788712606480490e891f12ba4d7c95a86c3229600148d0879722e2447c34d805d1b4612743748bbd1ff208b4871880d230a1dac2b0864f261d2ef6002879722e201746d1911f00621dac0fe87d1233e206c42a8bbd17f74c3c26f4bbd80f6001478d85350ac23e3c2f79184957700148c9879123411fe645e82ea8d831b0c248802f0d3a1fe21c4c26f07a908ae385826e80a73eec0028e9500ba368c029822b06f3128c24891710a5e452a115c05d1b4601541158ff9005e4afa029c05304563fe215bc4a3025f14bc8b84053800a3f0400282b700ba368c74a80550dbe1a74017886f243a07f4196823321c648e48cf92491e0e014c8a5889d0a6a03743b4841310863e0440d862d1f1e492c0a8859680a721b492d805d00a6368a06ec6870cee1f62029c49126c100168ce8005232604bc70c80dd00a63fe45de909517f60de482286c11d2a0e2411990e28d832aec0029193233a03740298ff90d3a1b045fd86f10ee645c493d92c095774674002919301ba014c7fc8bfb0d3a1b04378877322e201746d1805500b62aea5fdd1f11ed603740978e19233a00148c986c100ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8423d5381915e23aa7bdc4891ef54df69af82ea972b13dc5ca522b891648aa9bcc77110e70a9443981b895af2b5c5628ab905ae2c12562c2d305b62b1256bcab315ae0b8456553758d561cec33f86fa8d77012c35d46c180b61b029b9c703250d4dc645f9367914a240c23440af812a041c05747458e8a49729b2d25d24fa020a9afd21d11754d7602c81b8a6b710f42a2486188fa21829abc6f909b11c7e38f872b0d254d2e2b7846b02024d2a9a8c8d111d14d1e384862ca68707c40f782c4a68347d4022927aa67b05e40bf8026a677182c2ed53358446095a35dc3530d754cb613582caa6571ca438e8692a6531f543eb8692a64f10440c081cca64719243258c82a6431a0433a87d8a63f47d432383f70382011422d929d0e5220aa989c41102fa0722985c4e50a3e4c2635c836526fe4c1e06481c48bb318ac2ec52ef85fa4bba97ec56926b14bee205841910b94bde87f8d83090a44aa3d0c78d0f414bce23f84971aa54bbe10d82c8a5db03bc23b8542a5a703d404282fb028d4b3e7c7853ea5830fdc4134f7f8c8e3dfa93dc64724f50f0e1d583c28ecf15ac92646bb8d76082a166c76705930b341e882c8a57f492c2cb52918eba4a4295ac83309de258e1d58962a52f1f747c05291882e2112947c0c323e94a1631f884b0cc549ee1fb81c0a4cb0fdc8fa851724813dae31f8f6aa35710848d588329e3f216c78f51f18c7e47c20abc59302ad492623b92e8a44f159c32f520585ae098438c80a904f947ee31f88c0a3f31034426842aa3e3216441451b78d024caa8d0c64106bd467e38c8c8aa33b1f0c2cb519385ae21f28c2c63f10b223028b8c3e50855452e40884ef1065447e4298662a1c7101c78350958c822302822c64125dd3fe63a088309fdf22c443481b69f83215c187842e9f7718c42f786529f5b1aec35b882a8c3f0d0446188c911ae246430f85a49f43098416b827c9eff0fdc41448ad89ca147a1e1c7d107b63dfc473842107860f0413e8341118e22b27bfc8ab118a3dfa7c3c3c106813e160ac85a29f0316342f285b89eff09f41e283409efb1acc3d04f6b90aa4bba6e8c4eb1ba13ca611292cc8e431cb439086929e470ffc5dec64d17793c861ff88329e3f15cc3324f1181ea0b123e0c2ad0b711eee3e087830c321eec4ba4f07876a109a755c64b06f13a56184939690f30fd443c4e19817a386271dc6d90df538d63a088349c3302cc0134dd181d2027a6e1c6b526fd368e110838e9a1f212c33048798c7e21e2685c6410381330e2b9865e85530fcc1544cc1912224b243cc85510f12ef63ee8832855319041544abba3ea191c147882892f707fc1ab40c1818247d24b1c7d1102123d623a869291b707fc14b48c18aea198a43ec7410f811d26320874890f31cc4414486f8bee14323e0c97910691eee48984fe8e93216c9774333882a0cca35ed24b0fb1199e1ae859987a60a5a2aec42707a20a5a28dc0a1036d143640884ef90ca2682261c8db134912ce22285e3222512be320933888c71f94419444f82e60dca1bcc4030fbe20ca1b4c3df0c6e02a419dc161036d0cce07881ce856f03c416542ad926e2692154c0c103850a1e02692188463086c16240ad8c8247ea02ec6410385015e02b805d00ce0194685405d80ae34cc0318d0e80af015c02c805b1e51014e3548f82805b12fc984400580e246da001c0ad005a01746d18003005200bc0188ff9223e1ac49bf400384620014001853b229601746d1853322e2122c0298f1e8463001400180ad0a76452c02e8da30a6645c4245853900a600b4437886d2402487492d883b08ca411433381ef00e608dc118823b212a3fe48718f83005e48e492a81fd1c32467c1388335012e3c1c02291c5223e497427680d70376475c3168151004d02b6029802d000601746d1847d015a10ec25984c722964614143886f10da487492d883b08ca118c82286670b5e07bc0398237046208ec7b590951ff2438c7c1802f03fa386419a8097009246dc7834287805a02b4261917108fa014c02e8da31e3e00b405684c7230a01746d18749244d06863688214819b1f6418f937c815b02b484a8fa1005902b602e8da3223e00c401686f708fa014c00180050a6614ec29c91712296049c041927110de199c3689201243a497482284ed09e608c411d8e191ff2438c04b925503fa48e47ba8271065a467c78387d9008a492c0dd80d680a70014001805d00a6368a016c003000a01746d1802d00a7016c029402d80060014029805d1b4606840148031223e00b4783802b1c3202b47fc86bd050e0d340668ea4850f02b47fc86bd2326000c02e90e31012467c1a9820b050e096c03982a8819b082c066816a8553025c21d81ed004e05449328ea4834301746d1919309221b0c0568ff9251e068214fc22b07a906b60398e34834301746d180831ba23df2056c05d1b46464c0d0914b09221b0c0178003000a14cc05641a1800614ec002416f856622dc46040ad815a45c2097c553066502b6092927080a714ec8a540039f0a02b402e8da31d2a0154001911f00620cec041886d2382014c822812f268a4cfc84a836102de464c34d81a11f5a0ee20d0cf85015a01746d18e9500aa000c88f80310676020c437921d03420cb41a68f8682df014c822805d1b463a5402a80ad0006447c018833b0106) (ReplayFast.packedGroup 6 0x531620187e52546118aa61c6b1053147de8fb8340a9831f7c3f18ca4a87b1aa49f0421fa97650f406940e5a3ae0bf420a920b28ba087c07254bf801605a2a5ec35900960d5aa5dc0150016034aa5cc0210026033aa5bc3a7296d32362fe85f7191952de1d78c3ca96b25a43a354b38c1e16e2440d21d110152c606981c4a8bb0404a2e4bd197a22edc1718c84a95f1a1c33f87f69e5305f479454ad83e207bc16354aba0aa3e2413c8ddaa953087c16454a78fca20da70fc17d1c3d529631484eb2785528e321872f0a1551eea3d92c0993b17dc64e54a18c8e3dfca38870301b14f769ee8092a60f19141f79306a93f13943ad8540a93b17b463f444f8fc6113aa4dc2ad0b6952662c9862ca82f0fbc0b29416a92f0dc44725423a3ae508a9fcc3ef0c8a24fc22c93f9278d23d62a0854309d223d2a4acc7918fe524e32687e508c6179c2c681730f81523e03c8184a90313942b485410ea252026d1c4111b454f4618f93d0a7eb4fd4a478bf4a8ff1394a3f46fd8dfa0f52a48c03f02d15236321948ca91f0b6416a8bb6a91b1cbc4154371880a22cc1b8548b8302514aa10c40123662334a1088d6a82b1034a0a5489a66e147c96bc04925ad521e42b842aa3771d0420291bb1c69521620287410565520e3778786a90315a42a087570d261c7ca3fc6b90a3d50564289414a8fb185c34f85a4a8f70d4493d53dba7b607323ddc55305ba10143a087baa8f30fb493d835128e551de323927b06a220aaa3ac15d18f151ce32391f5051e20aaa38d3af01b21b6c218546f8fbe20427fcc4011ff151b61f68207285951ae1f68207287d51a6205842aa8cf1b7c3b45465908a210c3b093d4a8c70fb43eb87351049518642b842ea8bf02dc04f545d8ebe0b22a2dd26d039551662368542a7fb1c849fe8692a8af1f7462b5455890635c2a29c31f071d4f7603593dc831b063468452f5a5ea0732a28c3ed02ca031c0de544fa4da0722a26c6290a89512e235853ca893165c3165447880a2ef2a22c06b0309510e36d91b70fe551064688374a87f00f414a543d801e0612a1dc227058d50e63698768a86f0c048d75435860250ce20591ae820b37846a381051c994ade12e825500da4ada717c06d1c5d368e0be8da2a8631f6c39e8830a85f193471a53a38e5a4e8a905c415241550b60638294a85705cc3f28374a8530f4c1ae54278c3620ca905c75f241550961ee83db1679508e93681ce9ff31f7c7fc5421855620c29e5c3ed27960d52a0fc1ff060a0a629fbd3f70bad507623584d6a8370f541e094198e164f6240dc81b23ae4ca2218d1d70861505e1018354a82b1d6c42254139092481aa08c72f2481503e2358542a81b1d7c08092fca7f707cc9fd540b89ee4282a04c90f09f90dc61b582b085570f141558370a39f0c848e740f981f603e2983c165260d501e0478258a80b058c0b28026982b0b641728c14a80709a41ea40e587a60f34072540187a60f341ab535b887e4d6a9ffc1cd23b20612548c3230f912a3e5478a910d254836080920ca7fb13a438753fb8642009a9eac7ed27a94fe60b18026a7ef18ac29e40e5a3c203941ea53f585b20b7c5cd53ed87fa4fb29f9c07509b54fc60e181c1008a4aea9f7c1ff04ad4fb61fd8be6a7d70c8c1ea53e98cf219d43fb53e786460d729f2d3cb06b90d0e1f68342a7c700740c253e1a38607f29efc7c30d254f7603483c0a7b705c41b953d9813a09ba5e8c2e505be2f421a1c29706860f529ebc419108d4f563f48692a7a7036c0e753d188220f529e7c30503fe4eac1aa53cd87da07fc1828666840b081412e53cb87a60a729e4c7510eae1a4a47ec31f11f94f1e1f781c0a78b07fc12e53a387da0bdc1048265052d1d6623585da8ea71d4c3ac8692a32710148c9412f8aae04ba972c47f25c93dee08a8f7a912b122444a4459801a1162984c6b9261138d62028e34a4cf1394933430788160c1a9c5c6a727452b1616c8ac4a68b016c9c54abb87ea2aea4bdc3ed12f548c601992309fe700ec7f9410982a6042240bc05f26891c0640b8700927b205c49e493b902e24ea18ec1eb0639118e2018462a75318f49d453938db64e4a0d0c067034147e61f591f89a1f18fc687474d8b961d3296ec07925b94e9e3b886c9054e1bfc3a3434986924e9a9d2c6b9274947c61f591f0a583191c960534d89964d3278dc07b1e354f0e0e1934101a54b3610d92cc88c7193423153c189ca159c2a0530988a6191498453bf882a04040e85267a4ce148297fc18125fd4ef631e85670cb90dae8d988351062186c1b588d6a7770f441e48303052d4ee60798140a76f0b6c92f4307860e10b29dac85724054ece42d8662a76303cc0e74231881e08c29d7c41910854eb63ad80d8a7570f4c1e588da8b330fb42cc8356a75313942b38524908301cc95b475d8c8a070a28cc7392481142e2b49336882f105c3ae8840878310640e843778a161464316437586ee0f041ba53a7829e08a29d2c04d08b548a60359228a7470cf40fe5397a4024e5a9cfc56525d11fe608887f89fab019c7ea539b80761aa492a4fd58da23f527bac6a91ee94e660af815d153d147635a80490a3a116a9cbc69b24b94e563688954a7271c0c41c878b0ed14e4635a8452a71f11f4041538d956a02a456f538b890a11929c3c059010536c624a8db0a707)) (q (ReplayFast.packedGroup 6 0xfc4985951307e254ba985c64329124c2ca465509aa1254c42b487a704ba080c95d885723ea544aa9ad08b20a2202484255338cd6114c4b886b906b554c6190953107e2190ca44948d0e5e4c2aa98c3f110ae544ca97c64727e154261db9508998b331422a552d87e251daa84d51307e247d49a0927b257649461a8948c97f71cc43d743218c9e0c8418783f10f4a15bc92892b110561f5c37c84dd09b21814a2584e517f6116a9f2cb7518ea029458345f18be217a463b52518c9e4c3c190830f08d601d429b843d0f4a1be42b784df07e2544c98f92bf00464fe2807cf3f21a20db480748ed923223b2190c6f90ade0c8426c9251076e09744928ea4a4a315bc37c832109b21ebca918bfba4a2544a190c64f0ade1be43d7853708d60c84a918bfa8643080c12e82572a1201341f8881d10320c841ae404f809e4f92a95c865102554a66688d8509ee3582a93c011002654961f89449a65220aa928c56f256205949e34cc987a20732662c3ef02ca01240de411f998a494408f81291991199e31a863115510d0e321851e840f0044103834304d24ca4333432186425122a91c7290e5e116aa24c323289154861f793fb06b20d5c0f69404a57f547c32392bf1055547e323862caa3707b4a8d49afaa3e26c416989aeaa3f0b7c16c89fc817f02fc013540ba7ae106445381cc94d7502c86045ef8bf217bc535551d8122051aa8dc1ef04a55466894915709223602333c3ed0ccd545e190835caa2b00fc1ae55138c9e078c92181d715454f961f68049009a4f92a84c2390c0a137aa83c47b0d02165aa14d29b05320a5c0229428aa0b135412884d6a9e70fbc12e825b040622742a286290a12071281cc2a7054640e2a50c2af21111d76061875ca907378413c8f90a8d318ac2a253e3874e2baa00ac01527c5510e2a59482a37f0ffc8df8bbca8371a3433d87d88cd319a47d053db88224ec2903c0f31f893df69608f7d1efd19a633488a8a3df50b48f782bf28362bd457283a1240e331e66394f2a40f2b9455683e1240e2b54a0d8af508020c6420688430fb62c740b087d106824f6c461541b876a47e28f7d1ef07360ed4a0d942d88164ec2a0dc2bf16562b945948af506321f7c201840b039a48240b88ad506e64a847fc51efa3de10ba9efc7cb104d47be15f830d16560be456a840516522b94205951507360ed457a81cd06321f7c8f78ff8a55316cc78952578c8e10c237ec3b5076e0caa14fc01d064a0a7a15fc6fd070e0afa760c20128590e1e20c83f723c252821c0c38107710dee1c3837a998f4ebc1f49469083207341c08fc501b20dec1ea8301283133169288cd1023a351215fc2bf24852f465e8811f024a332a5e8cded022e355215fc2bf0dfa10349544979a3ae4f7c31648e18a7614cc26a42bf857e490a457c337066a3b0215fc6fd081a0fac9d780d923f23f140e682bf28320f548b8837b82a60dea15fc2bf115d0dee3e2832a857f0dec1c083d5057e0f02457c37b0702506a37ec8e1115e077c37e8c8691c322bc0e98b8e915f077c4708cc71efe47d414280b70e2249ec96088af190a1464638855307ea296452e8bd1187a0d241ea841512f12f469a084111c3e073219dc3e1067523864578c85176e331c1fb8cc517a230f4470920917e92f464578bd102064c9ca4e8605211e49069048314867718e419d4cc7915e490a662c7110e32490463848e184c20b743a084032a2d22be47083eb115d238637e92092a0e544ca8a881524ae0ed41db8741080a0984a8295090fbe3fe418c83df134e23846629443198d545e7fc89a3116e219c15981130f0554561f59468aa27074c37e8b8caa2346fc231550f9ff254362778812aa1722dc4d18ff8a2e30edc8b8550983a62d6aa83c1d3167954160e98b64915f0c049564331836222bc19881b6aa07102c0e6550188ea176aa53c403294d535e0ad94d6a9ff02848fa5009855e4022a7ec3d9068153ee0c093bea84f0a3c18a5421a3662054a139420a99f1a9c92a532d87ee191c20a91f526824f0c95d932c86f346cca67861b06f135266a38d49091a350aa7cd4bb23e553de0af91d2a9eb09841ef885ea9e70fa49564abb95760c52a78c39f06813056006801d02d925e66428bf5182a1d044bc8ff8a9df49ec9a0816c8dfb3dfc96083f7081651a48fa927b085a0ed41a482f906021bf2a76d1e10c8a24fc27291d9284514661fa8518a9d70fd41ea54e98d721f62a73c5331f8951c620c91e128e220a2954c3e7255153961cf8372a8e31c94a3848478d264f543b18846a9c71f1c2c9832a9837538c60d8c26a9c70eac1d08c3ca9c312e404947c98b2a1f22a6fc403294e1f940b992a2a9bb3a0c841810d1b19145628a91d6a8af1f7ca2b54db86520f52a6cc01d01a1529e32694a6a99f0c64a6754d782be2e12a6ac1ed03de095260acc1505ba32129edc8cd27b547de0b091f6a13b1f7c84e54d3807a0342a68c1732989533e40a87df28414276a21909ca99b0fec1ff8c5ca997267c5de47cf8f7a1fca3e6c7cd0f9e19caa64c7d106815226321872f09ca522260dc3a5183519a68d98e3486630cd4198866904f522be1ef88aea98f2094463c7bd26421fca1e3c8c7078d4bbe3af92ee85770aec18a5419857e5062457c889111a235c45794c6a363086c17c840b2361531e1e2832f04f5) (q (ReplayFast.packedGroup 6 0x54c43d394f2aa6354c424784a5093643ca116cfaf2a7255ec3d39577045955ee21d843d29e555de21e843b2af655ce240848d1ac93ebe7d79572845b10f421d822caa7319ec341847d2aee10ec21e95390df6363aabbc67b0d0611f421e957d090255daabec43b087a11f4341867b1abe358c24686fb1ac9034600980210cc21904068557b9abe55e624c8d74aaef126437d8d74aaeb18fc3304d938a66364aab9c43d087655cc6b18d7308fe3602ab9c43d087655cc245849721e155ce21e843b21fa12148945571887e1104ab7c6590c5955b63d386faaad7019c152939d037155a623e95678d0619ec37d5565887a10ec87784992256177ca50847d0cf63fc27d7cfaf087a10ecab25455893a5152ab2d5651abe121c6b05565892612046b84faf89363eba0f4c1e903d6217aab1c30303fe0a62ab0c571087a10fc079853ea43f0f942164faf887a10ec250848f21dd1c6e33a867f0e7519be40b866f0e353eae1b382a50425020e20f8fae80ab015408784a30105220e1178241202e418c7d58dfb025604e4731888321f93eae1209063045e405c3618103243e122487e81331f56398a90fc22f202e0904831921f01e6398a34ec69d0de1557eaaf81230222339aaafce4d0216351aaaec6a32a9d4f9e31f93e6aab701649bc47b38d8a049c3bf87b2aab301849b046258b1a18948e955578ffa000a9a2d25b26894e1e92195131606075455647b38de21ecc9c35555825a4aea5f5c02b0236020a4c2cbe50fba2faa451c9851145554e5e085791d495546368881723864e6a9f3c3eb27cd4d7e9af82e8aa9f09d492a554daa9a120c2468dfaaa9b37dc24c8e029f5f04447d7554b84ea373aaa3d35f05dd551632a8f8eaa7f1b4c36f8256aa4701942d98468a9e753cca918d7eaa6f14cc8c554a1a94244d487d84932281549e8479075090241aaa91d0fb09364502a79d4f31b32121488a54f38902123c6b7527780ce0a940dc927705d15286a50911508fe4582a50c45d090e5282a5fd0bb090242baa58d0b109024282a50d109090244d2a3fc33704ea07e2a39c33d1d8d350e6a084811a8510a61f283570851512600b94bea7fb0fac41253e790b2209a9e2c31929a14e2e1f5885908594d6e2b6865ea6870b84210530f87d6215ca0852bf873a1082952c81504c24a9471a52b58fba16f28d8c3b523614a6e1fa9472a41b10549064f7b80c23dea81cc03727150c1e1f383068f930ca43e44e81805e05d21b5c40306d5389e0388e26931f019c4c74daf87fe4ad2677c40317c1206e2e481068ea30ffc1fe83fb17d5166607985428643358c24a8d8e8413081c7228e89054a3932103d03929424012072c0e5062203942bb820581e6051a089c125022633ba08ccd8b02163a02083c07908f50416082810719ce04646d740e5840a03943278321040e1e641f6878b28521d443ab87972a8a4c3c9c24207840e08143cc80e507da1e2ca1487510eae1e5c190947f2a8a206c3138647270a4a6c21e820927924afc5484207840a1e443cc80e50f161d5c3a8879709be137429a820707da50a4aa2881b0c861662103c3ed2852512410352359aa2120c6a9520ba14a121485a404f809e115246dc69304d24ff21a6c2a51c89081619080e5069a08142a187ab0f4e4f121a7d53104590d36072873106420fb410285450a8618a43d594a5069e0a5c1e881ce845b358ca9b8d8e840b0394398832107da08143d588db039d081607287310642150431484e9294a0c1439883ed0f5e50a436b881a840719d423d4107820e043466940e58c9e0c8407293e70f161e8c2a0862b26b6150c40c820303de1b9403d92352656229c5484203840603943d2953e84070c8496280e50f16193c9f387a30a8213ac31485430f4a1e7440c951307e24bf49ad820324160b2420a934307a608b403d940506b9080e1028257069a080ca5853e78f161e8c97e935b0f3a51649f384df0f161e8c9878542a7cf20641f895231d4a004402693e726554afe45381ca81cb0c8407292c50f321eac97e92bf2a2552961f8882aa57f15041f794a4a50f0f3c0e7438d89d614fa1abc3cf07920d5a072d4332a4e0e3419080e52a25081644e92ff1e3503961f887a704ba080c10287970ad2191c41587d506a603940e294f32a76142497f92be871b549c190951b2a8e1e443af87570ea2096c102881b2a8a189c9c2843d00f64a1c91a838d1521551ea93951b064215042a187af0c5213a436b954587e25512a93d52d06424b14a89547f87e21d443ab84e50c8652341a1947f2a4e4dfaaa2c81b105554ee00e800f01a50c86aa383210f321e44a9d83b7278916667528598aa770c843cc95450f224f14aa3542983da54ea94dc3ed2851081e1f6843b040e52341a7953b2651081e21d83ed1d4a0a5c94d83d1009a081aaa4c6471055551eaa383210f321e441f8941927a206b412d5449aa3e191c2209448aa8f0edcaa2c3210f160fc4a3b9512aa873bb40da8e0a935b075c4d65541893a43f2a9fc79d04b5236e1e888daaa7b50140e04321864254f41849432aa7b0c84182953caa6354c48858485226d54f6190873101ee03f4a8983ed0c8e49ec41591d7280a0d4ca9dc1f1052d54e6a988d632a6f120c6b95531892212748785509913a4c9c78d530b84ea09cc7064321864254243d287ab061e) (ReplayFast.packedGroup 6 0x120421e904d0a2641c2070c22d027204cc0818021093212040ed843d045e144c7028e71012a091411c8fc9204e014c02f82a301c1144e128822c845f1264240847d0d0619ec21e956d2169076e010822d03b609440fac43b03e9076e010822d087a10ec0ed841f2a4e093c0fac1f50902123488d41f5887a10ec87d8499228d076e21e843b297d02ae3208660810710f421d808321e6127c8774083891a121c87f4021845a10f421d80830042548c127823d2af602ac80b81db29421daca9187910f3a53cc9d0910c83b7020c21d80212ad2548a055c43b01060084a91847d0d0619ec37d808308fe008405591590876548c21e879d294102ae0418021045a10eca91823d08fe40b4033825101560924758824f2af611f4341868d01a2224c8e081b9117e4a4c8ad836122be559c3ad87f28157428c23f90bc8043076c116802104923fb4041822f00ce07d40ed80ab087644548c380d1015e224c74791c1037254da117c1db045a008411e903c83eb08b40108251047a093c0419051200a019c0fa88932382496c45f929306c2423480286d100ce1a0c3468f1d0fed07d621d822d0042093c83182491f2202ac84381db273607ec1388de102723dfca5c41db804211f4341867b2ad9034613a939a815f09d4aa840218156020c116843b03b602bc3b5802122163a148bd86a10a261e5c3d5917d210a1b2437f82a7274e03440fa896b206e111c90e822f2a9e3f8a289d181004302bc0ed80ab010608b421d86c30906398c88680210a2e405c11a90630a2610ec0418483045a02bc36181db1cc602ac88686970a2a3edc0108517202e08e4851889703f20cb419b941b2221145e3b5843b0a2e418c15188170ff2228228bc43b0f360c1417e910f055e2802010c083090610ec11680af03b6398c055910d0a2a3edc21e8013004209c413a82792afa55342b480d28a2b1b0c120822f20c6405c40b88a10a2725b49d3910f0f2e4452057c22d08fa006c009809303b602ac041822d0876040c09c813d2afa144c8858e8522f63844030803504ee13dc04a9315015d144e041822d087a10ec241954d221a220c13b877b0532284a179c533221d07d68bd86ff01a21d1c81b896b045e259cabb934883b7004c23e801b045a04cc04940d18d9255aa055c22d08fa02ac09c851701a102ae2898083045a10f421d81db020604cc055879f0f1a1e8cabe918109065534441910f1cc63edc0308095054e3e9c070c88101c1076e23e80d181a21e4c3d191810106120c21d911481a31e7c3c940ab845a04f406886890cf61cec06083f503b60a541e880ab1fd9076e1168083004a004c21d8245049207fc0b381db0906220a0edd0cb033a3bd2068c6890cf61cec116813d07ea07d414a83d1276102ae348802500262074a114083845a10f40128013087643c40419025046a08bc11e906f1f8e44dc01d849522520bcc44b887b01a2040c09981391cde380c04a8273015606cc0da81691dc50346116843d0106409411a906f045e3f1c11e9137087643c424a912903b611f44b08941227209d450982990a2a1624ab880d0928311f421e822d0106409411a906f047a44dc21d90f1092a44a40ed8961139e1e4c28b811d1c051e4e2c495712ae90bce21e843b21e21aa401d801300423e9c4a0954f1c0609c451441db887a08b421d90f10106409411c90b3046a41bc1178fc7047a44dc009847d00361254894876b0126040c09c8e03083e09ccaa38fa6810710f421d90f1045a11f400d801301063f1c0ed90b3049609448379137092a1b148948093026604e47378e03140a205a0edc1db087a10ec8788083045a0bcc837824f226e125489487ab22810bce1cd843d1f8e083421d90f105a20954179841f0ed61aa401d812922521e4c3cf913b22720a9413a935f2a9d0bce21e843b21e21aa401d91410ed61e443ce913b22720a9413a937d2a9d076e21e843b21e211f4341867b03b644a424a86fb226d076e21e822d08fa1a24341867b0d1a52d41798133139e4504ab88589151e076c8eb864513ed0bce21e843b21e2020c7e3803b045a004c0108e6f05e642cc125825120de44dc96d889f243a3e9c4a08e0304e209d4514c13901a6145c89c42f3887a08b423e801b00260bcc837813d01250bce21e8e6f296a020c7e3822d054628a41798111139d0bce1cd843d0272380c20f827314c60bcc50954b5887a1bbcab49136940b470c7d34083887a10ec878822d0492090489b906f092a1b148948083026604e47378a051c05020e041843d087643c41168249226e1254894824120de0914859847d083e25844e78a63023a10bc70195710a2a16224b0c43d0ef6450489c95710b12144e28991d6810710f421d90f1045a092489b849522520904837824521661dac041843d226e1b14a5a843d20de1dac21d90f1002600848a087970f4644ec89c82a50dfe15a43a380d312d6380c4b38960a96b10f43b590b320de44dc20f86c504e245043cb87a3227644e415286ff05d252d445c40838266020c737557daa4604f4842848320c555ee83b847f20c53ac621e843b1d6205d274ac3e71d2955de7f1827522f554e61398e12aa47548c87e848322ad548e244847f221553ce8ad847f221d3ebe831848520dd1e9e3669522845b10ec21e822d2a6211f4341867b0df610ec21e822d1f5e)))) (q (q (ReplayFast.packedGroup 6 0x497a524d1f501624d0491a8c3f075e0aa45d883db14920ccc0798be924e20b4c8df8c58a4e3378c0e5526d9fc6210a922c5670cc548d65249203246a316a901c3e90c82017490181c0a46b0784a168af6a4631f442d252278fd61f9c349520ba88a003c9295203aa0640dc96251e5881653b24b6c265058a477c4b68294a3af14cc06c485390a610344214005839e00140e651cb87e2209a526c63f10863f8c42247618ec61d843494291892e2932141c28305220f528e3d1cd25e1461e244855b24e64d828bec031092e01649b25037812e01140025027839e0f240e1500980d204ac9bd4ffd8c7e0fdc0e0805d2682073c0e6809700093f8e36d88290e0610c208cc7030dba1a4a089c11302313f7620c91d88a43114406485209fa3163432485b69f5718f42be86628d8f1b1c7d54fc98092147422d80138d7220aa002c01300093e9e009953c9f0b004ca9048db8026236a78ec0132a493c1e00993fa9d63004ca024e1f8026387a423c013108d3a9e009945a9d1f004ca404e7180264fe247ac01311e9394600993c89c4f004ca274e1b8026519270cc01324d903e600980f89c0b004c9ea4df380264dca390c0130e411d4e00987529bc7004c99e4ddd80264caa38fc0130e3d374e00993289b5f004c70c4cb38026389a273c01309cd32c600992948a07004c281469380261a4a013c013004d2fae1479554952f12247539558951f043c938469d8da2019c09792e50d392a0e9a2886c94c7472c57d81d316d12976032889494ab00f47e84a4da46249f45f54a478b92073251ac511257528a60378ffc9447016413a937894271b440339370827304e48f94a0d807e494a502c6750fe128060a891d913ef0f240e049f18c824a9c2e281cc939f004c9a0933c87a70f4c1e68354817f386c0ba40b5802602d405f49c9802602ec8e349ad8a3a53a441545f18be252724b6c0130d6e4dca4b5c96b12da38242788dfa92db13d427b90fc92d7456470984f3221914563ee8dae887f1cec41542b79f0a49ea00dc9271229004e009801b087d04ce20a82b68037006c009c1330025006e327801b0a2a55840f18a4c8a2b50b40998013087f10fc28a496185ba21f6202887c9283192c71a48839ca6402484c48819ca2401c157909690f708b47554869909a49123fcc10907a91e4e3ee91888eb70b8c3c346fd84f209cc83d46918912128c6af468d88220732189c3130d13102c9da4683a17e428424190b08cf7213490146138ace4a122fcc6fd07a9145e39c83428a2b07844d6433f8922358200dc47d0035059e3978f7e804b0ec42154013867e29740b389f10d22009400986470816508a289c3e91e0d0f1e3ae80c10bf10cfe21f833e86834b043d2882a867f07544f843318c721f448e942e98c8e0fdc7bf941105d10cbe1fa873110490ba639893c2845f144c9058d5882cf1a3433d86830d12059c547832f0736145c5118515146a0f8411783c7076a291c18c8341118646cc7fc8a97109a47ba0b3c16710ae0ba20b3c331065e0e6c28b8a230a2a28d41f081b3036208bc33d8025002628341058261076a059c523831908020cfc1e383411186232446b88690c2632cc13981b6878f1f44541433f99620f1c19f4331861e0cbc21287f8865f1d6c180851714461a3433d86830d121e4c547887b109a2a5c3a08405102a1da43ad82d10a2a28d41f081b30362004c506820b04c20c344e494b9014637cc6e98331065e1834952487b8f261fe628a91ee8f270c3c3add461085e1a3433d86830d122a3c28b8a230a2a28d40d9822f004a004c4268a970ed21d040b383ad1d9d145e0e989c901e24b1228ac75b0a2d006e305801a845f1454117478d861a0edc217475b83aa297418694328a2b191c0ac8a8302be14522fcc73b1efd145e0e989c8838b0fdc0e2422f845e27c228ad3c7146910ee1f2843a8a2748d4248849d213d110642e82be887f191c8eb443da75625ea21dc31f07620d62183c31f0762101c1c742e983ae074c0ea89c9060e2972117c15d150508b68f2865283eb18fc9ad41db83b6045c0918de283b7352c08e8cd4827b14cc33241338c7e475a041c8592ae9008631e9226803704cc00d822d08fa1a0c33d8021049e144c09e40218042020c099957103e9006e00d80210be62952070d0731f1a09e46ee4083804210f4070808309021264249912a81c30084116843d0876038424084930492094475894b10d5200ec0ed923903fa44c4196941a83b711f4116802100360384240849304923ac421e824f20da10ec11e90230d0619ec44b88bd0df65284ab2876b0f3a44bc89682a504ea0ba2070c43d01c210ec1168251213e06ac010413d9fba1bea070c43d0876528421d8021090e55a43ce91010f22440c3b5822d049e418400d8249047a3ac480a827524ed006e01080e1090e006c09e8083087610f411682512962093c20f9060827b04f40ed40e183b6038409ed571026700842fc85f31505038621d801b087a08b40108083049e417c128841f213d006e00d80210926126424081db045a11f421e824f225604f43d595710b1210fc22086430c59006e070801308fa006c049822c81c3076c01084810932124c23e86830cf610f40708133083e55b48384133883e41b2070c02109261264240822d087a038489582512161038607080210932) (ReplayFast.packedGroup 6 0x3a644dc8d1305720d8a0f9c1f303aa008c0f889d513c20ddc72389d905a609841e3920713ba0e94011868503de1a3c4fc87f30fbe108480388e523660dac755873d26e627b21e3d3db06ef29444d441f39d320f1c0f983fd14a20ddc4d8941313690f1e74c8103240e0dde011837707fe28ac72389d086ef008c4dc8a65080a391c50b4363a6ca4ec215cc63f0b0d07761f7875c81870984a424023938a4f1401181dd27620f241e3402386c627142b5802301864fe49d889c480471a1434591e1057227141b18643246a15ac92684e50cfa0044011868f26fe512c2cb8376a3c327141b18643246a207c8f04363938a0c341b1920713890d8e9e2940527fe4fec0ee92b50d0a1a2c98a82b907ee271433e81ef0d1e07b400f885d0aea01741b1927b025a4dac2a18259097648fa0eed3c5138a07749d8537381e615d49b95405860627129ffc9c50d1619f4181873aa7f74f149fd91e1138a04dc8fa81dca7f727f44e253f9938a04b434586850022007c18182b926b2035a9b9cc5f0032008c2a193730b923e8a9e2c3111389436685590d9092a43124e2c9b5061e26d47b589c4a7571054a75537d8c8620aa9b8c5ff0cbd4d863ee8bbd0bda5432998c25b00820952970c32502ad2a3eaae827526f916962458a8e82c318e40b085a4a3bf0bdc8ef52b587ee552294cc00f00160612936c65b099a182237ec6fd1bbd3f4632692b48bc317847e845218c8a1482198c1610661497e2479572a0931254a2a5047873e4f12387c8490e1d3ff698a8ffc96cf29245b35003a5ea4ffa1b8c81506e1087e00a821e86d720541b5404fa722013a7d3c3ef1f4d236e72888da908f104c423444f874e113a155c40105553c261fa94709c37104c70d4e9789ca15ac2a04da987d6103452fc84d24da21a2526c8492821280e4258a4c935f0b444d781f1940607c24e2c9c527f626e2501c3f5266107ce9b089b883e307c40f9936529d527f61e493b091070b444418e97054641224d7ce99140648244fe89af2006078c50589f38c82161e2c392e086c71904010835f27850bee206929883bb4d9416889b506060bec1b181dd13c220b440a81d5200627644f98411075e098492f949713b927861ed83dd13a907761b19365136a0c0c1e48e9903ba4dc431f89b50d1619f452f41dd883207721b1ce9926ca26d417d8a170606280c13089e107c60d8a52fc84b10523eac39d436393c206c450b8a5f07f21a2c34281ef0022008c3478419082229943b493ab0fe628e440a8ff90fbe411c4cf885f06c6439c1258da9033605a47845365a6ca3a644da868b0d0a106472392fb0ed24fe2995c647105619f4347932aa7f318fc00c802310ba0d7c2ba841118be03cc0c285c90a854d961e483c71d3226d48fd8d12a65751dc3ec43c7936a1a2c33e83c6936b294474c89b526c9272e1d291be936b3a6452889b923ea0fdc98a89cb0d161a143478415082210644d889b50ed2274416d87410fe60e943ef909721ce509c9954a519d324fe452893fb83c229629fcca51020627129d3d25f11ca1f7ca10439d873a0c64a7e53318e6250a21a0c3f70c8e0d023acc5ff0eb1471e23591c6a65751dc1dc4abb8bfe4d6a528c1df14a221644258a6510aa297c9d3931502061a2c342868f0822105451c87f3142e1da49d587df074e0b748739097077251e418a4a51a74e0fdc0818a51265647d2528d3a714a23a6498a8103082a2aea922c351077129469d392c10022008c52884af266210ba528d3a707ee040c9fc932b262a18fc01193fb29de2944a3d85f70206423ca8d92450cc54fee52f82dd082a285a9fcd1f5274d4f561f893d094570ffc1fe8a2aa793373431653ab94be285c3a08a64a74f3a649b048818fbe2202995c855265527ce4ec89f30e8227e20eec9f903ba2a4a9d0c63f0cbd4e2e208948aa45b0ecc916537381e615d47da505581e63e8a801c1d513a927160ef81e313893c462f687e310213bee6cc8f6303123bea505ca0b05a62882782c2af054e400a723c1ef03e210547884a25902a09843a08370941f212c96041c58c8e07124feca0f13fa285c1708a24941f391c50182db141d391e16982d714bd220e39e8883054e0a94723488f911e0da2766cfa920aa09cc6f84eaf9d9a3c1419b8eaea48b004400c84cf01253a6620583eb23c1344e68981e303ae2782689c9ed03aa2962680c63d248933e6680819f035206ac67c4d019a26355c0ce8d009a27069c0cd8ec899e733cc689818f03363a62689ccf31a02061c6894cf3833e06a40c98cf2a6e329940ea89f8a6cb26e44d4c1d513514d860ef81d313c14d7e0b894c4a693105418a53458fca4b9299ed33d268a3b8424b8ed4a68b12142458ed6a67b33f467d847f19fd4cae008801f10f2504406953298ada197298ac3f723c14bc642e8828a5cb0c64a72470f8e3a21141e483d1105218a438752379c0a48da3f5c7eb107d48b610d922ca5772cac3ef8af4a54b4a9486687fd21c14a963ff880523054a56038807927094a4eab98d5ea4fb0b2ca5680f8a4ef11ac9cf527188164bd4a8192c507d647c442c938b08560ad43fc52358ad64cda524ca4918b648d40f18c3e98bf03cc0e54c59882a03c40e44be988323f1470c84e523b1001620a8004949348d461f8a4903be2bda524c57514924a1462f4bb185a6)) (q (ReplayFast.packedGroup 6 0x17dc0fa85fd14d9285650a88b111da3dac54c44a9886610d404084a8942b177c4588a1514222a140ef82b91381284645884ed13c2284450f841b08660ebc993885524f64c7c9609245215d287e0ef89cc942322c44f0863707fe10cc21c82a9057228441d7927b07b6056419985a3144e24b416991bc93c3077c4f082b903aa27d250ac5df116239c47b58a8a84071154229800b040527fe35c882293c307544d549db80de024a4cdc7110f964ad2410c3f70c8207d42198435141e212c6d493091efe43ec884852f107e1b843de87f713c220824b9c4f900361682458c1d503ea22c44f2854b11da27ec90489db05b61d04377878512e646cc7fc942f13be4c9c4f5497d8dde243e4cd8ff891db23b47e248b183ea10cc7fe91f508321054050890f14e628b42a588b1142a0aa40ef89d2921f47d40508ffd082a4d0431f876b09da106c0fa897d121e0b6c4ff835f0162317c50dc5870c0d27fe9a0927b23ea0fdc2198435062a52eca9d8a21278622048ee84eb0c5a173c7e4905e921f10cc50d89ff0a96243a4becffd082a13b40fa82a9141225f40ef89b292fb47d405b82a91ffa104420c934124f618fc0fa897c9413152c2a989bc92fb1d0416d8433086a282451e89b70dde02043c284ab11c625f2504c433086a28240b189af198a22040bf80790fea1f7c87c4a098e820b6c1d28ff91346269c43388ef0f0a4edc37783d9146122c638c83db1f42502445848a986e222a2487c71905c213f4a21890f12f923b642591d72509183e37784a6898714bc89241f59d163a140fa858309863a3c19988ed151a287c53f874105b618fc32f81d51bc627ac31b82a91ffa183c504841112460f6c1308371148123b60fa833309863a147458433087217b47388a2d150e0ff41d781d513f60aa4947927b142a29f40ac8a430c6e23b42d14e8f8c7e4dc2742ce851d17481c0fa4e858c7e07d42c183330cbe4dc415c8a270bbe2a2c54c8405196516fe32083f3241e27640e041f58b7e07d2738c3ff196516fe26181d50bfe177c2df89c313563ff41fc841913a632ce21c84350fba2ef4326949a91b32364a6545bf83be130e70c84c28b6b32cc49885b6898716fc4dd85830986278c320937114ae4a142da8a66898716fc4dd858314a60ccc50c8439086e06c431c863f250a0ae49b88a6714c2295c40a864d098650ba2dfc5bf06c6387c2df8e5188323ff2723c9310d3e168a713c6410cc516d63ee864d087210d495385df241216d450c91ff1342511a70fc1d313c516fe2b68e1b14ce1604530856d1c3e278c7fe92a7082210542ff8a3b1432295c0b98ff90c9a0ab42df4e1f836218fc2b68a530c72205421c843724124dc450c8a57288e19342614e1b8c7e21643314e1990b218fc33085ff24e138161fb89c49bc729dc94789ea8b7f10e421a87e50b7d377631e92109ba7293c4dd928f13c536be21993e70f96169c0ac84af13ce4c3c4fa4da988262712307c5df086610e42d1815902ba49ec4f545a987ca4a2a2d3c5a70c1e16a214bc26507960c9414b91df008e009a689c73110923dfa659c437087223625f4c60f0c1a1f742da4a938c7e20aa37ed30b0df9299602184cb2609297e02294d902d12966178823094a3220c0e64a4387b64d0a51cc4e50c8a1a14500ca010c5928ae1f491e494430fdca974011881a0fac3218010942f159c97445ad8b6216b479d42cf879e0b3a505c5671249280e79d8f410b5a3cfa4fcc069027127b6151805f04212786359870503e100460088a5e93bb00446d449d9802240da4eac011246d046600881188ec300443b049d18022489a4e7c01117d127260088fe2800b004400249c58022280a4dcc011240526d600889ce936300444e440b5802202d24d7c0111f4d236e00888da9353004478e4979802225e24a7c0111d6123d600892569107004470f48478022211a440c0111d4d1e7e0088e8e8ea700447384721802223d238fc0111ca11a4e0088e268d1f0044a11468b8022386a342c0111c3103e600880f88cfb0044702465180221c822f7c0110ea5161e0088de28a0700446ee44e780221c7a224c0111ba510c60088dae878f004465943778022139a1b5c011129d0d8e008850283e7004421841f180221a4a013c011004d07be031935283db1124413402380221c0c36d8978803f0f240e64019880a46e2008c1f31d32008c0f78011003207b40f8931507ee47d41b184190822105400f8f7f2656215412a82530df21e44049860b02560dac2c3865086d73a641b589af078e0b4c1bb43c78d0a1a3c3f98a65147217ec3ef83a721a10dae1bb85ef004607bc33e401f83e60d8c98a84150822106493d91f5004607c474c81ef002207b400f872f01a60ae41b594d504ae4914048812b25821e2c30583c70ca217bc1bb867d840e3932328c6850d1e1fcc01181ef14422a4c4408a42878f008c0f8801f03e647d400883630e5e034c0f681ef262a104420a82b908323a641b5825701225354305927b248a4b043c5812b0d0a1a3c3f983c70b0f282c52c43c7804607bc2f78377040e3a2c74287fb1d190dde0f18a1686d7008c0f8801f23ea00441b1872f01a649ec74c81ef03da1e743c4879f0df24b04305924504a604ac1b58883142e078c510436ba0ba420c8478651296d0d8e0119365262907ce0f98a510046) (q (ReplayFast.packedGroup 6 0x25242d185a10ca605640af87cb036a1d244289377267219140fa8a370a9e28ca0fac09700e210ec94c83b71f0906d642689e28307481c4e3413da5a247d493d89d91f8903fe0af8a988037289c09e84a7120e237407f860f030627ec32080ad267202840ac8823086610e421b801a8307060c0fa860701fe491c48388b0827b13f4253890701fe07d428f8a73248e4b140da85df0279147e30785e3036b129c28f80ff258a183c21a950302e218e40fa84330872491c4298a870fb616ec498869f0b4614cc48388dd03ea10cc21a866321de18f40da83911c01147e07f942d03a6274a253c60f09fa147c0d8863901fe183ca8181710bce129a28fc62f09fa241c31f851f0bbe198228fc0ff27ce1f2c326860f086610e421a85a1124624bc28f85b68c5f13f448380ff0c1e10cc21a862f0c6e238c68089e726724f9c0ac87cb0b4e248c4978be891c7183c31b890703ea177c2f1866513ca499453444fd830613f447189ea89fb183c31c818303ea29bc48388dd01fe10cc21c85f30c7e4f9c3e585a11252243427e86630ae62a2a483c85901fd238e4dc80fe91bb03fc42c8547095318fc33140ff81fe060c52b84a913c606c4307863902ba10cc0fa8a4b0bc610e42d189230c02299c0e98749a40e26ea300c439086e205432688dc8953183c0c180ff14ae07d452585e3086610e40d988e30e9224c449a869f121a168c31b8dd30c0212a23a4c18301fe295c7288a670c9a183c0fa8a4b0bc610e421a85b702e205cc3a448e38c82183c07f815902be4f1c51748239a0229f23adc3ad10211d263468a3a8c1f03fc529818324e1147e0b8950289f3205421c8435086e19343ee8932894f205432685b48307129ca16818309f2270428f815d0366129c21984352a064c9c2e485cb02f226dc42989d30fbe43e49448ee68a3f129ca1684f9094e26e44d5401b8c6e13ec00d85a289fb10cc21a860e89f3129c0c185df0866147c3a488e309f229d425489090d3e1d6c31f93e713ce4ce43e581590b4d13e64718749094e060c2ef8433104612a44848913120e27a405680a109f213f2483c433086e029431d84fa90471d2441148e38e92147c0fa8a6914da208e31b84a70306177c2198439086e47c49f387110f9625ca3a4c51f020607d43a4882314d2282453848238a9a155c53d474983ea129c41181d30e922792411c51f094e15340e9874913cd147e28f84a703a626e44f4451f83a6147a3adc6390306177c219843902ba168a28fc51f09da129c0c185df03ea279441184a91212242c34f897710b247c46d785190e221bbc3ad89d6904707d428f89e50c7a129c2a38557276627d228fc9b9094f129c2a3863f0a3e198a300c0ff03ea292c2a68557149e208c530451f894e03fc0fa8a4b10aa29842a58557149e26ec079851e894f03fc0c193271476129c2e485cb0c02299c9d78fc527ae195c9974601886a1f7c899865b22a9129e0c185df01fe294c0fa8a4b0866072c0e68c5f01fa03dc1e489bb03a612a44f189090c82070434f89af02b2169c3e88a2e8307060c4dc84a68957238c4c844a78306190407f84a706be26ea253c1830c82197c2b980ff03ea292c0c186410cbe151c530920914320b7493d8159094e294a0c1c0ff0c02387c30081d30c0200840c181f513ca279c78f89f5095613e638891f089571bbc2a68433086a10dc27c89151226242c4ba84ab0246510a458d4e70cc9180607f86010106343c53346018c0222c478f9185139922c607f8a3114c1180607f88b10c0226ea458d42d03ea26f49939209136e26cc3778ff90fbe17f41d3950c904326aca1689e2830718bc33080ff10b2278c31d8a4e81ff060c07f89e08b6b10e421a85b4830703fc5208183004207d43034183945a060c31f81f50ed603fc21a80210ace13940ea93270a3e18b47c789df01e6170c3ef89ab0aae44ca0c1c0ff104207544fd40ff916203fc50f8a2d24f605640c182a9137e155c1728a75094f1bbc21984350be6129c484890b0d3e25dc2d3899b0f0d060e93d815923ea22c407f882114fa287c51683ff142229dc3778641086610e4503890701620d7c2ef8a75075e290c47288e711d246cc34f88650b46169c409860d0fa21f6c3ef8e35146628fc50e89af04360ecc0c18394920f281c93d815907fe1bbc2198439086a26fc2ab8a750be6129c4838909122246cc34f88ef0b46169c521860d0ffe20ca07fc1f5143e28b43778641235200842b384e50c5a4a3c8fa927b2682054405c80270c0e1dac20d92cf1f1e03fc18a8a8d05ca2b5a546c433086a41c498e905e943f2a342bd928f143d2a663e885a68af721542bd8e26951b22c453d88552089208654692850a8e2082546c6131162279c90381d9137d29064588a40950f3f1429d940a950b4a144259264945b07d44588a69145a077c94789bc948307544f3482389ca15ec31e872f10aa528c1a188230092471251ec5870395147e272863d0c5a1d942b393c1142e11d42e783c10ed219dc38193a92632147a3b2c4e50c7a4efc08093c1142e1d949108106942b0f2402e48b1916228546874a118bd632ca458ca11116219040ea89e8916328544588cc3150900161f9920f016e07040638004946318fc6614a11946228540558a271162215454c8e7114222a2a518c8b113c128b60ea89e4944f) (ReplayFast.packedGroup 6 0x53e00e814f07112116323882108164ce49a0884490a317ec64e4845a55e1a3a410c2b71162208442291f510a22884a9d94bb1f46072a422c2b7108a22c60ef88b092471d044be484590420fd415b927b027a1c140ef87f510f2249449191a9190231bc6418bf31876154c3a087df1ff2268c43387830f0a1c4437792b518ca2114922856d218d26ae96b88ac8d3b00ec354869c933713ac4a7485189ca159c31f92a724f64d04500885102d9249620a8ffc8f3f005c23d467b89ca492c3cf41678e5e4ad40b383f70c8615a428584e5115a492c35c871f135a19ec4924991818e009a4bad20917e5208641082b6870717dc1c1497382aa523a4a8c7c302aa165a4a4c7350e4a07c249ac5fb0c0a423a410c1e11041211e1fa83b3063e25eca0187d70faa211a499c7d102be53f2494cc830fbe30ea491c92317e60b94608492385b20b746404915a8822682488c3a5276d1d6e1ff875a921b19144e7490b98261f7c4c247cd992a1f7c62640058c82001200dc01b0f99242600d936c8ce7006c339490780362542476c0db1e2d238e1f9870491bb4ea46e1921691b717dc0b048b183a62dba289c3010a25214e1c889711fb5214698387530c0e28e423792e8908b26e41d383ad18763094411c3ef0e0920860ef8c7e8eb70ff4609474988024b92387c4e100f2151233dd26901c918be17b826507e610549d193eb28da17bc8e7927c8c0313aca2f458183a62e2227dc1e1056f0adc59388ed0c010ade30092711602160443c8b2507ea20b415b82d103aa2aac93d91f51ffa46a494d8705051e105458a84fb15e61fd49228ad307461f7c3a08ff9000642b44d184f110ce1e14863856d0dde2c2a2c0c60124e22c0415b81d5155616049a48ffc8c032c8c317867b1646078c58081d70c022aaa33dc301056f19ec580870f15c60f6415b81d507522aac7fe83f90832104420a8b2715e62b4c18c8581164a0b6c9d3470f856e0fc433d8b0103aa0ebc5558ffd0e0a49ec9a083f908321054579816316362c9c3fa8ad30fbe17dc2c08b2505b63fe43a0905b1342269c84b952d10ca23bc381881314861a1444091dd28ce1ba4560806b27dd160651885810c0d1c16320805d03820114344c4112572294233dd271056f2c8c15b862e8cd349ec4ec91f4856f0adc318c40d0cf5183e3288296856f0adc591860f0c5f078c580460f96462c9c3448b251282269449581d71556192c3078ac123522c542a78fbb1635183e5918b2703ae2aac8fa80a124f605643238689164a25044cf88c507d2192c16b860f15c60f7c334871110561f2c28991d515e5183e5938b2324662bcc3fa86050bf61f7c8464513880e144a301c3f513890e0e0af923080ef0e0c0a980768c03102c5158a21039d178e424838680ef01dc0c245e18e62112c32194a309ca15a41a1924b0d72032c38f88db26fe11b449242b7a4122b4a0c1c6b908a5006e0c181d70306006c15b81d514b516de1358882856f006c15b818283e721141e481f30c5a1c1441445a78e9e1c3a15bd42d03a6271a0c1c2b70036060c2fb8a808acb159427292770c5a14842c9868483a3161c0e840c988ee03221b2c3f706ca4c242d381c4819302e406480268b6b1ab435592b489f7012494e42b78bf6060a0dac4a7039613ec8134183830616dc2da81b503c2270a0dac183036a16d42db8de30bc20adc53f45e18aa2270ca1681e314ad16de0da85a30b6a078c2db4365809a0d946e192b48b6f16d40da85b7149e178415b8a528bc3154427e89ba8b6f13b42da81e11ba516d60da818300362a2400d85a314b6077c27e89c68b4f147495a45a3a58a102c28fd1f524f627640e644fd8c8e03cc0e59027268213ee05885868873191c4ee4437a8a21a12219c59302f2058c99242b78c6610cc21b82b729fe13ea15bc4330872245449382b6836b06d400d81e313dd06d600d81b513dd13e60e584a781d6039c013445981d64c4a0dac1e11041060e0c181b503c2078c529942d138107d63ee875a836b060c00d8a808307006c0c181f513de06d400d84330c8e0fdc21a81c123ea056428e937d0f96169c49191b308c6291420894ec886b0fdc3238fc9038a01349d2845b0d6a4ad20dac01b03ea27bc0c185ab086613e421a81b51ac6129c31b8a7907ee1d7422c89c71e92077c0b9819114b629141da90a2894f193440a8433087218042da8923094d06d62d581b488b30fdc93d8459127e220c9144435803610cc21a8cbd197632a425e860289f3006c0fa89ef030613e431b8a7900364a3c4e381df1456296a27cc64d086610e421a818f0336391c2db41f5830616ac00d8433086a07d427c8cbd1976180c25e84fd195113e60c181f50b56006c21a84f90c0632fc75084fd195913e60c181f5086a13e427ec631086610e421a818f0336391c2f044f989f232fc2648caa89f312c425a8cac83eb18c427c41b5803618120c1c01b030606d454a81e103c613f20dac01b036a0e1c4f781e313c506d69688171086a10e49d787db0b7624c434f85ab086606d40f086310b4616840ac87cb03ea481c4d541f59f8a4b4466381f526ed06d600d838713dd060e00d81b5152a213400d8a5b03be060a0dac1e103c606d427ec9d3285a299a253c1870b4506d631881e30c9207842d58433087210d49688fc502e2178449891ff0d3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26be9a08a4e88b347d4058927b07ee191c2088459136226bc0a7871d13bd2a569ed8b5e951b075c0f08aa695170e9c1ef831902be5322072d20901c92a262b8951c950f1ad435c93fc94f75264a774a77aa7605b2207c40f251529a655080a7166522d639e80f514d1210e07a92ee8fcf05140a3803d01ad039653d80e514ee10e445a8a7c8bf310340e68179258a0fac42691f910d2210ca0c87e70bf122d696280db081a07340b89327086e075c0f08aa1153610041d383eb109a18c4434884305a21cf4a0c87db25be0f5445a831723d92a060eb85a3170529ee53d80e514ee29fe2d18a7c94f703942d18a7b01ca075c0f092c501b650b421b8aaf15362ac43a0826105ae192c00c4a7d83ae078454e4a7b81ca102c53cc30f276908b6325822d105d29dea1680e48e3f518c3ea85770e3e1ec253ad419234a4f624dac9b51e0a392c1528e4294e702140a34a59861a46ba517c9c701251a4e0c0817b0d250d36103834d1c9928b69658ff09453112454849b5a0fa40cc1518e7c92670ebc49948db8fa2236a3d5c9b502061eaa08cd1b7023127ee39689fa93a30f8451740c385ae030a07fc5f701fd16a620385a88f67100c3d944b5896a28a247ac26514b12096207922c8ce3120c33847b382e64d123ccc3a71e2118d625187b28ab30fdc47a455187ea1cc441540e583c603921c6c3fd07fe2b62174c8490b4e0fc453884490c4e2094394850313a22a42072c0e503c2075c51640e5a64e156431a85470a9215443cc84372a262bec07282e9144211ac1c6479981e613f462f93b1079229d42358a45281e1e6429f882909d61e3c5394a7583ae2da23cccc5f01e611aca07853f0f3213ac539c147011a161a538c3f10892209a2acc6350ab2075c5388a2d945a2bf2538c54f160a13f45b9487b90f6544a537c78b256929a62b8940e94cf0fc43eb882493b7057461147838e321e0a31ac1e30c6913e62c381cc837b0f6c5d840bb886606f405d80b1094e28f20dec433037a13e42c384a7013d0a6e218829a911f0f8c0d88319111d18d6993863513b6075c27e887ba40e2dd20dec3ef02ca06f23c1c2d70f0518d64ed887b0c6a18cc516c4fd16d521ee0eb84fd16be17ec43d49db81ca544c0f08aeb15fa17ec319887b070e2c1a43dc64b10f526d64da8bf705c62e4a4dac2dd05aa2ee204fc1cf07a2027c81347ab85ca2b1416f8b9c8417271c4ed40e581ca10dc510951281cb0394235864f086e29b42b7938514e214fa023c20b0096011c0e240e594de26d43d580e5039603f40499513138f00f44e347ab936a29bc53987ab0f3a2124a898647256a16d435e862b0a6e28b42ee47ab94e603f44da87ab0c9e299c5348841267529ce4da81ca94cf227423b8a68936b26d40bf8a6f14ce03940498a0d007a0714a894a6794de10dc533879714e61514a268a7094e7173c294951f2a25299e3d58a6f02fe10dc3ab8a690f22299a538c4eb2a260fdc9e14757913a484c3ab854294df193c97d81cd0c9e29b44dac0f7136a544a536cfc510b929a61dc8a6882334b2c08c4a6984aa096c02080928f57544c3d5843714411eae21b83150f561e64533c541110a13ac0e783c92786544a112c265044929863ef8ac887a7010401f83d328d500962038024946f473451b4a5b9b1a3d7c0c48ef294af114426c4a099cce0a9472047f38fe6176a307c6d108d10456a6e8a09024e04546784227866e51ca07cc53901f10896112822707a90c9e401880922e9089e19382270c1d294e35594c288e311c436a85da94a319e48f34a4fa57a49ea525c201287d1fce2c887f2948b11ac9c2417b82f64b8250ec25b143a094a520c49b1fe528fe2ed8591253d28ee2e49384946f4d1c3b44a33a9c60f52517c31902b653c23f5c4a5093235823b1c7630fd50cae0bc832a81f3526407c4a07940e4eba508c71f08ea2842516c6d50f9d0fb61f693ce809f114c35c804e8a47110c29141578b0e055a513c2d916a1287e20a91ea943b1ac437d4a1984ca4eaa508c4e50ad214f2504d0831ca6043c6a74a078b964b424fdc3050dea1eba4fad32716bd27be02192188a6b14d47c749eb8fa22a7a4f4c627266d279e9cc8aa902b62b824f2c3af27c51596322856493c70fcc0e049e1a39a1772194c32902ad0e0e34f838293bf037495a4737875e1cda4eed3270771275e0ff830523591cde1d383ad183115662ac855118e51c9e39b872703e1274e13282f105290cfe97b9049067e43ba4e7c3ff080a33ba063c0b7018d27368578d5d090a42ea063c0c70b0d027e314809e937f099417889be938f00fc0e24325864a0e3a4e1c2bd0bb92706006816d038926fe1f98ec0932302dc4c849bd8e6a1f624ddc3f30c4e164c8d381c1018e05b24dcc06f29c126de96092b50e6221724d6c415039e07340bc80f8931b3aac3ef83a10a19180620a851f8a3e073a21bc9ad0b4607844d681e3086e04f458344378c024c9c57584370bf60e9c3ef8eab15b6268457f87d1131918060e781cb07a218044da49b388665144440868502fe161c6588600886f10cc21b49ada4124c9ca8983e708160c040e691af084e05c41cd81e10602075c54e8aa1153e100418c89ad0c622ac24d6c7df25463aaa4bec7db236116064108859056e21140f085809163154c4b044178cfa105a1c4c73d28d1) (ReplayFast.packedGroup 6 0x2b4c32193db12e603cc3994973883225ca569c75d0f9e07545bf4ac587e24bc24ffc4e513fd25ce27280f3039215ac3168973239927fea4c87618ad63a5c974811908ee2b12399c64309ca15ac9ac92e9293211dc05a92670ec21644316472393fe22b233ec7230e6619f2562c0b5266d1d763e783f7158a1d745e24ac587ee1d7409e82e107b61f3c64c83ff27b6313c1d18a4311ca0ccc5128c008fd30ccc5a747cf88364f6ca5b87cf18b61fa442e8ca70fbe22d456047e9958a1f3e20d93db296e1f3c5d787e910ba2f4c3ef87ed116b4b0427e927b0fea491487647e98f9e04f43f647cf88364f6ca5b83db0e320b8490394cd084223ac43387cf03aa510ca66842111ca46cc5b28b8f16ee1f7c7fc8a9910622d3c45a8b888f9f481c20d885d09da4f6c7bf92c10e361f3c960841b296e13f493d8605248a43b486985ed0fd12b1609e8ac183aa2e3238fc3db0e3d1fb60ea8b3c8fd3530462b404787ee191c7d680468ec71f74286944685d321243b182e88b4f169c42492eb0fda1fa2555c0ef004d2a661ff951095032394540413f886204fa546c74105b6426219dc3e106761f448fb4a819486108416d8b9a8f2f23143cb43c385c20f0a53ec2671ba11c061ad88192795098e271873f0e26098c3804a71976e02a45b849958ada29c21b4c63f1c3626540414331866233041b44a798e8211148814a7188d64ac49b849c198be03cc94a88851fc24e12476c54b0dde270214dc1cf25aa072c1e8817f02f20a6a1dfc3a51ff2269c47789a3116e268446887df276e0efc1de948511da0dca51bc54b0dde150c4e0ca2d22d11eee2a987ba8e3f1c7c7d045f3888a17cc835865b20c5236631b88d888df270423784d90da628da3cbc8e703791c7e9c081bc89f70fc44e2432f8bf213ea17fc32f06161cc438f40ed85fe03b4969821d0f2e0b22533c0ef14e5293e09e844094930f3413593c283870fbc9e381631362070a46cc8150b1a23624efc37911c927563ee864d0e9e511a4e0c5410a8613ac237894e9337198c33089958a5a17123ddc9610c1a1eea4bac5750fef03cc0a247d58faa058c3fb859709d218b24a5c56d0bfe507214ecea50539251e1fa87350d5a20aa3fcd0ff22ae126c6c147f788921f540b1846d0de6165c26c862d0112266a20bc34f2a624a4a14fcf7f0e52344c32385a707ee104c3fc8417053d09be9d7826f0fed153e2a7813d0f8923c69a888f08ff321242d38a710cea1fe23f4c7e90cfa140c533486987e24f44426886907624ebc38587ed0cfa112453386b7280121ee43d8b5702be2df243dc15b02ba30b23fcc75513a91f1604c87c10f8a078c63a47c581322a043e0c09901ca192c3e287c103c631bc61b85e90e1e163463647c181321f140f181d70f822daa3e2c0990b4650b4546470f88c605cc3874783818211623a7c9a123fe3e022a7c1e30a9d1d2657780a31751153e04c81d7151a50b45b5426f81b21d3c94893af08321ef43e2832f07aa09bc9ec854e853f27543aa829f0a0648bc78c89c104dd1cb60b987e51f0119468fe8f808c9305cc3f192e485ef111476c40fb85ee10441f9826501f50dd61d183748c6704b48fa462f8f562b5a2f7c3b328a5105e2d38849082e1ca441445b785b62cfa04cc1e30131153e00a83c08a270a5c63d415382e61f8c3a4409983c2026432781530a26152609e9207270d144e04c80e509f7106497a92d11f8a0fac43491f928321fe20a9c153013204f40eb882d10f5054e04c80e509f60f9c20692d125ea06140a983d5109a4aaa27dc4fb060248ca27dc51301323a540eb863301ca50b415b8a9f155e19242f4854f0ca6251c34f82971551103e1d68ada852f1f44a7b422d84d6103a04cc1e3013108962db93d08133152427d809903c22c1a04cc1e10f06152427d822515b613ec2a483ef01ca208411685e90c9e18143ee864723ea4f0c04c93d10fea2bac10f89de844b152427d80e5104225143c140fb81f648bc39686510bde50ea07dc2f704ca10441f991df016e08941ea82c501f60a5a116c1e10f0618cc072854909f620842f493230fba18bc582854f045a1cf43a0920d159518be3ee894515b618bc5658aff288e26848ff8f8102e205cc0e6841115d525168238aeb0f83104428f47838a92544c27dc54909f6168c0f081d7156113ee2d184fa8e1f1f943e045f181ee220a27dc549081613ec0eb81e10be2153c53c8aae8be317a432586330ca6251490491b3288e29f227dc0e509f5152631980e50a9226542f8942d2646320c64485e90a9e194c4a3894b1226219c079920918be2fe40608bbb0e321e0c39e91f524f602848ee870f09fd17c64ca85490c660394325942d27b629242a785f10bd2194c4a291b31282118c52745f192ea153c32586330c9e25044d2892b0be2194a524ca491902118c3f28173134247fc7c08c7a932b2654a1681d716e926564ca85e90c921524319942d03ae2dcc2a78653128a46cc2318a94949f48245f0499581ca50b40eb8b6e8a9303942a480f327b6317c188899488b347d49a084590162220c62c49958aee051c914927a8a930394a16932303ae2dd407281d716de1dac2a49209168915262f48633080a511c4d089a511a247fc432892b0ca615249ed8c5f16be05c41d3879928563f449b08699041e26524efc1731ec1)) (q (ReplayFast.packedGroup 6 0x10dc224816700322b1222cc3a728dd112621b854f02ce18bc05c40198e2218bc3258b0515721d0413091930032151c06d8ad687db194c0f08666869b078455843218c860fc407980c915c50c2e2bf80f3293d0bfe045814885eb32543f18c5283a30b4c2db41058c861ce456240c98c8619eca4640b982ce0c54983864f0866159406486850bf6182c97d885d03a24f7405c810481930394327868524ee182c2fd908f062a15a497e878f0c8a1394342850b019214fa137c319080253d429340ed826603b2132c0730a85087609a8fc4826704cc3f587f88267124c24f84a11ac903c66c19519091a35c2076c3211b0102360268456810f0234043802681c7053494440bb81760fd407180ed04ca0bd409980f1082a4fac4b682c5239e087421840eda85a03b2134c2e9055a529a0d8d22918bd03b605d80e301da0bfc07180ed01760c0c060920704d252dc18581b127620f3c1e891db017a0d343e5826f03aa321c6428c790fbe21bc7fc426f96e22e345c7826f05b642721a6c0bb01c607fc06083f506ba184462f426f96e22e345468b8e84d307fc1fa831f08224f441d9940312f61124111938b042e4c5c12a40ed8176038c0ff80c104d20cec398884913ae558c9dd8267017a0d343e584f904de07540768b8e869b1cc4ab180bd03fe4eec06092c327990cee903885c836306c45fa430b960230f2134c0c10822211c134885c85631b6c0f842698e62275c13483d10e62507c0ff83b3017a0fb4a0086110892088c2f740e3a85a038a07fd29925cd038e90493db05620cec07180bb061615dc07980ff02890a769c8829c86770ac461393db01c62dc40ad8c3d073e0ee4903885d02d63b4a158c2b101c62b4a189c6d70a850ac605d93db056203040d883b907520f640b594d71da621240ea8b01170a2e3c18c893306f2230a158c0e327b62b040d883a905b60ee405d816b29ae0c0c75a41b183aa2d3a0b7c2db056103fe0508b71187a31e460d833b184d031606287391145038e06080bb82de02ec98780e3176e07549478b3c81c705bc07f83f1017652343e586430e5e15fc98780e3036252dc1898c79187a17dc20187df28de26244c591b30d3e20cc30686170b42110c456431381fe02ec0b7930f036252dc07183f1291a1f2c94781d516ca2e142fb946f132623bc0de87e88363038c40a816f01fe0fc405d948d0f961cbc2bf8643261e0c4c63c928f264e2dc463f81b107c6057431c864d23a6189449684e11122146c29243138966038a076c3ff17121f742f68bbd075e1432071c16f01764c3c07f83f1149a321c947875c817705bc18980e3176e03fc0b780ed17a60d345d781d5167a02ec5e7949317950d360718bb702de11643f642e98c9a1cb2071c0ff02de038c42b878c81c7038c0b780ff01da321c63893db187a52dc20187df04de02ec5b883e305d251d454042e981fe02ec5b8863b14e205bc444888d111646cc48b8865106620c430c873d01e615dca078541110a150c63384e908ea17f44d488130e2213fc24a850084df321ca4a8c3c81db21242d3826e81c70ba4a5b80ed01fe038c1ed83f102de0d340ea8b0106662e143ef8b4f0bee098416981bd11ca23a41b888650e7a03cc2bb8811110a4f7a1a6d4b7105a13f4a2b88b485d312cc076c0ff01c605bc076834d0eba09be1f880d905d21d54137434d836604f41a640ed81fe05bc22c85a70eb9038e0b7884903aa0d3425994b707b603b4580858506662d3c13082d3037a239407183708b0b05bc42481d5069a0ccc45440eda96e05bc42483db01fe191c05d81c30fea515c2c282d301da2f9c60794931811161630291bf10a20c4484644b382de116499383af108622a21a6c0ff02de32645c786470f0602ec93d81c318ba1fd465294c11942181421a81630bda05cc2598f611922511403c858509ad038e150873d01fe05bc0798577281e4bb42a080e30a8622145bb875709d211d44d485fd0a0611243d28a910b8e0d32464c94f24f51ece48389810fa50cee18c833a8a47526405a40ff82de0c4c57980ff0fda2eda07fcaf301fe2b4c61340ff8f664f6c1dc8af316e2056c61e8319073e05bc0b58c790bee2a2c19d8ec911920284538860b123231c42c280ff0e5e148a3d9caf327b6235a328c64d0f661f940b9865091af2c04a5b83b911ad277e1ef89df0379235e18c83fb07be05ac0ea94d7170a32d465b89331186235c13087e8960307545b24af3a4f64d0495e8c5e95a707545ad4a8196e229c431d81b6915350940ea8b4f167a2e2416991be8ebb07545c7429f90920a7a0b7c16f0eba50b464248a38c8648d20b7d42d02dd1d8645187d282df48243ae8bf502de309c9ed8c3d240e321c0798c5f150231fc05d8179115231c4321876091532edc5b883e30e82098416b88a912e52a0662f8171190e2fd43a0864d0fca529c4d091ff1f0231e20b7d2090eba4f6c61e8319073e2edc1ef9207190e100c40a8bf505ae09843a094df18fe2a046388643251e2dc40d8816f01b627fa540cbb704c20b5c40a871909fa2edc5b88a71036208fa4b9c3e324091d8e2f687628f9f17b4428475d8eba1f3c64b928f15811d764b9875d0fd925ce19993db0eba50949f6897303aa2d9456983a315012b8e5628ae181e615ac56bd35902324ba2569c2e1171e2d3c5128b6492e7) (q (ReplayFast.packedGroup 6 0x263405d8369185102ee05d8c2f131a07540ef8b5d15ce24941fb813d01821c143218ba6817707540ef8b5d09fa2b9a00cc01901752a1e00c91869503006495d4a7f80322a5a220c01908810afe00c82be94fb0064a5b4a7180323dea534c01915e9293e00c8ad4949b00645944a3b80322c0a515c019162d158e00c85628ac300642b04a2980322d92512c019188d27fe00c8c3c93d700645c449df803231fa4edc01918e1273e00c8c669397006464249c180322b924d2c019184d263600c8c3092ef0064561496d80322eba4a2c0191789250600c8bb6927f006459e493580322dc2495c019171d24a600c8b76923300645bf491780322d6a48ac0191709243600c8aac8abf00642af455b8032156a47ac019180123c600c8b4e91af00645fa48b58032325a454c0191719228e00c8c9e91230064643488d80322caa444c0191921221600c8b0c90df00645df485194a247a21b4d2712a060da4962484980f201ac26c484780d24fca421c4d90cb6136a3fcced71dda120c77047f3820223d23f6c16b02f6181a3f5c0970256534a3f4c7df0dde543a3e2cc5f01e628ec33142ff86060bfa3e0c9c10cbd1e362ff8ddc8a434a9c30384e50c82148451c81cb25aa4e7c03c91dd03811d5e50092cf079224fc34246bd8b7e4b4220bc103082d17a6037847a8a47148c2f4467b85a23b3413a82771b8d199e78d864f8a6e3e3a31ac0310d3618d2325c641278d190e1ed8c1d17ba30cc16989ca8a2b145459d45fba0b2201484d45e99a9a042c72745d9a33e2f0a099c5d90d7903b607681330bd21fe424b910a8bd3128caa045e18032309c3e88c788aff15fc2d0c01927e915fe00c8b0315860b4c56a4265913a0994909454f8252044473f452382460444676451ba6be0732285c8f10b410efe16d83be886f0b4c54c437980322c721a4c01918f10c2e0e581cd07924fc2179c3a106f1078e00c8a4e81731f7405c41e18cbe0bcc73141d7803247ba0e8c01910f2344c643401983c6075c0f0801881f7191c2a880fb0692286200cc43703a2193c21b801915460c2c2fd8b6f0a164c9c5aa8b5f0afe263200cc01903a34c3c2a74019a4f605641fb93410eae192c3218019135a21143e285e9235252342858ab90f962b6c3ee83ad07be03960fa8989131646cc4628f87106500661fb87570032146c15b80e5264e52340e88aea8a371d5c4a28018886f193c291878d285a48245578a9d003225043a089a3116e17845509047056e10dc96280db0a3517865578a9d1282267c34f80190cf6199c99385e1056d1e36327852316e62a8c2a7850b16aa4f6c5af904716de0ccc5a28941134622dc3c68b350186036c1a645238b461d5c2858adb0f820adc99385228f831d5c285894515b5193e0f0864f0c862ac43e08b068c9f190c3ab942d16e9178655489eb29ed148e321864f15d6217496081d18bf60742064c523019116161d68762819317842c292d501911f0651587c4869b148c1a64643a40e04f432195128f1f1e3c58f82df17991e3e17282e1157d1e36062854e8c8700442a745ef8db20e5220bc4170bdd148e32194a301df139407785228f0715544ed475d8fba1f8c620455582b6057c5b6430b8a9e1554185942d03ae078c2a7928f16ea411c54a4757a51e153a185c30b0a9d1d564e78bf9080231023a4c0b31555145e3f285168a2b179428a4211805e084220bc103082d0cbe2f6832e820b20b4082429d87220a720b7c3fd02dd1cce1d589de8e1f193438745a187b21682397c64d252d04ce2ef81328e5b15d410246fd8d0228a2349c4110d2507762fd8c8c81df03bc0ee46f380322f6a33dc32d003102ce0598a7c83e707cc41f46738dfa05d2329d2a5000518969878857150e114a2f7ca6916c516e62dc948304ee552a2dccfe52a72421a2dbd0a3219e167c76445a7a6424ad216bc2d714490f0e38c83c28b430fec95f45858ad252222bfc7d116d915dea9589768aab503400c4527a18209d4827451b955e2a6c54e8aa105ae100496f41d18f96263204cc1d10131145e48a84628a1b1f7c409450b865a482400c4501904e1e8c4154417814a1d22108c05927c208421a7c34f082e54c492f957889f3122c89b44b380825452224c6f30dee07c2206c7f30bad00961f2802487db025c013434d8c861ccc4ff41dd8ad649220b3c40d109a45c204ccb2f05c22d4200cc1e30032059c04c942d17ad02660ee942d01310776a1681dc82cf059c00c8a7e813302645f741dd83ba075c5a241678032078c0f08aca8033006490381668033059ca16801903c61f140b3928f03ae2d52051c0a501462e8a190c95f0ce5059e00c8167064200640f181e115b6153c1f4893f12190c8600c81670032078c19081e115d228ac3e0432183c22b6a0b3c1d703c22a7a00cc019240e006420c8167286e0c82197c1730fc616e2190c019065e059e00c813d2a2504163ee892881731f8c57c4019803250b43e2864f064100660eb81e30032041405c834c820b00642a78643261e102c325810503c22abc2fd89411346269445b892b07da151c2aa8aa509ca073c8ec80db0d0a030c22885171535041600c80b99456153a00cc64f0a9e00645838b7502ce217408283150c5e02e449a4019aa26193c2a785fb0032181432781672352217418a862f211d0066327854f0c86) (ReplayFast.packedGroup 6 0xcfc2f2849708fe35d22f2cd65091643ca2c6cdc308aa47149be45378c52198a27ec6290cbd0cce5b980eb17150b4e1698c7306660b4c63985a3086f074c5c04333a85a0e1a169c2d303be0e1a169c2d3240e326a169c43705a64f6c62842d3874622d41998c0305522f1c16983db153213f4649443783aa2e021a3c9db177903ae08181d501d5057e05d815f170d03ae1c393db01d50ab61568fd081d70e1c1a380eb16ce2e1c1d18387240e0ccc1548c0b19462f341ed843684df32e41374347914603ae00c93db06660d1c2d58b670746481c5c88c170c820aa49478bd5086a1e5c54580bb038603ac0e580790aea1f5c29f8543109213a4a1c43478bce1f741a3851502e21a345b34387949a2c7c117858d070e2cb429b8aaf07ee1c1457b85e50e1d14de117853714990e1e526884b070e2abc11785378b5649c42f9422f949a08bc1b48b04845f0adc9938af7149a18fc58f841b0bee07545578925268204f48fa8b2d0fbe08bc2c380c7013618bc18a85c50c5a1744846422f949a18fc15b932703aa2abc93d91f5027a4d041d7841b039628e455d8685086a2c3c8048a0102c6164c29b83b90bba214411745f383aa2c122ecd327056d05b62c9816c885718fc8e5426984d2350c6a342699f5e126c247905e835f35240d7906f094a41c20d7c48f09224212082c1050eba320a05ad20704d206bc9ed801904fa02d41fe8c5f02e210ac6228bbd0fba19344d091ff1f02310a215c019016a06bc3d0827c84d3006431f8c5f02f206d405a81af27b609a413e41b5a68206d2134c7a1085506be05a8019035e0aa413441af816a06bc134c1d516f506be9478bc327b6312c05a801904fa17641348b7b23ea02840d743c3a12a0062134cc8b27b6312c05a801904fa02a40d7c3a50e3d02d69ed8019285a09f46358741080a317c0b883330ed609a40bc817f035e18f457080b5246906be00c942d18be05c4635827d080a1d041348c6309fa2da40ae817f02f203cc61a8ff918c22da42ba899f134222ac4438973176618fc218835f0282177c930807d035d09a661a8c65078609a4a5385df134247fc43290470e1e3f442c792610f324d8428b86991076118e4c187d2885707545b043c38aea1f021a6c3a70fd109f6a1681198666046413e9207181a2fc4603834d27b62f8a1a6c3ff0746118c4d388ef03aa290c1a68b4a84fb0464199827d17e10d361548b9684fb046419984fd03aa2d2a08cc42b0232481c13e83c3069911be2ba87c50cc90d3662f80f30aea4c9c199876b0c7e47ec1a68abb06be07542e585c916a62d0c5a48b470a861f7c47643c38856046490384fd04fb0ccc3ad81d5169a19041548b9905c20f6c1e18a4311ca239c9ed80f318be4a3c46688ab17ca409c0b88bff01421c6413e83c512160dca1e1c3a307522f944118bd88233481c21583c30b560ccc3b593b101e6317c1e4885b180a18f4272811910fe4df21e1c5ab08560ccc3b584ed10b617cc31f87d701e6317c0ea8b53078610d493d89af00d611ba42dc5e70b1a1c3c2d5833327b6317c4c28171068d1f5e31f874f8c0e197a2f9c58309da0ccc5fe81d516a60aa442991f5173e04ec17085f287870ccc5a9863f24f60aa48fa81c302b22e7c05083c317bd10ae9ed8c5f06662f8431f85f723f6212c5fc851517e60d7c2e2842b09ca2fba215c3330bee2fe428a8bf30fbe03cc21545158b1a1c3a215c65b0ed617fc2e585c9146e2fb204cc93f0a2a02640418b348133277c2158b3f0e9e0ea41ec8a9116820ffc1998b2f01320efc8df885a8f43100c1df45158fae24fc28a87a090b72ccc9938b3a8a2b1d3c59c87d70bbe2a445a0893f0a2a4c9c2ff8b33166e0e843f48aa5165e2cd419989de8faf1d3c1968a9116822ce428a9327166605ac3ef87d102be3c3c4638f0c8a2b2ce45488b41167619343a7893f0a2a49c459a474fa4122cbc3a78a9116820ad459a83ff166224fc1f88855167e0efc5998411264e4f4406093d9039d1e8642a8b3e8e9f24fc3a791fb15351d3e08182b5166224fc215863f07e2209c41487d7167e2cd45488b41127e340490486630f422cbc18a8a8c88573dac49f43478c9a1d3c79042b5927e2cc415a8a9116822cec326950302e21f742158b33004a216c59f834715222d0471a8a9688572cc415a8a9116822cec3ee864d2a0605c42318347934247fc7c08b38856b2ce454a8b37127e4c9c59983e508164b14552921f08564f9c8f88347056a0f52552c5f515222d0449f885b167e0e9c3f48a97a4122cba54ace19127d2a4649f8363166a481c4efc1df1535276e156872e93570f8c7f7827c85f30be41b4830d149e168c92c411989ca159c50b81190a8126362b3863d13564ea243ecdb91be2069470941f58bda07d23c9c63d11591d4e7ad90bf03163bb23a5c6ef1fa910b6187842c8e1b29a44e0904711191c1e2f687928c6f193443e409d873629f41d783ad134a0c7c04e88910e0e28ec9218191033a505c1f783490822368c993875313be276c397863712621a7c8e987cb0c8608949664707a7b629f204eca7d075e0eb44d2839b013a481c383409d863e490ca0b83ef25a23f14441809d27a11c1e1d78a3a8c874ad41fb874b23e90e4e43f94a481830fc49e884111b5218fc18f86870cfe1c1c38687f1294a21fc1d983928177)))) (q (q (ReplayFast.packedGroup 6 0x3cc07b837302024f641b4887914c60ad41c3883b069b07543a88ab1153a0efc55042b583be074c15a8b7316ea0d345af41d996f20764634437f84ae09741bf8840870b0b741728bf0870747cc7fd437b933600421b9c6410b7e4f0a1b7c4831db10cae00893d701b2172c2e892b30a5a55ba184c7fb1b110bde0089213047608e433a8453067e0d3c29686550b89011e90480111ed626549d8804727a23ff44e283690b560b56531823f847e27941d783a70597074c5af423f847e08bc0e981df16e508fe2fe823f03be0ad40e98b750fd22d7a15ac1d3168908fe11f82ab9596075454e423f8bfa08fc14ecb070fd22baa11fc5fd04161fa4114c1d51541082e0ea8ab083db428485884851aa9027e4f2926103da0e6c10591f300821c043178315013e377a105c19d267907b62a6855705a5027e1d783a7082e2baa023c01107aa282c04f8046826703540b5873707723ad46ed89e7014a21ea023c0110c7e4c9c0e68f6b02f2011c11486790d0e10fa04fc09f00223ff41b4863f141621e409981cd03020dec0238737077228cc33c85d50bfe196c14e86fb2762298c0b0c16b0d0605844f383871d961dcc76741618aae153421b4133904e20a40f689bc813f1a040e6804783020caa008c047027a0042023c23f0022168c0b0809f08820fdc3238435026611ac9a5856f04160aac02383b908221be426c89c704961a143499499113613a429c8bfb27b1082e008809f135d011e0b080110b461104099856f08d608fc21a93570556058400885a3088208fc21a8133041615bc9a5846b0c8e0fdc04f89c709a61a142c99499138613a429c8047118e1ef420886930fb227ec0a740478c8e0fdc2a88341008e29d412a8385256d0aae0b080110b461104099856f08d6191c1fb809f25fe2784a0788c714de2722105c56f08d61be426a413383ba182c008823f086a191c1fb81610b46110404e809f0266082c95a85510a020d0438e878b0f3a0aac1dc841129f64bfc0c093d927ee48bc23a85028557433c828885b0bc20b7c437420b83ba182c00885a3013a0584081809f26420aac99388c721a2082c0bf82b5010228bc6ab42b591121f7c512420b8022168c04e816102064efc206820b113a355c807808114490aae04f80110b462772099c1dd0c16004432381610b46110404e809f2582434c7bf932101ba0ee43948559030204ca11fc0110aca00442d1864502c24dbc2c8813d09ca11042b481bb06ca0d0a0ddc72b1422139a064c5f70fa20eb420187df08b2452c4c5860d070500460b0823f03762464064809f122e040c9c39209264e004416540a78de60b644d240a5814a029c04c41bb83760aac99382b502020b54921816085ab058415f884d0597102c0e9838924b20dc40e688a908021f7c0b88ff925424b9215ac1bb02c24b147e284408377058404f81bb03a6245a155c09f122e08fe0e98160837705840e981bb126a0fac42b823f06124ab211fd32702c2026405383df09da040c06a94151256205442b840b013e28a418c839f080608fc17c88f1085e4efc080934b0ebe517416581711252083411d825f0a9a0dbc3d688cf0e22244c42f86230c2a13fa11fc40306320f7c40a8857282a0fac16a8261061e32bc11f87df0e22531c6f341bb83be058604f8019138206ec48682ab02c2213442b888d070e0de42fb87d105ee269c4c9892d08b2236c534861729f638d452742ab803206ec9c34161813e075c9d68019037624349878a2b0c76223440a809f13820eb40ad83e102d60de42fb87d1056a4d2c527840505ee269c49681610c2e4c9c5348a810632274441b861f1186233415542f790d627449938a68856b00641bc85f7261e28ac442860b0c4a0bda0ddc0190b4628ec09e888d07fe027c4e083a9037605c40c08a6915020c641b988cf118a24cc1bc41bb8032168c51d813d111a027c4e083d907524efc5279327110e29a44db82f30f96230c4c4946f033e0e7204fc09f0a9206ec2fc809e837726cc0dd809f083250dc9c341bba40e027e00c809f0816168c0dd92c524124c9c06d83890f3649641b881d302cb46bc187832d056a0594454479ba86a027a1c4c1d314510dc60e9892a8377027c205888d258a482499380db149e29a40dd943712ed06ee1db8fc1070e0596a8580c2813f482404e88b50f3622345278a3b270e4c9c2198165136629a444086850b0e15fc4bb84eb013e0f6c13081bd0376239431683710b9e0e223cdc8b50882490c99387d7086605942bf88810d0a161c275809f0376077c2e2862d11220d244ff85cf0ba24734a3485f70fbe1e6c84648ed8bee0de245ac8b524f6490a45aca3b03aa49ec48648a398da02945b648879476293c534888d12ee1ccc4e0485b90b64284851849f2149216e42d90bd092a432a42dc499092642fa41dcafb15fa2c1c5658aff0a9629e23ebc9b3248504fe05980f306064ec462f83d102f205fc2c3946b027d1f167b48d9f03123c0a3b7d2c90ede437c3bc90d68edf4b243b7877321a91dbe3b792c88e131c2429247c18f2e12246c7479781e213e424f84871ae913e625184a109f103c60789519094a123c89546918dce26a22d6c5ad2171179631f8946867f179419f90490d211d6e2e384b1270518a667d8cff092a340a2f9d0a7218213cc6f845e7a18e37d427990ac8bcb) (ReplayFast.packedGroup 6 0x3b6a16fc49d092e3bb215ec7f9057a3b9423f8eda857b122424a8ed4852f24a414b836914c50a5e49480b505722de212dc25b144a02d415c8c4884b72bb412d8c350b46074c5b0425b83be2bb207bc63f1366100453d89bb057a14e407b422b915a032c2c6420d8b46053a0e8c3eb290d059e0b3888c829f4e1c0a7840b276a0c3c0a74167a88e0f4a0a7c14f02ce053c42681d6829f053c1bc416985f248ca0a7c1d114d22234137837b029e267c4c58e35149e0be40b49233138105a62fb83ad0fa225f4408414f921a057431c869f029e270414b85d8829f243431c814f0f96474c1e9414f87620c7c1f5840b087652f43088169060e23f437180110fe21a1c10d897b029d07461e9888d04de100c3ef883313422194468836106f616ac3fa81d105f216ac44684030fbe0d8438683a7089e50ac3cc817307ca4d8418b820d0f961ba41db825b1e8248a41ac41d18b56223413784030fbe20cc4d0886511a20d8420582a10e821c341d3844f0f3205cc1f283b721ce0c5c3e58f4107aa25ec00a822a81f719047ed81c123e601a496a40a786f60e740538019270e006451d8a6907f60e8c32385e3111a09bc07d8a8103a23c843e589a70aa223bc4bb83db084103ee00c8a3b01f61f2c2f1801914d20fec1d18a810032178c44681d104df19341e941d1803223b48a540fb85a200641fb864725824ad42a8948d0f164cb42bf40a7873a0dec1a080a705be09bc0ef89ff01f6074432385510f9629f400c88d70ec60e0a137c37b03be27fc2f1889104de26941a485f724f64d043ef816300221a143fa86051d1909be19689ff073e178c4a08019077209bc46b82fd02023922137c9ff11221f7c19683b9073e205400888210fea05cc13742df873a490a053c39d06f6490c05382df0b4203ee0ef83490bee4d0400c85e3135a224428a8820814f0f7c05380fb24f5029e39880a713ae0f4428f43df8032077c4ff81d1208e0e0a1a0c39d24860f7c1bd83410bc649ec04e924503be0d2444889ff0fbe17dc00887f50c0a4342200c9af03950f7e06d8fc500220f7a16fc9ff05be25b21efc0191042077c088889113fe1f943fa87cf0c0a42321cec37b10ae0e741bd43d380220ada1cec3eb081610b21bdc01906f50e0e008882086f70e1c0e981df1152168c4e54373875a02ea192c883064a009a078c0f10f2e13e43e08d7286df097471d8252865716e40d5829c860b063c68242f78cf2281216ac26d1f250ad631f8018853b19eca55417f8fa22452064c5750031013e01a84f3092e046c3a240478d963f5a006c0111416011c1e480c9001a03dca2685430aea072c0bf85730ada151c2a284110832102c20a82b524ea29444288a6308a60a741a7819f141a013a15ac0111416011c1e480c9001a03dca2685430aea072c0bf85730ada151c2088419081610542ef82d5053b0ad44f2838705560a740ea82db1542248c55842d58816298a0bfc05d018e4f0a07bc0c9008e104420c840b082a0f441e480110b5603cc0e3899501ee05fc16a92b10a7a070431585dd14c64ac40e085df01e60bdc7b582b485ef282c528845305ee3dac11742f793ca20ec0ea8aa115621fa454e42d58022177c07985730caa196c0e08a63056a279416a8f4305e7061c76942d5847e08cc1258a4b0c5e3cdc0c38ec2847f066c0c78e9e846734240c38d1683b32d7c3ef8b7482ff03dc0088047132a071c07984110832102c20a83c927ee175c2b986270382298c0e085ab047d03de0088047132a071c07980c90822106420583c9007e0134022805d01ee4fdc2ed857314c621441a740f78022011c1e480c9008a0174026803f132a071c07984110832102c07b853d0c5617745288f6b23d208ca07bc011008e0f24064804500ba013401f899501e6104420c840b082a15cc531865b0caa017407b89e5139a491441340f78bbe0ad2064c047079e05fc06480f682ff15140b0c4eb1479032602384110832102c20a83f90022282c07980fd038e1a144ca85930126175c2ee85df12e21f6c52881610866190450087370a5a032419f8f6b23d1032606481df15ba2c245888acd15da0f644b182f3131103266318c6b186a307c06487d10c2e452a0b0c047038e1a142c985dd083210440088a5101fa2654505897101e6024c205863f1ed652648f4852d0465057e57f815783aa2aa207bc0f702ae1a12099c7830aaa2d52023c0470022282c99393b124120f341e5836907e20fdca758f6b0c5e0c54099409f8176056c0af404f809e3b5477284991dc5013e0278ef509023b6a027c48d06dd011e02381cd0656073a023c011008e15cc2b68575039a060450585ab2412073c07b8373009e0b52009c4532722004a027c3690021011e2d58011008e07340c0817902fe46942a1832b0a7a13f44ca92b106f60e7408093d90bbe282c07980f706e61a1404f816110b2060495891a50a8604049ec80110a7a13f42e581d90022282c2a1899503020ee402781790d0a14f427e85cb01e603dc1b9862b020246940bf86fd060a252437382f714c50c161c18233867e298a0ecc281060208cc34883b882c30584140830506021dbc11782b503b10586100842704ba010c1e98a6310f2058204fc2010736027c213825d07a61cda04fc39b060a0c0439b92612a66027c9bd833e873b282c4b785df0a86)) (q (ReplayFast.packedGroup 6 0xd3e27d8024868307b4a52433f83da1f5219ec64d11b10866033936704310ca60c3819d1e790c8e3208fdb007e4722046c6af011909a61b18820835f02d4134896f035d0c4e24980b4860f17d405a42ff817610f45dc42eba50e0d52174c2bf00ed029e3b580a685bf09d435182a305d622ec45c8967238219ba15ec63d0532554c29242b9944e2dca040c08101690ad6217830f057d0aa682581111ca90a7e149873a8537276467c42978dae0296327847a8147028c052426f8da64e241fa89490f7e209a116c3af081d06f60458085004d05ee0a8815519e5052e0cb8a411e8d03b637286d902cd02f607684df0169021e04380bd01920bfa09fc54b0169021e04380c906061fda062c4f514d5021e0798086817f361c0cd8eee8167193c30340878606021c14d80190606032405f8146810f00641548087016604fc00c80c9017f0ad432f80910c0d02ce181872d0031021e00c80c9056a198c14980b307ea2064043835d2a2e3c1c3a482e8810f0ad400c80c9045a212c40c826f050a1c948c282a907ea05ec043812b0cbe02fc55d814b129211b414b40bf816a181c3f6864f07721cdc0de4087810e206400c82930e6a461406482a910f20ad415c80b5018a197c30387ed053e0ee439b853521b20af419e80be85730c0c544417b86061d245398430818b3fc418986fa810f006406280c9230a1cd44258819010e0a1439282a9056a0c0c1fa817b029625243a780c908da024414bc44902cd05ee0bd83b90e6e4dc405a829710f6152c86290a103aa167c5ac42979d6a0b6c13e4087855230846158133184617dc14b8c25010e05ec1dc87371d8a16dc22285ff0169021e0598431010e4bb423b80b51fe20af214bc5ed0a2a4f6c60c426f8032032415a8663052e10c43a480c504de006443c82d3052602848c282a905720ba405d809f05bd0ba640c80c906060fd41ae83231292021423c953f0a850ae600c829708621cd411680b30192021c97684771fe202140b34297818a09bc00c887905a60a4c05091850166032415482b507ea0a5c40c95170176027c15c937105bf0ccc31d83e1036e222c49381d50a2632020a5c7c929b6052c1c587f485730ae43a742cf816a0b7c4cc933c857303cc51e429f8e42150c7548328852f47ec00c427788da5164369816684df09bc00c830303634f6c0d8872c84df0064154813f827e05aa116c0c5045a1cd422d422d87ea0064062929d15250836005800f20a9021e043894a804b006401241ed856a18fc01241d18d6a49aa000c55b150e2474000939682b7056c0ae8ba4817302e415b40e181c207446e582751c0d074613982771f9506f60f692f31aa2122c84f40f189ba03c405a41698be637a42788dec82cf136419f80b482cb0d3c05a402580ee0094053876b02ca078c9214165814e1dac15f85a3109a0e241b8920924b2074c20594370b464f4c0b24025863e0fc401282a1045a059c79488c902d24e1a0b3c02523a20fc49e880770762490c323927b03c64944524402588220c7c03b80250762490c93d83510c8500961f893d104be104403b932702ce003c0059341270e49644349233004a07441b882d10b020dec32691bb01b63e8c0e441678822073c2f881cc829f111405a4077829e083451d8297111a0ffc04e80770f9606f4008884480ef059c0a7807707de4f442088297041a0c7c4db92c110ba52343238a490c85096e2de86170b75059e53480a7052e08343b58a3b074622341378403029e1f7c42e92c106f21f2c2fb914a80ef01dc0a789af0d1a029a03bc167041a28ec4e0814f07520f6414b888d07fe01dc21082db149e26fc4d682b70fe61c3203bc297111a09bc1068a3b07fe059c47291b3106a096c39e8a4f00224efc0808a1900ee0b3a14bc13d029d06f632687dd0bda452a0b3d20912ee293c0b3814f041a28ec4e083a9037a23948d9837b04b604f4446425b84de38d20b3c76b041a28ec4e0814f0752293c0de88e52366029c14f816681cb0eb42f687dd0c9a03920f9c403073d02d612d80b503e6298a05ac25b016a273c08182b9060d096e1b481f3052e074ca168884845f15d488f41f38b4602d44e78359016a07cc11785a31ed631a2117c0b5045d07ce05a81f3045f168c4e7422b8d7a3f120f9c22b03e61dac05a884b07ee21646358c6100ba028449283070f762fb2115c1f310b202d4630871917660aa438892b50f96212c63589251ffa10445f692610ec603dc41041f39ca247d40508f7f0e221dac05a89250b460c1c5f68c610f7631aa0dac84b1efe283c3598e05082618fc39d871b1efa07cc41f85c3295d03ae39c83f504564cda05ac0eb016a106c09e8a6281d7481c05ac0b503aa0a5a05ac3b7124a0edc320822f2762317c05a89f313ee053407581b5191d08be1178341162108be1db83ff07ee3dac382825b05d216ac0ef8acd077e08ba1acc56706b10ba61db83f70e0a096c1ff841b10422ef44d091ff03be0ba458443b78032077c442439f874e1f7c22c914b13161834a3e439d873e46641ce91a2873f0e7c3fd8807231d0e7e8cd87fd23010e76400918c86b34a9c320835909ca1d5c290435989ca159c4f885208683077c2d18c6a862f0fdc382430798d202d457d40a5953e02945ab40a381464e3217ed063041216e45ca908685bf18a416f8ed70946) (q (ReplayFast.packedGroup 6 0x3e4c7ce880d0d36201c7c48f9904723dcc36288191f2a13c43bc847d090e256a04bc00900b201547c8950500c901560048f9100b213447c980551ba90226931846680ab01642688f93098a3e2c25c8f8d04723dcc02a80091f2220047cd80670d86119c47f89052402257c3b688bf100e3a8c1b08f9906a249140b58439118d01660048f9100b23e342078f9307b23e2c9a683e502ea15a40048f9100b23e342078f93011209447c4408980123e4402c8f8d081e3e4c1ec8f8b0d5e47a44028f9a80b301647c980091f220944032c1ab1f1101660048f9108823e2c4278dc880ab00242f68f90805749cc23b4009892e00242678d1b0056045c085819b031e37142488e288057125c00485710012127c03b40098012346c24b84931f2605d402a87791f2a01640b3851d1b8a00ac7c6805b0d86127202cc1750012346c044849300aa0b5424b85ff096214ec0cd818f1d463c4c42491dc80ab002468d849702ea124c7c980591c52043c53f8f8d09623e2c0188477124221d402a40598012346c07c80591ee601947c68e3d0929019604b8dc500b23dcc0048d1b01f2125c0ba84931f261174361805b02ce14747ca869708fa22544ab80651f2d025e02c8f730012346c07c8175092e124c7c9811b00560e247c584b11f1a1b0c02d922b271e3e5c4368065858606b492d837f06fa119c9548f9a80b3002468d8175092e124c7c986c500b201946e2811b005636c49c78f8b10e24c0c258891f12ba3e3423c847d245613d434c898f1f2e3e547cc8f9b0e060cc2032c0091a3601642498f930d8a125c0ba80651f1a12c47c5869b006211f44ae93030935019600484931a3601647c986c5092e11740b3851d1f2a1a5c23e886112ad002624b80890bfe05d42498f93099212f40048f8b1f1a1a6c361809708fa25644ab920124b6019204bc497011217fc0048069097a3e342648f8b01f205d42498f9305aa1de47ce8f950cae024404782390b023dcc0a18dc5012e009c12b8f9b0b663c4c0aa923c84af4c6c29c86790045050e338923a81f3124c7c9849701f213247c5869b097a3e3404485ff1f1205d412a880310123e747cd8f990e9a4d547898a5d1f2d03e6249825c811302247c68497097a346c0c78f130b921812044c0890c090196232923b1b8a01940338f131ee6276411c8ea3033a3e22044c143092611740b38f8b02ea125c7c985ab01220224047807704ae09b447f92012476371404b80f9004d09b6361846081f3164c24b84931f261b0c22e869b11fe240c900895d08fa1dac16a87790aa60afc7ca924f00723a8c0a685dd2726207407c4257933a01da0a1c4970926132412e84970992346c2588f8d09263e4c302826d0286095c16181ad06fe0df41d98f1303123a8c026816d0bb9050e68d81751c52043c03b8a7f02861de428e8f9484db125c2648d1b09623e3402d84931f261b0c2d584671202247c0ba826d06f61ebc23b851d0236371224bc4990926095c2498f930932346c1d88175088a3e2c20b8f8d25ba3c6c7898fbd0a1e25c424b449989421262252c3b510b9128624f860a8933124c7c9817508660fbc7c58f8d261a0e5c7cc87fb1f35124e2498f8d0932346c26984a50932346c1288f890942134c0c8819d1e263a8c035814d007e04e41918610894b05d41e98a651f15128624c91e31a351266250849902ea124c7c684cd07c23e2c1cc8dc5022e128e00c8076894312640ba849f8cb63e7224cc4931f1a12643688f730476069c7c4449d88ca241443a849b824a4e3a24cc4931f1a10042638f8b0062016c0928a83271d125e0c48ea28927124c68d9333092b063c7894493a6663c4c128934e89233a8c4ec8f1287af077c03b41198232077c55e413b8dd61f844094119928a046416989f3036904660da811902762f241eb88e523663fe49ed8ba887af0ebc4a293b707ae01749a086890f422ea209dc13b0369046620d8118836b075404c413b928a1dac0da41358032190409d8135204d123e501848f216616cc868448f8b5e16b2246c719091704fc192878686d7498c2324215842a2294481846485631ef415843318db60daa134c26915fa184c03b426980ee122c134848d07ee0fc41fa8aa315b60cc455c448d80ee10644e2448b80ee212c31f8a070cc1122696880d9275e3f141b1923c836b021c42580ab150a06d2243c91f08bd1216192838689074d6c2b68a448903419483883d9210911fe831840f20bd11f623e86f088f311f42b1447788fa1582237c47d24b9119e23e846688cb11f4232446188fa118222fc47d0ab502d625680b4888f126c05a4445893a02d2220c499016910fe2a680b4887b17f405a443b8aae02d221bc497016910ce24a80b48863111c05a407f80fe02d2216c4a1016910ae2f580b4882f124405a4413891e02d2207c48d0169100624580b487df122405a43e5890e02d21f0c48501690f7e24180b487b3120405a43d388fe02d21dfc45f01690ede25280b48763128c05a43a9893e02d2192c6ef01690006244800085ab49fc16a423f88220c92119c23f04650306060802483c7168c0f143a38f2228b21cfc4890d39086636882188717131c4b74389892a38da1a3c3ff068d011e02f804686f311bc0084119823200621b8c7510ea907b60f689a886c717444a8435d8856009213ec27d0031) (ReplayFast.packedGroup 6 0x1e4a08cc119176909861ab8a58843b1f7417a420d8dee10ec356820d043a4f9c03b421da85a083637b843b09461bdc09f843b0a8e1abc355820d043a1e4c2da824383aa2a9a10ec79315f9083635586ad13fa2a4a0fbc1f707a610046b341f7a1ea10dc6bb41b788d21b4469a83e1202906c6320800701e64b540d881c083673d7c0c78d8c82f310f44b5416f82f205bc21b84331ab105e68508d55088a42fa0b7cd51076242920b4c3e1086e44ba0aec3af092646fa0a0c0bb0e32308209bc13707a610046b741379afe10dc87d4013802644c46c483e1220904d68b184371b3504c621984451b0904b63ee8bbd09de203a07fc0ff025a103c20b8d90825b35dc1db913881ff366c8bd84132285037e6d2914d07c2448206bc0c51b22359c2208d9a818b031488683b7222d0316222844722f5030e0618d771b220f646b340c38152443420990f48153111c1f09138813f10dc216910c802b05d4740803b1ac1004e00990f7080235aa009c43704d9001e18880c30026001c169863b002a4c9c1869209013e0dc418182d103aa32245dc8bf718f630fc40a83e3015209842fb815d036e223c4d5888b01761c4443283410f96116204fc019043a4a1200ac0190aea4f6c62f80c3002a001c18882d3002606cc186830301ae031407f8373013e07546d980a91771035e00a824b2771031600a93b90262090491492d505d50056061801303660c0c09681cb039e104400a40c3a40e0c4423e801881630e943ef91aa8027030c903800700320c3418880b1066615d400940b182f2006409a92a7268247d40588a1a802b005494c80d681870c4418680190b06001c74783330c8205e49478ffd135e49ec21a81c304862122003d207000d02562f980c502d1001e3b5801908fa4f6c064827d02820ff416893a10bbe0acc04a80070e7a030c06f83af148623ac474886710ca0c943c28813027e0bd206fc01918be0254106876b24120acc96591b701924e8423e80f3012210e46e6845b0c824d1c13b87688187006462f8095041a48243b593db05664b2c06493a1276211f407981410606075431f8099204e27dc09b814d291e14fc30384e90ed2116c13b4007828209f43d0830302824f6c003809518be05c45d6834717550256064876b00323a3c0094007828209f41688103075e0f6c1308741102a0ff452188e511ce46cc45982d7115620c471a80c302de1b3c30d805f03ce4cfc42f889f11421ee497c80df000e025418e871f04f607dc38a89088567006406493a101e6317c2a185c900f2477493d84390c0d05e600c81cb039a04b450a4141803215d419f876b240e10e40a080138032317c0bc8379276211f41e480f324124e842e48657001a14fc00983a309d606f40b34141867e481c3b58019276211f41e483cf27b603cc62f82b3061a12040a0824b048248a41aa81050fea1cdc76844398ed6006423e93db01e6317c048843902821206181820d002a035a19fc019026a4a9c713927b268247d4319928f1ffa04dc34480b10396161c0a6948f0c0e53bc21a88430487090c126833f06ad0ace00c8575240e00649d093db04fa0c345ba84050e820c0c04c826100320b445af81d91ff226844d18865116e0acc06d81cb02e212545b783a70901125613e8ff9134247fc186872f16d90c16182819b030e3452182c3051d39124e1ee83db0131056e0ad8098884b4564896881b1eb90ed68c083b122c10e461c8911522c210dc6cc4391872244242168d6e87230c4c2238d8c85f30e447e68148853704ac14d42cd9dee067486642b59e920644851426b80ca418c83b84371a8d08c6192842b102505fe9ed938682ef00649c38177061a05fc1878077057e10948fc417f82ee0c3c1bd82d1241223c4495817f0132098400889eb258a193410dc0db237505fe18081778c6205dc51483a7081624ac0bb8a29235e245c18c80110a3627aa0bed0a107be42c20bbc01113d60ed40bf88f105f204049df821b23621674118817d02ee0b3416487db122e09ac013892b0e7a4cc432686e9105e26842f683ad2a5505fe15a884d02fd0ad6a168077076a0ad20bfc92b002227ac326885706f638d44d08865004a245c0bf81f483e717dc0f94491a0d641d41f08d4e890f36341f091348903177c2ff8325102511fe03a829688fb4824079847d0395089642585670c7a4bac33e87230d1503862dc841301c1023e18f882504360894a5e808f262e46d223ec56726b21a9401091b71b9911e66a383e120c511de240847f07be1104837446787924da2230c6c90eee00aa21cc5ff09050e265b6814f16d50d46183835086ff04440948ce486fb367c2208d6e86a3053c6b14331999a333c1ec8cd285c736646cf840f1afd0b7616e8dfb07be380a16ec40f088237da16acdf91c16110470442c39ada0f4c6be42afa20e44cc1f08d8a84db35ec1e98d8884af0b8c17289408287470c7ba411b8236103c1ec9118823745fc1ef9112822f048c08e8cd281f32dcc16e8b44812f385c1ec8dfe80cb019421683131a8101966a2844720c1006e0f286cb008e1bfc44f895f00363ee202cc0470d960abc9ce400980b2346c00481a91f2100ae015846480b300247c8928100ca016404b84cb1f2600247c8880710023e649378f9a80cb00240328f90812f01540ba805900123e447c58097097e))))) (q (q (q (ReplayFast.packedGroup 6 0xe40e481791af634ec6d0955d015e4a344498ced238206e42998da685af33f467b8cf51a0a019c01d955d015e224c66c91c1037214cc68341c9839201fc032823b04a21ac435586791a4234cc6bb90390567224c8e08969053635e42998ce313da205c1b086cf1afa4a7c6bf429b8ee21bfc15286cb0e8d07262cf803900fe019411d82510d621a540e4844d11e623ec8e088632072346403386d1102e06e466d85331a51072637b83d900fe1bd427682050b12072403f82510d623494136c65b1a59072627686f500fe1bdc102858907b2019411d82510d621aac81c88932382496c0e480a91a6e09d403381b91b260b5a0e4c07f0476094437b865b0c0e16ac69e814b80ce183a008c0110c1101fe03f86b100c60944357801502ea019411d824d0d561ab437a86f70cf21a540d9814b056609b46c28d812aba166c44c88f9089a08140e4837b00ee1dc46c3853b053509b60a581b3088e40b48ac955d112647049ae915b0a7639dc4f6881706c21b3c8af929f0721052e0d990fd2202358480a955d04ea224c8e0935d220614ec73088170d9e0c1c88388a7029506ce0d990fd1ac2104c87741b38366111c1f09128836735c41ec8d8080ff06cc358806302ea019412886af002a1bdc35581b72aba224c92d91c10c1601fc30341b784da440203fc5ab0476094403186af0dee01fc6b88d3500ce06da03fc5ab0dee018c12886af00ca08ec03f826b26ba05a40db91350cae063c7aa85cb0b8a0abc29c86cf12aa39b2135d01507c2408a0b4c169220506ce12880630dee4ccc0d986af0d5622b413541b38c16195c0d9426ba666018c12886af00ca08ec12686ab0dea1bdc23f82ed136a0b240a3822f053609ac1c38771220509ae126825100c61bdc0a3829b00ee07245674065849a094403186af0dee09ac830806520ee351413e9333031e3cc2176c5350c0d09ae12682510d5e1bdc135853105da182c37b86af04a20934135853105da196c24842ed887a11e4837426ba58a09aa175c01926fa1622135c6f504d629b415f80c900ed09ae12682510d5e1bdc135865b056a1242135c6b1049a002411d82510d5e1aac35686f70d2a09ac21e908b200a421c6a3906300620f848378e4d003614bc84442c38dea1bdc27682c30b110b5e6738d371a4a55446b942c383920814276823b049a1bd437b85310a5e16d42f282c301aa0b2435886af0d56294c317843d05fa3782161c1c90a620ad2130cfbd0c0d072610286f704a2018c13084ed0d5e1aac35685b5152618fc2f283c901aa54a4223896b266611fc0e442b5a666072a159cd89088e457214dc08106fe3512130c063040a1bdc27682510d5609b427b82610bca16d406a4297852e35c469a92251b0d0a5e1f0816926ba408a13ecd4507c241b2102c0c9049a0944102427b99d2111c7434277a3120f648a7426da25a0f846c2426199a20f8470040a9815235dc1ec8d90845f3d740c78d84841b212c13f41799f9e0f8469540638d621abc35586ad0dea1bdc33a8547041a0dec13682d3087e0e1c0038063062613c421b83d309e610c40bc822f04a236446d28657028e299c14b422f86f610fc1c3831309e20f4c279843102f2053c2a38261047a08bc8709183074e4ccc1cb839518a908be1178fa91fca1ffc1cb800284c310dc18980070a8e36446d28a1d0cae199c0a3422f805a001c13081910ffe08bc79a85d30005098686680952666375a117c41f066e098463d4179800e41cc7e581f72292381c128823d025642dc8148e73083e48e415188df112d018e37b86ab0d5e083437a826d05a610fc1c38063000e151c358867902f2094411d81f7026e051c0a4822f0802066c0c78ed513b23d12117c2d3087e0e1c003837b1a3e357c6a08d3104ea0f9403388731ac635a432b85390c5a357c1f28d6300ce1b443038dcd0b56170c6868469058624144af81ee82f3018c10686f50dee09b416985470d5e08bc0bc837b087e0e1c2a382770256265a0bcc6af0d5605e213bc43f070e001c2a3814702920a6c21e82b4845f1bdc35686ab0d5e083437a826d05a610fc1c3806304ee1ac4117823d03ee09ec20081a7213d09ee0038d1f1a8209ec6a8422f841a1bd437b826d05a610fc1c380070d62094c04586ad0d561abc03182770d2a0acc095827d045e10bc890906b1f860eb420f827505fd08be1bd8657045d0ace00385470d5e1aac0a28095033a064435786ab056613d46df83c71b690ace76e83c71e9908be1c3800704a604ac13e822f21ea399483390190da2019c4b2427da13e412c8058e550da21ea2117c387000e08bc8008f7704f7107c13a833705fe098613080ba845f0e1c0038253025602140ce8191045e3cb475b814d13625242117c387083e08bc17688bb117248748e081a128fe3eca117c00706f60a841518e2d141209d419b83a3045e0bfa13bc007087e151c88e9069002643dc27a8251047a37f4855901d0256107c36880671fbe39a2031c20d0dea1bdc13682d3087e0e1c1bd86b10d5e1aac356827704a208f421e827b005a001c03190a3056a1ffc2e9911280c74ccc2e3827d214e412c857900b1f3e3ce432b827500c614d443990a884fb06443ff8f5084f742ac0d5819122224ccc7a742778dea08341bd86f704da0b4c21f8387000e1cb2136c6af0dea08341bd86ab0a8e) (ReplayFast.packedGroup 6 0x3552023c6f500c61ac435786ad0dee011c003824f070e02ec1bd810b0102048c19b81ab1b29048e695880b1a49042e32d865702ea0cdc0098d8908fe042c73f40bb8dea1aac3568204808f1bd435586ad040a1bdc37a86ad0d561abc3588063005202ec1bd81790aea0e1c1038047066e002412b826b024634941ec8d2084d714c4405955e808f011c298852284af00240918d1e840f1bdc37a86ad0d561abc3588063005202ec0bc8207066e002412b880b1f6d095e37a837b00420b4c27b86f70aea0e1c35881111016373c4fc8e32840f1bd41bd86f70d5a1abc35880630d5600a405d81790aea0e1c10380091fd23efc08883d91c7214c47e74207847a1bd437b86ad0d5e1ac403186ab005202ec0bc820703564442103c37b00420b4c0a784f7066a0dec2ba83870d5a081c50688af1b7604444fc8e1c840f0eac1d08c7b26c631520bcc37b065a05d432f8337066a19040b58ef081770dec32d81750f260b4c1a080bb066e0cd4882907f1de205e427b8275083e225c70788bd008a0bbc081854f02463de46c44205868202ea0b4c1691b0d041e82790a12162093c08341e184d634d20e4c27d20c1064e243910882f300ec9cd8527247241fc13a916e821b4284858810787c23552057d0bb20223ec40578e5e80cb39140889004808f019402340a98152104c22390fa815335fc1ec8d6e80cb01946b583d91af501fe1f0914080cb104c22390f6808f444489e83e11b2900e6825904d07b24142017d2d5152500a603280390222011c01c802900fe019411d86ab0a5e00bc15382a3208500be03f80290a6208ec126852f059200bc37b80a9040a053c56840a981524f042ba8ace815301dc2b588f4808f1bdc0178179088e019408380d1113223e444b88bd04ea00ec03f80a9008e095c32c8039022200a411d82510d5a1bd434a852f06be0e1c3b88da71a72166c151810d089905e60178065020e034444b88bd04ea01fc054804704ae196401c8111005214c411d824d0a5e0d7c2b382c9040e2b3c086c2e708360b0a083c07f0152011c12b865900ca00e4088802f0052094435886f50dee0434297835f020e3f9a086c111088e14bc1af8d29020f1dc41c340a980524ccc03f805f8a62072a023c05f007200bc03f802900ca08ec12886b11a7a34b406888932382011c2978daa80bf00bc35886f7088e3fb401c80650dee00bc223823b021a40f403f802904ea556c297918a807300bc01c807f005214c412886ab0dee017c13d9333031e388a02fc02f00721bdc223807f005214c411d805f1c8a4ccc0c78e2080bf00bc01c86f7088e017c03f80290a62019435886750a5e072c08385c91c66288c7444039805e01fc014853100ca08ec12886b10d5600e202fc02f00fe00a429880650476094435886ab024600e666e8cdb19d2034444989690a5e0a6c675402f80ca017c091805f00fe00a4298806504761ac435786ab005e38b47328e4104ea556c2978e66805f017c01486af0d5600bc0d4910d2666063c7a6402f80be00e4014807f00ca08ec35886af0dee19d40548179005e55740c788932382064c45381070b92444c80b86cf102d064e7938f49102e49b436785c71ea105e67db865b094502a60d4805f80fe00a429880650476094435886af0d56347c6988d6719c209d402f811126f214bc6b4403984a21abc6b78065024600e403f802900ca08ec35886af20423f0c13a955b098500e635786ab224100a601486af00721bdc03f81c904a2357c0d48fd921e100a60e486790dee1bd435686ab0d5e1ac4032807f007205e4128869503c2347c6b58d6704ea02a432d8d630326227c90e903903f233ec196816b0b4600a20c9c6d100ce06e440b8d690a663382014c6d100ce0ee41b0933f113e487481c925519f600a495e81931a1902a603286ab0d5e094401c81e11ace1ac468f82750d5a072433c86f70dea01fc0bc869506f61dc46b480a91ada09446b586d10a66338440b889f114a4874481903924aa07e43d38cfb00520cb495e8d0c83c3072401c807f0d5e1aac37b841303c23f6488641e18dee104c0e486790dea1aac35786b100ca01fc01c817904ae196c32c8fb7024600bc13a955b2aba224c8e0939503c1095e03f80650d561ab437a86f706f60bac00c83eb07ea095c03b41c9807209443578d6f21f61aac3578039224200e435886af1f8619e437b86f50d561abc358806500fe00e40bc802f2aba224c8e0935d272a39ac299912482f308ec12890191a623ddc017955d1126496c810823b202609446988413202e016c32d837b0ee2406c054901f0d9a11a42d5926c80731aac35686f5007209fc15f820500ed00e601c807f0cb605e2054d29f1072129201cc6f700720f84223807f00ca08ec12886b10d5619e405490251f8e034444991c126ba44ec8a085331cde27b440b83610d9e4a7c89f403980fe019411d82510d621aac33c80391a4234cc6bb82b301a105e637b860a807308ec12886f707b200e40bc8d370c16094411d807f0cb634f201cc03900fe094435886f711260724692826d0c15072603f806504a21aac37b869500764e6c06881fd1f0609c46c8832d19aa182c02285750ace29da0bcc6f704a2019403f83d923821b4440b80670372496c0a585ab0c0e364c673403980fe019411d82510d621aac35686f705ae)) (q (ReplayFast.packedGroup 6 0x4d3483180a720de00d41388251047a0924828900500121b4401d86a924aa224c8e08f151e66283407d40a7a342028e037937b01f50256051806f012a04e490740a39f9a11da04ad1a100de4dec04a4035806a46840518a0d0395028e8d08095a9f23f6a01ad1a1012a00fc01a8f78813b418c8428477086614c483b4035812a4c046f086410ada4ca401a9076812b4c047ed4035a0c600d427980a1012a0024354846f11ee23ec48f886308be07f49cd85b91032422c19b905104a2421447087732111025635d8245049254d2031c5ff26510096012806300ee077c4d2406380c6104428f938680c70f5c0318349112227fc328838280c7029ca0a85e302fd01660088ff080ab120c4708994808f1f2c1c3885506b900be0fb81b6805b190418540298d6e0a7a00dc1d303be2daa00cc43b087e0b4a008c0110d5a006435593fc8033004400c809d0d5a1aac13f40198dee1bd400c801100521ac435786ab0d5a1a548758fb1215e439401d802d20ba093c11b8d5d20220f8485d85310a5e397c00d90e8805b3ec4068889312d200b411e8d5d07c2111c85d90d30a5e14a478d90e92a8a1dc41bd402da0220a6c874852f0a6602ba00cc6ab00320044356827e8033006416886b100c6004401486ad0dea432404e842903ad006603180110d561bd48b9801905d2001c84140198d561abc3c986b100c605d401486f70d2a00648508107209e00ec12782370176355480693331e7a0624763802d112647040f790c70cda171c03a83c105ed00b600381fb24aa37b4138804501aa52ecaaa80d30c82266427592ce803300440319083049e018c35780110dee36341c88193266606547af40118d5a1aac008820d003201dc008884d0b6a490a00cc6f5285a0cea008c0190d56018c00880470cea1bdc017802921821abc88086b102ea1ab48b7803b2472025483d889324b6470402a83c9101600b46c283e100b100b611e9031005a250c0a583bf117e3d742d5881706c225fc73d402da2b244b4523802c812b093c6c283e1088e01660ca842480ab00a403186ab21821ac40ba86ad22de1abc880803b2472224c8e086f50cee19d421390e320f6102417d8a5122da099400186c72061011e01786ad0d56004437b80290d621abc32d85670aea011c25780ad07d2011402c8509297655bc04a80a321c60152051c24f018605b44cc4095805e1aac35880290cb600443568094808f196c01786ab002200a435886ad008e02560bc8054808f196c017801100521aac3568047080e0152023c65b005e004401486af0d561bdc0238427049e030c29892c4808f15d42b3865b005e1ab4355801100521ac421183e7008d01565288652808f0354195816b01aa21f40ad8eaf014500be008802900c61ac435786ab0d5a1bd437b885d068216d454985e5079200bc32d816b087a0b32017c175218245bc3c983370282383405180070ce641ec20f8ba0802300a403186b10d5e1aac35686f50dee1a54017804700aa05d4008879301c20f2408883410b6a17940a08117012a001c1278237062a0a840918337014604646688dd9074a0842091d0a1024637b20a0d3b101a904660a08ba0812b05d43398119012a045c19b8ba12762028c55a82e51bbd045e88281231c1d044637b86ad008e4f9c00840e18d561bdc35680471526004202cc3010ab9015632d885d07d60baa023c6ab0d5a1bd40238019022215d42b383410b6a2a4c2f2885901aa015405180e1049e01643178de510163782070c56700aa15d405180d50d621abc35586ad0dea1bdc08b823701c238546fe844719ad03862ba85670146035440580e10c5e378208bc0290d621bd4920825281c315d42b380d501460f341e49215066203844058ab5022e06ba02cc24f047a016202ac5750dea490437a86ad0d6215d435786f700aa06ac904862e8357002419b908b1a9a111c83440558dea1ab4358802903560f241e586f7047a28341c78a5100b218bc02a83370bf6422a02cc3cd079201620d5c3cd079233e4127823d035618bc02cc059058d06ae457805482f350042d44111a74200662da801900ee042e0e98176808f00a403186ab0d5a1bd437b804710ba0fac17581dd2179011e017802900c61abc35586ad0dee011c85090bd01760f64127823d2162413c3b890c3074614ec2338a92808f00bc2b3857500521ac435786ab0d5a1bd437b85b51526020c2f280d5008e042c08881231bde111c665412389ee09e408c41119f4a111c68e410b9aa206a48514047879a0f242b38575049e08f414e8119008e412c3b8862f215201662998466808f13dc0918ddb058a18ba017c6ab0d5a1bd402382050dea0dec37b802900c61ac435786ab0d5a016432d865702ea1e4c86290a105a6089c21880950216043423f802e8217093c11e9009209e403472c811105462a3a02cc32d0dea0dec01480630d621ab402c83870aea46840ba90c502d6089a02cc6f50dee00a403186b10d5e1ab402c824f047a0dec9d0837b00420b4c08584f70862048c0bc869500aa00e482c8fff1c9214bc00d905682f3044471f8e5b1c560f640688e57112614bc4b4829b1cb9048e29889f91bd60f646f7410b8552412c4fc811d1bd1016605d80590102354202cc0811aae0f646a985310a5e337c6ad81110dfe34fc11b80591a5d02ee85090bd088e) (q (ReplayFast.packedGroup 6 0x1dc34081e304ae207c0e38533001a045c2cb41c78d0204b431585450db6054c2cb85db00d6073c99383cf07a2024c52584b304961cdc16c834882a7003c00b809280ef095c03b40dd81ba165a08bc00f1ef101de102812d103218ac0fe80c906d214cc4fc810b241200342c0827f0e4a1cd40a9897908ee10ac08b82ab06ba047403b870682a70a34140824b0c561c9439a894912f21f1c1ea897b0822071c0a943698c5615149048fc525b10d7e29892231f450aae15581d303be2d121aed3e503aa077c55840bda72202f2194c75306520d5e77083df1dad0cee3ce81e301dd0cd619d8334836716c42c041238366048c0d983571ac60f4c6b9427784ee448a1acc24d19f10d5e0d98401086e43c216cc2d921960f6485242d988ba0f7c16c4355947e175a1a4c34921690d3e7ba91c30d8d0d2684f844121650d0636b833f832a03ba19dc33f07520cea19fc33f07ca0c4c879433f867e43fa16cd0a3081e427a169c38518160b64169433f87b244aa19dc335081e110487742d398f6053c1694335866a43f487883ef22150cd619a912907be455a19ac3d3086644da012c359004908ae115802486671e4c012420d841a0092004c00900490cc6ab78024805b00b401241b183620092112c22500490cae471802486471e34012431f8646009215ec2bd00490c764ba802481ef03dc01243178d4a009207dc0fb00490c461b48024861b2634012430b8a6e0092181d3a100490c06325802485ff2aec01242fd90a6009217dce1b00490bde301802485eb1c1401242ed91ba0092041c08300490bae747802485d336a401242dd8eca009216bca0b00490b3650b80248593377401242c7a6e20092162cf6b00490b0e3ac8024857f283c01242b39a020092154cfab004902ae0558024854f4d6c01242a1aa8a009214fd3bd00490a76942802480bb0174012429b9182009213fcd0f004909f67da802484f74a9c0124279a5c60092136d217004909ae2ff802484cf215401242659096009212bc8590049090e2bc8024847f15b401242278ace0092111c6650049084632f8024840f197401242058cb600920fec659004907ee32b802483ef195401241f58c8200920f8c63f004907b631e802483c7021c38d41dd804a1b7c31e8df30e1207c20ebc42d22f500860108024813b0094272809d036f00942be863d26e2232c29280d11b8506d6012863d0ece04ac50b41af804a18f404e8766835700942b3863d03564d6450b86dd096a01bc23d9269013a499a0d5c02500863de409588dc834b0fbc20b8d8a834703440b340f381e6001c544419fa75200920ccc19f033636420cac5730049064e4c8810a80ab0154012418d9a1600920c0cefb0302063468b41818346065c74f41778cc600920b2ce270049056e7a38f5507be3d6a0a9c737091d006600c815b008d04b626d81648217483c0124005800a0092077c0110df5009601284a281a3001c02180d0804b042c2d180ef02060092077c1d303c605da066cd170322357204ec63d01dd018e1a4863f00c631f44258f0880c70d24043816d0ada21e463d8aff07ea18fc04e85191052018c636871118ee154c3ee864d12c245e45f889c924190276416808702da0d2443c83f50c7e48240a98411025a11ac2ff8181001a02748db92cb25b21da4549870b019904b61a4863f10f2021c0b6920902a62fc42028c7b07ea31dc3ee864d0bda50bc4d0886503261f2c40c914b03ea04b41cd8c230dd24f4418f81ff018207b41338da30446501c11f4193a4122fc41a4887918f6021c57f83f50c7e20ac2258711116231b20a9cbf1080a31ec1a48c391ff21f7c1d389a111a247fc4328abb18ee17b43b1815302e604eca6893612856096c3db869900ce118c232417985e252a20b6c16d02f231ea0b6caff24120c9421d834917e20e140bf88e3187205b463e8741121d05fe0e98b6c82f32bfc1a481d316da21e41a4864110aa47d42bd93411462389c01686070a1217120b6c4190692074c7fe8b6c82b704fc00c8386813b1fbca804095812a02720a5c3b7088e446a0a4c37d1b31050608c85ef0df5048e21683e50626357a08cc01123d1045e16e8e10822304dc0c940e1a4122b2206ec5330a62003203bc741070d011e03b804706d22bf2023c04715be0374208841515de038456740dd80ee3ff4121404780ee0754553864b02b22c4c4118aef01ba2c644928acf03e61e8402340e181ba2c6403b87a10e660e1c43c8abc81bb106403b8e050485034602481488177069c0ce81911afe3ba45068f58814702ec03b80a310962b1a051c0a3157202ec05382b700ee075404c9327156e215449283870f422aca05dc0a3157206d40518ab9014e0adc05d80770c7e018c1d780770c7e198c93283f725824c2455f8abd029e51ec85740bba5823dfc35980770c7e1f6406e924b0176141c2b9873a817712a403b40a7814e028c55c40a7814e2ad405d8ab700ee208c0da40bb814e2ad40578ac729262afa057c419069d029e03b81b5014e02b418b8ab6815b0fec32440a7836a23444d08f23027a2b1a051c36900ed00e686e90af07be42ea01ac06706d50026320935b234200d49a680090146094401c81a50332029c5068f2d07b23cba053ceb907b23ada04ac0950626110483c4095a0c20ea483240358c82025432f4009a342) (ReplayFast.packedGroup 6 0x3b5204bcee507a63b6a01bceb707a63ae2001c003006e025c05e843307de43e204bc43d006e025c0018205224e0f7c8aa4097823644fa01bc03703563f3201bc003087a045c01b81a51afa0ec48994037840a455410284171b59000e21e917f228a000c6ce83e1080244648b481f7031e066c7b38f0101c601340a688772391000e0019145087a45fc01b911907a6025c05e40378086370a001d145017e45a41e99119008600dc7b3800301263de40368e91207e1b440c890db0f52092c8484003a28a00dc7b380bf22d20f4c88c8003087a45fc081800721221df404c8f0112e22f042768ff50322436c11c903f05be3a4409589e90bba181a04cc037030e3d9a01bc43d22fe02fc8b483d322324c348cb8043000601ac929800721221df404c80371e0102661bb8970806f001c8488103000605640ce90db0472091481f8ff504ea00dc81c8a8f112e0a8c45e8e9105de04ac0ea81c50532026205fc43d22fe025e102919a80a710f40bc913f017e365c127934d047a0924846911320763fac1e980670da2457c02988932382205c0dc8e8d0a6609da029c0532736025c13894bb027102fe89f83e1222602340cd8ef88153449c8aa83e11b59025604a9078814b451c1d88d7e80ff0324111407d8dae03ba03bc6d301dd01460a4814b2302111488a404b8096451c87d84451afd012e02583df082e35ba025cd9f07c2446a020c0a9222a01fc6cc40299ea60f4c7af402780fa296c1d887c4803f001c0a382f902ce181c0f8864e8027034422a400b80ee08140fd801f038e002c90c801303c60cec40d816700d600542758027029a49ec0e084eb000e14e404387e6802b18b42e2815503f9004e00f807712a6002c00f807724a6071c00c9219040a059c35591e900b24dd407786d9055e05a4138867f03c22064009804103920a94025889f1142487445e80150052091c08f810d083e0b9a025c1e102d20a5c9ae8d608083059c168824d0ffe041a005c257038e007c03b82050082002c0f1833b1036068a005c041038e007c03b82050032002c143804b008a05d40f2895302ce1aac8f4805926ea03bc157816904e2042c35f829d1032207c00989d30d4e1ed400a82ab1126241c39f8743070e074c5c8400b8082002c0e3801f00ee0814052927b00a24e440b3816f0b9206741674051801e02fc028800b001e3a940b3881b0b92523c38d810908220a0a028d39100a102fe1a580d50526059c147881b0b924cd4a4740a5838e0064020801f00ee07ec10286ab00b24dd407786d9266602fc4f18201053a206440f80a5049a03741a581e103920a9450f82aa81bb047c4e9838705561d0455881d5160d029603b81fb13c6071c00c82050e220dbc1ad82d1051e0bc4155800d0b0202940408bd1033a33fa052c387045a18dc1ae8dec8083071c00f8077007a010405286ab23d2016419d937501de1b649998251049e207c14a8217001a482a052c03d007e07144f7800b038e007c03b8205014a206c2e488a71fc2078c37292091032006400d82ab02fa092c06e832521020e1c0e982b882fb07fc19385e70ff64312052c03f13de071c03b8205014a001c125801903fe05f40ce835683ff3bb40ce90be814b071c00f807703f6081405240dda05e41e41529164814b00f402089ef0c0e171418e800d264e482400c85391c5e03740ba8e0b014a09cc83c41c78f1607060e0800d038d07f62539278838f181c03b41c180ee254c00f417ba0c241941f7905e82a70d5c776414f87de3d2a00fc267003d04b60e5847500e9007e9c8801e82530a2c0e6401f98be007a04ad06d07be418200fc09500ee08149888019003e4dd439d816704ae1adc0ba81cb14424c04034937b2482037483c95431c1609cc04c401f8396006404a8077040a007c14486b7052607fc8fa829d103204a40b3811f23d2016407786d9048e0abc1ca853d1a4602e2094c069049209149bd80dd1dda43fcaa19167217e167c19c8b58803f007c04a8077040a09c4094806903f64dec4f187eb025a00640e683d1052a092c194412d849e332414a412980ee081400c809502ce1aac8f4805901de1b64157853d0d7e015c0f088190c56004c2ee80150b02224c8e087e3267d005600a94cf02e9037609483df20da037470041299bf2418406ec11d090902f6899916907be441a052d0ff225641e481795511cf1025603b809508ea181a04ac07703f6072c03ac075014901de12b9391012a01dc06e830280ef01dc05e8531060502f6181807703fa14a40e5833100f205541af4077812a4e440bc833503fa04b403b862d0a5614b400681cb02a649e204ac17927221e8c3ce878b0f4a02f419a806f012647cc007831f066a09f404a92090556542400d814f02be04a40ef88a305a9053e183814f02f5006e00d804682f7405c152910e82f3032418141179b2e45fc20b913e817b1e8c3ce80bc81bb037429680ef0dae01dc19840dd81de207c40c8257040a1b5c19d86d926ea016435591e90dd207f42a2817924ea160406e843d234e070494d8293050a08240e5827f135e2834129955f07360d1456c83f926c103762a29275087a072c0e784112532184406e820905550376127835880ef081403b8059067603bc340946901ba003c7bc817a80ef081403b825701924824317831508ed01de102812d1032)))) (q (q (ReplayFast.packedGroup 6 0xe4401483b51b3100a610381ed12dd006600c8051005646040148d99082e041c8a0402b803200ac01882e3076e104c8a34031820e0142015c01900a200a6086839c8033006422e80410582060200cc00100320d040cb8d7e8033065403e9140800300047af822700023d7c11f80191ed200ac7b180311eb20f7c20b8028806300047af81f70212035c7de814900de541a015c0191ed211041db80299ea63f3468b4019803200047af84d1032a094403e80ef00ee056408c824f1e8610bc7ac86750db23dbc7b88f37083e050479582a50eba0d9c10c401980023d7c0ca8d17047e01f47ac823307c202347a94001856603d400080191a2e0ec421b8f6912de3d4a00cc0010a8e00a41cb80331ee23d4c0628019049e092479b8f250056040c0188dc1025608f47128f2b0d9e1ea2018c6a909e6157c48e921d1f0500ae2a3802900663d4c062824f1e6e0e5c7b8806f23e6094411e8dc11e860e54795812109e60d9c57740298a8e3d6401483ef269a3da2000c54704d601347a9802b09a612f47b48f590062000427884f31eda370401e80351e6e29c471281650fd500d6003828f17d64b1a018cf590d86151c3b587790efe1dcc7b68f371ede4c441208007046a3c94795839f006a0adc1b087e31ee21fd40b493e9107a05ba015c04d1ea6345c01584bb1ed200c43b587790efe1dcc7b68f371ede001c29d8e25021e011c2798dc1051e3df406a40318d36345c0278dc100f608ca015cd17009a151c7ac8167006200ac79b40318a8e059c00c8d171eb2016c09384611ede1be408d83868057006402d82371e561b44092802a80331dac0768f37000e006402b8f6d01ea013425d84d31ea63d6468b84f10d4200c4023812f046e3caa07ac5470445015e2a382230d56001c00c8547009a12ec26982371ea64c4468b80570e760a3c1448dc105223c92076c5470ed61df43bb8f6d1ede1b4c9c481f107ea2724077820704de3dc4269804d097618b468b8f531eb214e401886cd0b4a3892026c4c9098e3da42588f5909823d7c68b8125046601341598ea508b63c9435a86c10ef23db206bcd17047e0edc7b18233096e017c2228f5280f7035c1118d171ebe0ec4258812d1e5603b403d82b302ee07d40d3816b14be3d0c0038147076603d4909412d9ebe0ec42588f531ebe18d479b80070d3604948be84ed02ca297a06bcd17047e0edc2228f6300be3d4a02cc0fb01ae07d409680fb040a0d940b38059001904b62e4812c81af059406b81f51f7a003403b804a82d31c0c0b440bd9dbe0f7c781409582f602f404a41898c0e0cd206fc04301bd060e13684b105d9048e26b812282fb51249bd416f841a0bdc39d41698d660ac20adc94d0565056608c8077107d054e0f6817682a306c4422414f82a24a0c944804504d9035e0fa80c900be035c0c689e3037e28d496a40fb81f6053601f8a0d02973de40e541498b26181a09ac60702f104c68b9914d07a6448208dc1f102361e4414d411b8da603cc07741178616150207fc2b300b20b5a071d15522f210046d640c3a26a451c21990fa812f030c0c38096817702ec85d40df836a47cc13640c59ebe10cc7b440c382b603140618f4481af012402681c481a33de4166402980523d62062c43307a63d5a061c14f02b5025e04b8152814b031405280c30802367a062d16b226a105c6c640c387de029205fd0fb07de446a05ec3d3086641c204ec09d0c0d00de03785351fc100be05e80bf006e034401740bf817a00dc05f8d771b0a0fbc6cd40bf817e0ec42009142817f458c20b912c817b00dc05e80bf01fe08148ca84172299017e0fb89710a22141402f862c817f02fc01b80c3040a037a05fc6af017e02f44c3819903523bda05fc227071502f601b80bd0186031428280bf01fe0e6466a80c9049a091c6a582bd1a4e09cc0ed80a2818b00dc05e80ff12de030a05fc037017a03fc0618227011a33e205ec2051b49017e026815123924a0a01bc037017e110c06b80c5017a017a062c0bf006e04c409a40bf8dae0cfc01b80bf018a36141898d9103f63692062c037017e111c21b915903f645ca05fc21108fe0ad204fc1ed044e22b201bc0bf01c600dc113819f0666012404f9305022d027e11380c5066500de05f80370a52027c0c18203054225bc8bd81072aae464204fc037032a02fc03e9116806f046c0719101013e02fc88b9333006d046e08d8202823f470c81c411b81c602fc23a811b103625c44b78efd03123d9208dc96f022f075c8b140e3817e359c6cd80d18d5e114c3579319033d02fe05f8d6701a236441d48d8501c63684086c2270305041e11388a712e233ca071c0d1100e3642068c0d10b92041c062c0dd01a102fe05f80e3018a03460688202821314a431640c58762172408380c5045d041e4b8830481c702fc1d883b722b2089c4b881991ded03762e0831681a3067c18b804926fe19e433a879f0b2d031610282b2817f1ba406283b12202081489040bd83ee3aa429493c8806f3d340c78d668067010c718401188ba00cc75d8ebf07ca00dc008926b1d7900ce22e824f046a09041258ead1dda3acc76583e5012e1b4477a930d0086494c77f8f791d361a9c19b8f15113e487491c81f9006609c46db82cd29f1026620783df07de3b5c7758ebb261a092c77888091d8d025e04b83ef0866) (ReplayFast.packedGroup 6 0xec0f6801d1042139401083171f1e170c07f87df000500e6162800715d600e41c3401d807610ac00e870e8077001c0f68243058e0adca498afe80732794192850c806f0ecc0474035880602c2019c053000500460338010805709ac2384023800e01bc8f9401f855a3c8a00ec58b062d005e11f802a802b540c40c812904b1003e0108227062e003c1b18d8b09ca07b42e28dcd10fe181c6c4801526661fec6c1401582aa1394113853f05ae01c4159818524121a1452b8791044a46da007c007044e344400f80171b16003c6b885b305f62082007c2271a22007c00b8d8b0046181c258826d09ca0d0c25d8d8308da0c5c0f6800f0b2e492c184400f800e007400780150065008e0038227053e06cc6c040178042001c1138317003e008c370919d002e003c00e87c309ca1d6c0c1834300671c9c01280ce8047056c16b401f844e0c5c27281ed0b56526401985cd0b8614f429f8d7101e2048c14f86af06aa008c1b0819f1426007c1108d34806713940f680331f1e0082019c2c3044e362c18b859109ca07b4a4c8d110a7a14fc6b887a7120a257c0f78d3500e61b7c019801f24ce0772019c4e5044e0d0c0b381bb01dd00c6003815f03be05fa015d40f2862471a014c007160e2b2c4ea8afe804f001c1c28ad105b62bfa00fc04907d9006e1358058801308fc1358435283a01541278008803308743e640158b2a0c5a003c0f3000d004e3688067042900463688088800f0324003817900260064008808503f6006c0de814901660c5c005801f0bd2021c00a87e6803f006400d801302f200440fd80b3011628f200dc019002205e40fd8013019203a427580370a81006600980070192051c0bc801903da02ca00cc0190192007c0bc40198026001c064814702f211fc0fd80c9002605e4999802a802b07c40e185a680270064009807701921662009c0130192062462f8167011605e400881fb0b0e022c0bc80c9000e0054073809b028900660648019002606240b3801b0256022c0b0853e80370064064801302ce00440c4801b035e002a00dc0c9002600640b3800702f200440a281fb011606243d78539002a52643168097063e4a0a00cc01901921e442cc4019802203240888013803203240094019813a05e2008c0c90446024409a80010032006c22180c9004e0f4c0618011047a40aa008c0010b96022c00c802700360f4c22180c9018609247e983c322aa00a43b5800720ea040c01891510f1204c427882df002239d2018c3d3000209247e9844304a21844018834f1dd100a600383d320ea110c06480c3000203bc12880770d7e1b64018808b22a240ac30882a506ce084c0a18ee88037009c00080190052006c05f40298036000400c802700520044003810321f641ac73580610066157c48d925b026a16ac2e584690d9a449a019c76b0eee01dc89240298002009c00c84ed269a43ec30385ab0b96449c1288031047a40841b38a12804f0324013801b2211009e0648001003244d41ef916b004e032400083c3011606743088ef28033172409a401181920004303830b0b8a07d400c843307a6451c008819d0116184477440198192000452a8607061606dc7e685c503ea00640ce808b0c223b7a00cd0fb07de00a488d4011888601fc269825100610006019802b18be004400c8001006a092c0a68195007214bc0378139030e3c0c7618f0b1b7a1dd408e83868073061c05e8ee8806b00cc0158c5f002200640008035007e26e40c88038806b00d40004033803200040198251006b064417940338032317c01f814a806342ec1e990ae8057317c00c80110002061c0c8803104a200cc037937b005500ce04b817703ea05f2018ced3215e43249bd83d300de02ea015cedf1de610cc781402984a242ba013c2512191004600c801100370aa47e640118052006400d8043096a024c7bc806d0022092c128802b004e054c4b8402b8032010c25a86b90056115a013c0271fa63ba48158e7522a6451c0189074804f009c1f78e831de640d48bb8175210600c608f92da804f466474990411fee3c0c84990390da2486a008c0190086024c03684b50052006c000802714ca471412a82d1006200cc008818b21b900ce00c800107de02640c590c8806342ec8a98809228d009e01389708057034400c4027804e0062014c0190cd6009e02184b501a1006e00c8043044e115200cc0190036009c014801b032a0004019802b00fa046436c80a9031e35fc0188d3c8067006400d81f70dd200ca014c019003607dc0ca80ef005200ce130804a8057063c6cf402980360064013c05f0465006e00c801b0dd202940138d8d086635bc0148971046500a63748028804f1ba422283b12212009c06e8606803700040158d9f00660064303802b1b3e054c6c68019006a35fc4b78d6f0002171c6d6801b00ea07d406682330476091c0b58d3d1a5a0cb40f7803b2879006e0158d9f01de006c3c48116803700ac6cf81531b1a03bc01a8d7f12de35bc01784f1003614ec3ca8115028e011a00dc0190056367c0a98d8d01de00d46bf896f1ade00bc27887b1000e0c3c08b807503ea006a01ac45d12de04da019c6d90dae1b5469e8d7f01c600c61b685b3142500ae0c78000804f25c401340298c0e0374052401980320e44014802b006245ac2168d9e80630edc1d48d8c8057)) (q (ReplayFast.packedGroup 6 0x400783f7027a180417a818d23ea4d044d783b90e6e305401380f700821fd400f8063020a3d040b98c1918822f843e88584801f07c400782650911003e00f802116da2dd45aa81330bee003a000c021056609940128001004610f400f8b6d16ea2d54099800f801e1f4402081f313e9008e19182c90082177c00f800f80422db45ba8b55026619343ee83ad0fa203941dd914a800300040118025008e008400f801d0092003a000c0250566099419180370082008400f80310002524c5ba403786460fc40f884110d1a4f5401b81cf09ca0e4c060873927b100de01b93be809708fc17540138026013a01fc0150155008e025803f0045012e16680fd01be012a009c0130099008e011826c80030b2c0004007800e03ea016c007005901460328000809f0b1407c8000809b0b1415c80008097001c7bc404988760002023c08100010116089800080870b143d580008083001c410403f800e12d201ec007058a509a01dd55f000100e600393f0806b001c10f4033800e4f0a017c553000100a61628c88804f001c069402183a6000200fc1df000100761628b72802f0b14003831480270b94000400d80d201ac0e5400b8002001c16281510c0e0bf4040842b0b4603ec9048d6305a6077c6a3816d062900061888007001a20840f882ff058a001c000800d1042002c1c3932724122bac00e8039159500360038001001620b457f949300522baa005c311000e000401d40058bbe0a9c21e4003800e002c07d802e8003001c1628017003e00041d783870836011c0018b2107fe004c051871903aa00345218aa91042001447540138006106c01880070006004c1958af0802f0b14003838708360b840518033004e075400f80130042005a019c2c5000e0e1c16d801301c1009e1628007070e1fcc013401f800e004c0018af105d20fdc0ab4017800e2be41958ab0801b001c2f683af07b607548df800d1561004e16280070006106c009882107f600041d78387008e005c051878f03aa290c0198aa8802f001c001841b002620840ea80f71551004e00b8007058a0fec1c3801305b6000c3f1800102e6142c2f683af008e113c1ba83bd03d60c6c107891111ca23a413188650f32204c37687b2802f0b1400383870006007c466898903aa005a009c1730fc6004c2858007058a000c00981730fc617b41fd83af070e00d421088e511d223344978865089e0dd412d879910260c6c0d086ed0ec100d6162800700060e1c00f83fb077a0f7422788cd1312005e3cc87cb000e2aa415f8b208027107400382c50fc600042f683fb075e0e1c02380130c321874310862309c60cbc4988939125e23544c480ad089e1e64409813b06361bb400181e90f65004e00382c5070e000401a82e10146007c0b987e30bda0ebc20d804700261dd43bb88131312262c4978913002d00d600382c5070e00040b987e30bda0fec1d780470e2e1c4c3bd881313122334497844f06ea096c0f5831b0da20c840d04013800e0b141c3800105c2028c00f81730fc617b41d7841b008e004c1ba88cf11a6233448989371312204c3bf8017802e13fc30694b2802f001c00080a10216005c1ae4013800e0b141c381730fc617b41fd83af006a113c46988cd126e262412d8013046100d600382c503ce05cc3f185ed075e0e1c1e2831b063200d412d8931125e24ec4c48799102604ec37689071302000c3e94035800e0b143f185ed075e0e1c01a874b0aee1e0201ac007058a00040238387002604fa00fc1730bda0fec1d7870f29a24d843268bbd003e145c30e858f078a0ef40f586eb0dda00d44d182db0eea1dec0d0893d064100ce4758719000b219c004848a8007001c2fb80030146001400bc41905ed00160038005002e082c010c007082207349938171068e0ada00bd209058a001c1a68386800b001c00085f70006028c1d7841b008e07d4115800506560fcc1c6818d00ba011405b843501ee0adc05c87f5002e006c33480fd0d0a253c50083b909c232e47a0833d02e62be200dc1cb23ba01e42a1823f0c0e00ca00bc2c503ea46dc00b81cb23ba01e400d82a70065006e303823f109237349a38448802f07d434285391401000e001800d858a001c0008271005a07d402383870e320b841d7841b027a0fdc8fa860105ea4f0c0508315043e026c38f80150c5a2b642e88a612119000e1628007070e000402381d505c209c41d7841b00062ac41ff815d1486208447288eb236622cc433848d04d611ac00b800d01b6040439e92df1539000e0038265015e05ac4f38002800300040104015800e0b1400d4003858a001c06c93af1d863b4c15d8381078100060038003083600940af8007058a089c2728003083607b401e860700b20b7418b85c51f1e4b3c0a782d700ee000499380eb035a0aec317830d012a2f040e88014807b001c012826b056e000c01e817102e61a34114403d800e009413582b709ca000c0f6803d03aa0d1c55884191fba1a3a01ec00724120094001845104da027c05080cb0e22029c1628007070e0ebc0ea871f1539000e0038003007a00fc02082b70053104434681cf02e204040144041a64e000a01fc225000500f6993808305f6090c30340038622001c001803b960e09a457f403989de3fe200ec43d0071000e0019503081607b427280210b8a400a001c00715d6) (q (ReplayFast.packedGroup 3 0x177c2f6843d02a228f40638473108e00ac2064003803e004c8fa800f07e20bd4000802d006a1804021801d004200140148c7517761c640048002800b004c8fa800f07e20bd4000802d006a07c4019809b0c5a173c1b180150b5600e430080170086001413d803b211a41bc00384d10fbe0044829823900a10086057800e803b4b047bf81f10c0200fc0b280ab23ea0c04a3d8607007a0d4c13c84cd04b9004e0078021003e00745b680af16ea008c020864d29262d7c20893d504be48240e7801304362d12011c01f0002003c057802116d600740178b6d0bee4c9c0258b5f03b2011c1c48325074e02d42558812801f) (ReplayFast.packedGroup 2 0x311001e0fc4009802105ea007418081630006064c0008015040a03f43fa800d008a007c08240018026000421a8021001e0fc417a91f52682000c18081630326001400681f104f626cc3fa88810cd200ec94d887f0a5608fc00d804700160d4400c4005816e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35639 : (runProg 6 (evenMask 217) (s35639,get4 s35639 0) p35639).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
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
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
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
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h60 h64 h76 h79 h80 h84 h103 h106 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s35639 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 Z3060 60),Z7568,(R u1 Z3 1)⟩,⟨(R u84 Z921 84),Z4316,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1564 29),Z5554,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2289 u106 106) u124 124),Z7001,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩⟩,⟨⟨(R u12 Z159 12),Z3384,Z7665,(R u12 Z159 12)⟩,⟨Z1125,(R Z4655 u106 106),Z1125,Z1125⟩,⟨Z1820,Z5739,Z1820,Z1820⟩,⟨(R u113 Z2512 113),Z7150,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z3645,Z7743,(R u103 (R u79 Z346 79) 103)⟩,⟨(R u84 Z1238 84),Z4853,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1949,Z6757,Z1949,Z1949⟩,⟨Z2705,Z7281,Z2705,Z2705⟩⟩,⟨⟨(R u79 Z557 79),Z3842,(R Z7822 u64 64),(R u79 Z557 79)⟩,⟨Z1396,Z5161,Z1396,Z1396⟩,⟨Z2073,Z6856,Z2073,Z2073⟩,⟨(R Z2861 u64 64),Z7497,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 Z3202 126),(R Z7596 u64 64),(R u65 Z30 65)⟩,⟨(R u84 Z970 84),Z4402,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1628 u64 64),Z5599,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2309 45),Z7055,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z247,Z3501,Z7689,Z247⟩,⟨Z1148,Z4756,Z1148,Z1148⟩,⟨Z1836,(R Z5846 u106 106),Z1836,Z1836⟩,⟨(R u49 Z2528 49),Z7202,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z369,Z3696,(R Z7762 u64 64),Z369⟩,⟨(R u93 Z1286 93),(R Z4888 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1972,Z6797,Z1972,Z1972⟩,⟨Z2764,Z7316,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z579 12),Z3883,(R Z7848 u64 64),(R u12 Z579 12)⟩,⟨(R u60 Z1417 60),Z5432,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2157,Z6875,Z2157,Z2157⟩,⟨Z2879,Z7513,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3259 u125 125),(R Z7622 u64 64),(R u65 Z64 65)⟩,⟨(R u84 Z1027 84),Z4491,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5662,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2359 109),Z7097,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z287,Z3555,Z7707,Z287⟩,⟨Z1191,Z4807,Z1191,Z1191⟩,⟨Z1855,Z6681,Z1855,Z1855⟩,⟨(R u49 Z2576 49),Z7235,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3739,(R Z7781 u64 64),(R Z401 u80 80)⟩,⟨Z1330,Z5101,Z1330,Z1330⟩,⟨(R (R u103 Z2027 103) u111 111),Z6819,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2796,Z7351,Z2796,Z2796⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z4023 u106 106),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1473 29),Z5469,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2217,(R Z6931 u64 64),Z2217,Z2217⟩,⟨(R u113 Z2928 113),Z7529,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3318,Z7644,(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),Z4539,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1786 u39 39),Z5708,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2484 u80 80) u111 111),Z7129,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨(R Z323 u39 39),Z3596,Z7724,(R Z323 u39 39)⟩,⟨Z1216,(R Z4831 u106 106),Z1216,Z1216⟩,⟨Z1871,Z6738,Z1871,Z1871⟩,⟨(R u113 Z2615 113),Z7257,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z478,Z3801,(R Z7802 u64 64),Z478⟩,⟨Z1360,Z5128,Z1360,Z1360⟩,⟨(R Z2055 u39 39),Z6840,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u103 Z2827 103),Z7381,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z4146,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u29 Z1506 29),Z5521,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2243,Z6975,Z2243,Z2243⟩,⟨(R u60 Z3007 60),(R Z7545 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u60 Z3067 60),(R Z7577 u64 64),(R u1 Z18 1)⟩,⟨Z927,Z4347,Z927,Z927⟩,⟨(R u93 Z1581 93),(R Z5567 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z7009,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩⟩,⟨⟨(R u84 Z177 84),Z3451,Z7669,(R u84 Z177 84)⟩,⟨Z1134,Z4675,Z1134,Z1134⟩,⟨Z1824,Z5749,Z1824,Z1824⟩,⟨(R u113 Z2516 113),Z7154,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z357,Z3653,(R Z7747 u64 64),Z357⟩,⟨Z1242,(R Z4861 u106 106),Z1242,Z1242⟩,⟨Z1954,(R Z6763 u64 64),Z1954,Z1954⟩,⟨(R u113 Z2719 113),Z7288,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z567 12),Z3858,Z7828,(R u12 Z567 12)⟩,⟨Z1404,Z5178,Z1404,Z1404⟩,⟨Z2082,Z6860,Z2082,Z2082⟩,⟨Z2867,Z7501,Z2867,Z2867⟩⟩⟩,⟨⟨⟨Z35,(R u126 (R Z3208 u125 125) 126),Z7600,Z35⟩,⟨Z988,Z4408,Z988,Z988⟩,⟨Z1654,Z5604,Z1654,Z1654⟩,⟨(R u109 Z2315 109),Z7083,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z267,Z3527,Z7693,Z267⟩,⟨Z1160,(R Z4761 u106 106),Z1160,Z1160⟩,⟨Z1840,Z5989,Z1840,Z1840⟩,⟨(R u49 Z2532 49),Z7207,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u16 Z373 16),Z3712,Z7769,(R u16 Z373 16)⟩,⟨(R u93 Z1299 93),Z4894,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2004 103),Z6802,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u126 Z2771 126),Z7323,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z3978,(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨(R u12 Z1425 12),Z5445,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2162,Z6879,Z2162,Z2162⟩,⟨Z2884,Z7517,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u126 Z3292 126),(R Z7629 u64 64),(R u65 Z68 65)⟩,⟨(R u84 Z1031 84),Z4498,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1735,Z5668,Z1735,Z1735⟩,⟨(R u45 Z2383 45),Z7107,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z291,Z3569,(R Z7711 u64 64),Z291⟩,⟨Z1197,Z4814,Z1197,Z1197⟩,⟨Z1859,Z6719,Z1859,Z1859⟩,⟨(R u49 Z2587 49),Z7241,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3760,Z7788,(R Z405 u80 80)⟩,⟨Z1343,Z5106,Z1343,Z1343⟩,⟨Z2041,Z6823,Z2041,Z2041⟩,⟨(R Z2811 u39 39),Z7355,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4032,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1484 93),Z5480,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2224,Z6949,Z2224,Z2224⟩,⟨(R Z2942 u125 125),Z7533,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3337,Z7649,(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),Z4555,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1791 u39 39),Z5713,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2491 49),Z7134,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3616,(R Z7729 u64 64),(R u103 Z330 103)⟩,⟨(R Z1223 u20 20),Z4837,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6743,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2628,(R Z7264 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3818,Z7806,(R (R Z507 u76 76) u106 106)⟩,⟨Z1374,Z5138,Z1374,Z1374⟩,⟨(R u103 Z2059 103),Z6844,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2835,(R Z7387 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4163 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1529 93),Z5528,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u12 Z2249 12),Z6982,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3038,Z7549,Z3038,Z3038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u60 Z3075 60) u64 64),(R Z7587 u64 64),(R u65 Z22 65)⟩,⟨(R Z957 u20 20),Z4355,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5573,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2299 45),Z7016,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u84 Z186 84),Z3458,Z7676,(R u84 Z186 84)⟩,⟨Z1139,Z4696,Z1139,Z1139⟩,⟨Z1828,Z5782,Z1828,Z1828⟩,⟨(R u113 Z2520 113),Z7161,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3660,Z7751,(R u16 Z361 16)⟩,⟨(R u84 Z1246 84),Z4867,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z1963,Z6771,Z1963,Z1963⟩,⟨Z2734,Z7307,Z2734,Z2734⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z3863,Z7834,(R u16 (R u12 Z571 12) 16)⟩,⟨Z1408,Z5189,Z1408,Z1408⟩,⟨(R u109 Z2121 109),Z6864,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2871,Z7505,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3233 u64 64),Z7607,(R u1 Z39 1)⟩,⟨(R u84 Z1019 84),Z4431,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1658 u80 80),Z5643,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u45 Z2330 45),Z7087,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z275,Z3533,Z7697,Z275⟩,⟨Z1170,Z4767,Z1170,Z1170⟩,⟨Z1846,Z6179,Z1846,Z1846⟩,⟨(R u113 Z2552 113),Z7213,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z385,Z3718,Z7773,Z385⟩,⟨Z1310,Z5089,Z1310,Z1310⟩,⟨(R u103 Z2010 103),Z6808,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u126 Z2775 126),Z7335,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3994,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1440,Z5450,Z1440,Z1440⟩,⟨Z2199,Z6903,Z2199,Z2199⟩,⟨Z2890,(R Z7521 u64 64),Z2890,Z2890⟩⟩⟩,⟨⟨⟨Z87,Z3299,Z7636,Z87⟩,⟨(R u84 Z1035 84),(R Z4526 u106 106),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1751,Z5676,Z1751,Z1751⟩,⟨(R u16 Z2453 16),Z7116,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z295,Z3575,Z7716,Z295⟩,⟨Z1201,(R Z4819 u106 106),Z1201,Z1201⟩,⟨Z1863,Z6723,Z1863,Z1863⟩,⟨(R u49 Z2591 49),Z7246,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3765,(R Z7793 u64 64),(R u65 Z441 65)⟩,⟨Z1349,Z5111,Z1349,Z1349⟩,⟨Z2045,Z6829,Z2045,Z2045⟩,⟨(R u103 Z2816 103),Z7360,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4046,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u93 Z1490 93),Z5499,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2231,Z6953,Z2231,Z2231⟩,⟨(R u60 Z2962 60),Z7537,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3353,Z7654,(R u65 Z125 65)⟩,⟨Z1095,Z4575,Z1095,Z1095⟩,⟨Z1799,Z5720,Z1799,Z1799⟩,⟨(R u49 Z2501 49),Z7139,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3620,Z7734,(R u79 Z334 79)⟩,⟨(R u84 Z1228 84),(R Z4842 u106 106),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1936,(R Z6747 u64 64),Z1936,Z1936⟩,⟨(R Z2651 u20 20),Z7269,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z512,Z3825,Z7810,Z512⟩,⟨Z1382,Z5143,Z1382,Z1382⟩,⟨(R u103 Z2063 103),Z6848,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2844,(R Z7397 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4172,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5535 u106 106),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u12 Z2255 12),Z6987,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3046 u124 124),Z7553,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u126 Z3195 126),Z7592,(R u65 Z26 65)⟩,⟨Z962,Z4379,Z962,Z962⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5587,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 Z2303 45),Z7029,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3495,(R Z7684 u64 64),(R u65 Z226 65)⟩,⟨Z1144,Z4719,Z1144,Z1144⟩,⟨Z1832,Z5810,Z1832,Z1832⟩,⟨(R u49 Z2524 49),Z7181,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z365,Z3677,Z7757,Z365⟩,⟨(R u29 Z1255 29),Z4875,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1967,Z6793,Z1967,Z1967⟩,⟨Z2750,Z7311,Z2750,Z2750⟩⟩,⟨⟨(R u12 Z575 12),Z3875,(R Z7841 u64 64),(R u12 Z575 12)⟩,⟨Z1412,Z5425,Z1412,Z1412⟩,⟨Z2145,(R Z6868 u64 64),Z2145,Z2145⟩,⟨Z2875,Z7509,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3242,Z7614,(R u1 Z44 1)⟩,⟨(R u84 Z1023 84),Z4470,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5656 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2336 45),Z7092,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z282,Z3545,Z7703,Z282⟩,⟨Z1183,Z4802,Z1183,Z1183⟩,⟨Z1851,Z6525,Z1851,Z1851⟩,⟨(R u113 Z2556 113),Z7229,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z392,Z3724,Z7777,Z392⟩,⟨Z1323,(R Z5095 u106 106),Z1323,Z1323⟩,⟨(R u103 Z2019 103),Z6814,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u126 Z2780 126),Z7343,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z714,Z4006,Z714,Z714⟩,⟨(R (R Z1462 u76 76) u124 124),Z5460,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2212,Z6912,Z2212,Z2212⟩,⟨(R u49 Z2908 49),Z7525,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u126 Z3306 126),Z7640,(R u1 Z91 1)⟩,⟨(R u84 Z1039 84),Z4534,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1762 u106 106),Z5694,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2475,Z7120,Z2475,Z2475⟩⟩,⟨⟨Z299,Z3591,Z7720,Z299⟩,⟨Z1209,Z4825,Z1209,Z1209⟩,⟨Z1867,Z6731,Z1867,Z1867⟩,⟨(R u113 Z2605 113),Z7250,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z459,Z3794,Z7798,Z459⟩,⟨Z1356,(R Z5120 u106 106),Z1356,Z1356⟩,⟨Z2050,Z6833,Z2050,Z2050⟩,⟨Z2820,(R Z7369 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R u16 Z791 16),Z4134,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 Z1501 29),Z5515,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2238 u111 111),Z6963,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7541,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3373,Z7661,(R u65 Z129 65)⟩,⟨Z1114,Z4603,Z1114,Z1114⟩,⟨(R u103 Z1810 103),(R Z5733 u106 106),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2508 113),Z7146,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3639,Z7739,(R u103 Z342 103)⟩,⟨(R u84 Z1232 84),Z4848,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1945,Z6753,Z1945,Z1945⟩,⟨(R u84 Z2673 84),Z7276,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u79 Z551 79),Z3829,(R Z7817 u64 64),(R u79 Z551 79)⟩,⟨Z1389,Z5153,Z1389,Z1389⟩,⟨Z2067,Z6852,Z2067,Z2067⟩,⟨Z2852,Z7492,Z2852,Z2852⟩⟩,⟨⟨(R Z905 u20 20),Z4186,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1553,Z5541,Z1553,Z1553⟩,⟨(R u60 Z2259 60),Z6993,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3050 u124 124),Z7559,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u60 Z3061 60),Z7570,(R u1 Z4 1)⟩,⟨(R u84 Z923 84),Z4326,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1566 29),Z5555,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2290 u76 76) u106 106),Z7002,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩⟩,⟨⟨(R Z164 u20 20),Z3385,(R Z7666 u64 64),(R Z164 u20 20)⟩,⟨Z1128,(R Z4656 u106 106),Z1128,Z1128⟩,⟨Z1821,Z5742,Z1821,Z1821⟩,⟨(R u113 Z2513 113),(R Z7151 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z353,Z3649,Z7744,Z353⟩,⟨(R u84 Z1239 84),Z4854,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1950,Z6758,Z1950,Z1950⟩,⟨(R u113 Z2708 113),(R Z7282 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z558,Z3843,Z7824,Z558⟩,⟨Z1400,Z5164,Z1400,Z1400⟩,⟨Z2074,Z6857,Z2074,Z2074⟩,⟨(R Z2864 u64 64),Z7498,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 (R Z3205 u125 125) 126),Z7597,(R u65 Z31 65)⟩,⟨(R u84 Z971 84),Z4404,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1647,(R Z5601 u106 106),Z1647,Z1647⟩,⟨(R u45 Z2310 45),Z7063,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z261,Z3503,Z7690,Z261⟩,⟨Z1154,Z4757,Z1154,Z1154⟩,⟨Z1837,(R Z5849 u106 106),Z1837,Z1837⟩,⟨(R u49 Z2529 49),Z7203,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3707,Z7764,(R u16 Z370 16)⟩,⟨(R u93 Z1287 93),Z4889,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1973,Z6798,Z1973,Z1973⟩,⟨(R u126 Z2768 126),Z7318,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u12 Z580 12),Z3884,(R Z7852 u64 64),(R u12 Z580 12)⟩,⟨(R u12 Z1419 12),Z5434,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2158,Z6876,Z2158,Z2158⟩,⟨Z2880,Z7514,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3260 u111 111) u125 125),Z7623,(R u65 Z65 65)⟩,⟨(R u84 Z1028 84),Z4494,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1712,(R Z5665 u106 106),Z1712,Z1712⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7099,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z288,Z3563,Z7708,Z288⟩,⟨Z1193,Z4808,Z1193,Z1193⟩,⟨Z1856,Z6683,Z1856,Z1856⟩,⟨(R u49 Z2578 49),(R Z7237 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z402,Z3756,Z7782,Z402⟩,⟨Z1335,Z5103,Z1335,Z1335⟩,⟨(R (R u103 Z2028 103) u111 111),Z6820,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2802,(R Z7352 u64 64),Z2802,Z2802⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4027,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1474 29),Z5472,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2218,Z6946,Z2218,Z2218⟩,⟨(R u113 Z2933 113),(R Z7530 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3328,Z7645,(R u1 Z102 1)⟩,⟨(R u29 Z1057 29),Z4540,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1787 u39 39),(R Z5710 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2485 u80 80) u111 111),Z7130,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z3613,Z7725,(R (R Z324 u15 15) u39 39)⟩,⟨Z1217,Z4832,Z1217,Z1217⟩,⟨(R u45 Z1879 45),Z6739,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2616 113),Z7258,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z491,Z3803,Z7803,Z491⟩,⟨Z1362,Z5129,Z1362,Z1362⟩,⟨Z2056,Z6841,Z2056,Z2056⟩,⟨(R u103 Z2830 103),(R Z7382 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4147,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u29 Z1508 29),(R Z5525 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2244,Z6977,Z2244,Z2244⟩,⟨(R u60 Z3009 60),Z7546,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u60 Z3068 60),Z7578,(R u65 Z19 65)⟩,⟨Z934,Z4350,Z934,Z934⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5568 u106 106),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z7010,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩⟩,⟨⟨(R u84 Z179 84),Z3454,Z7670,(R u84 Z179 84)⟩,⟨Z1135,Z4679,Z1135,Z1135⟩,⟨Z1825,Z5760,Z1825,Z1825⟩,⟨(R u113 Z2517 113),Z7155,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3654,Z7748,(R u16 Z358 16)⟩,⟨Z1243,Z4862,Z1243,Z1243⟩,⟨Z1956,Z6766,Z1956,Z1956⟩,⟨(R u113 Z2720 113),(R Z7289 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z568 12),Z3859,(R Z7829 u64 64),(R u12 Z568 12)⟩,⟨Z1405,Z5179,Z1405,Z1405⟩,⟨Z2083,Z6861,Z2083,Z2083⟩,⟨Z2868,Z7502,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u126 (R Z3209 u125 125) 126),(R Z7604 u64 64),(R u1 Z36 1)⟩,⟨(R u84 Z1016 84),Z4418,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1655 u80 80),Z5607,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2322 109),Z7084,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z268,Z3528,Z7694,Z268⟩,⟨Z1161,Z4762,Z1161,Z1161⟩,⟨Z1841,Z5993,Z1841,Z1841⟩,⟨(R u113 Z2549 113),Z7208,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z380,Z3713,Z7770,Z380⟩,⟨Z1304,Z4897,Z1304,Z1304⟩,⟨(R u103 Z2006 103),Z6803,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2772,(R Z7331 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z3979,(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u60 Z1426 60),(R Z5447 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2189,(R Z6880 u64 64),Z2189,Z2189⟩,⟨Z2886,Z7518,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u126 Z3293 126),Z7633,(R u65 Z69 65)⟩,⟨(R u84 Z1032 84),Z4515,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1736,Z5671,Z1736,Z1736⟩,⟨(R u45 Z2385 45),Z7110,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z292,Z3570,Z7712,Z292⟩,⟨Z1198,Z4815,Z1198,Z1198⟩,⟨Z1860,Z6720,Z1860,Z1860⟩,⟨(R u49 Z2588 49),Z7242,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z406,Z3761,Z7789,Z406⟩,⟨Z1345,(R Z5108 u106 106),Z1345,Z1345⟩,⟨Z2042,Z6824,Z2042,Z2042⟩,⟨(R Z2812 u39 39),Z7356,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4034,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1485 93),(R Z5489 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2225,Z6950,Z2225,Z2225⟩,⟨Z2946,Z7534,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3339,(R Z7651 u64 64),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),(R Z4562 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1796 103),Z5716,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2493 49),(R Z7136 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3617,(R Z7731 u64 64),(R u79 Z331 79)⟩,⟨(R Z1224 u20 20),Z4838,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6744,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u60 Z2633 60),Z7265,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3820,(R Z7807 u64 64),(R (R Z508 u76 76) u106 106)⟩,⟨Z1375,Z5139,Z1375,Z1375⟩,⟨(R u103 Z2060 103),Z6845,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2840,Z7390,Z2840,Z2840⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4167,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5531,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u60 Z2250 60),Z6983,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3042,Z7550,Z3042,Z3042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u60 Z3077 60) u64 64),Z7588,(R u65 Z23 65)⟩,⟨(R Z958 u20 20),Z4356,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1592 93),Z5576,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2300 45),Z7017,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z189 u76 76),Z3488,(R Z7677 u64 64),(R Z189 u76 76)⟩,⟨Z1140,Z4706,Z1140,Z1140⟩,⟨Z1829,Z5803,Z1829,Z1829⟩,⟨(R u113 Z2521 113),(R Z7162 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3672,Z7752,(R u16 Z362 16)⟩,⟨Z1247,(R Z4869 u106 106),Z1247,Z1247⟩,⟨Z1964,Z6772,Z1964,Z1964⟩,⟨Z2737,Z7308,Z2737,Z2737⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z3864,Z7835,(R u16 (R u12 Z572 12) 16)⟩,⟨Z1409,Z5420,Z1409,Z1409⟩,⟨(R u109 Z2122 109),Z6865,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2872,Z7506,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3234 u64 64),Z7608,(R u1 Z41 1)⟩,⟨(R u84 Z1020 84),Z4435,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5649,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2331 45),Z7088,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z276,Z3536,Z7698,Z276⟩,⟨Z1172,Z4799,Z1172,Z1172⟩,⟨Z1847,Z6187,Z1847,Z1847⟩,⟨(R u113 Z2553 113),Z7221,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z386,Z3719,Z7774,Z386⟩,⟨Z1315,Z5090,Z1315,Z1315⟩,⟨(R u103 Z2013 103),Z6809,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u126 Z2777 126),Z7336,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z671,Z3995,Z671,Z671⟩,⟨(R u84 Z1441 84),Z5454,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2209,Z6906,Z2209,Z2209⟩,⟨Z2893,Z7522,Z2893,Z2893⟩⟩⟩,⟨⟨⟨Z88,Z3300,Z7637,Z88⟩,⟨(R u84 Z1036 84),(R Z4527 u106 106),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1759 u106 106),Z5679,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2456 u64 64),(R Z7117 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z296,Z3578,(R Z7717 u64 64),Z296⟩,⟨Z1203,Z4820,Z1203,Z1203⟩,⟨Z1864,Z6724,Z1864,Z1864⟩,⟨(R u113 Z2602 113),(R Z7247 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3767,(R Z7795 u64 64),(R u65 Z446 65)⟩,⟨Z1353,Z5114,Z1353,Z1353⟩,⟨Z2046,Z6830,Z2046,Z2046⟩,⟨Z2817,(R Z7361 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),Z4047,(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u93 Z1493 93),Z5502,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2235,Z6955,Z2235,Z2235⟩,⟨(R Z2971 u62 62),(R Z7538 u64 64),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3357,Z7655,(R u65 Z126 65)⟩,⟨Z1107,Z4587,Z1107,Z1107⟩,⟨Z1800,Z5721,Z1800,Z1800⟩,⟨(R u49 Z2505 49),Z7140,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z3632,Z7735,(R u103 (R u79 Z335 79) 103)⟩,⟨Z1229,Z4843,Z1229,Z1229⟩,⟨Z1937,Z6748,Z1937,Z1937⟩,⟨(R u84 Z2664 84),(R Z7271 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u12 Z522 12),Z3826,(R Z7811 u64 64),(R u12 Z522 12)⟩,⟨Z1383,Z5144,Z1383,Z1383⟩,⟨(R u103 Z2064 103),Z6849,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2846,Z7489,Z2846,Z2846⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4174,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),Z5536,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u60 Z2256 60),Z6988,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3047 u124 124),Z7554,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u126 Z3196 126),Z7593,(R u65 Z27 65)⟩,⟨(R u84 Z967 84),Z4383,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1606,Z5593,Z1606,Z1606⟩,⟨(R u45 Z2305 45),Z7039,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3496,Z7685,(R u65 Z227 65)⟩,⟨Z1145,Z4753,Z1145,Z1145⟩,⟨Z1833,Z5813,Z1833,Z1833⟩,⟨(R u49 Z2525 49),Z7182,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z366,Z3689,(R Z7758 u64 64),Z366⟩,⟨(R u29 Z1267 29),(R Z4883 u106 106),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1968,Z6794,Z1968,Z1968⟩,⟨Z2757,Z7312,Z2757,Z2757⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z3880,(R Z7842 u64 64),(R u16 (R u12 Z576 12) 16)⟩,⟨Z1413,Z5426,Z1413,Z1413⟩,⟨Z2150,Z6869,Z2150,Z2150⟩,⟨Z2876,Z7510,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3246,Z7616,(R u1 Z45 1)⟩,⟨(R u84 Z1024 84),Z4471,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5657,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2338 45),Z7093,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z284,Z3546,(R Z7704 u64 64),Z284⟩,⟨Z1184,Z4803,Z1184,Z1184⟩,⟨Z1852,Z6533,Z1852,Z1852⟩,⟨(R u113 Z2557 113),Z7230,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z395,Z3733,Z7778,Z395⟩,⟨Z1324,Z5096,Z1324,Z1324⟩,⟨(R u103 Z2022 103),Z6815,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2783,Z7344,Z2783,Z2783⟩⟩,⟨⟨Z715,Z4007,Z715,Z715⟩,⟨(R u29 Z1468 29),Z5463,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2213,Z6914,Z2213,Z2213⟩,⟨Z2916,Z7526,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3310,Z7641,(R u1 Z92 1)⟩,⟨(R u84 Z1040 84),Z4535,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1763 u106 106),Z5698,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2478,Z7121,Z2478,Z2478⟩⟩,⟨⟨Z300,Z3593,Z7721,Z300⟩,⟨Z1210,Z4827,Z1210,Z1210⟩,⟨Z1868,Z6734,Z1868,Z1868⟩,⟨(R u113 Z2612 113),Z7251,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3795,Z7799,(R u12 Z471 12)⟩,⟨Z1357,Z5122,Z1357,Z1357⟩,⟨(R Z2051 u39 39),Z6835,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2821 103),Z7371,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 Z792 16),Z4135,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u29 Z1502 29),Z5516,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2240 u111 111),Z6971,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z2999,Z7542,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3375,Z7662,(R u65 Z130 65)⟩,⟨Z1116,Z4607,Z1116,Z1116⟩,⟨Z1815,(R Z5734 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2509 113),Z7147,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3641,(R Z7740 u64 64),(R u79 Z343 79)⟩,⟨(R u84 Z1233 84),Z4849,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1946,Z6754,Z1946,Z1946⟩,⟨(R Z2675 u124 124),(R Z7277 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z554,Z3830,Z7818,Z554⟩,⟨Z1390,Z5156,Z1390,Z1390⟩,⟨Z2070,Z6853,Z2070,Z2070⟩,⟨Z2853,Z7493,Z2853,Z2853⟩⟩,⟨⟨(R Z906 u20 20),Z4187,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1554 29),Z5547,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6994,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3054 60),Z7564,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u60 Z3062 60),Z7571,(R u1 Z8 1)⟩,⟨(R u84 Z924 84),Z4330,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1568 29),Z5558,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z7003,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩⟩,⟨⟨(R u84 Z173 84),Z3427,Z7667,(R u84 Z173 84)⟩,⟨Z1131,(R Z4659 u106 106),Z1131,Z1131⟩,⟨Z1822,Z5743,Z1822,Z1822⟩,⟨(R u113 Z2514 113),Z7152,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z354,Z3651,Z7745,Z354⟩,⟨(R u84 Z1240 84),Z4855,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1951,Z6759,Z1951,Z1951⟩,⟨(R u113 Z2713 113),Z7284,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3847,Z7825,(R Z562 u76 76)⟩,⟨Z1401,(R Z5173 u106 106),Z1401,Z1401⟩,⟨Z2075,Z6858,Z2075,Z2075⟩,⟨(R Z2865 u64 64),Z7499,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 (R Z3206 u125 125) 126),Z7598,(R u65 Z32 65)⟩,⟨Z979,Z4406,Z979,Z979⟩,⟨Z1650,Z5602,Z1650,Z1650⟩,⟨(R u45 Z2312 45),(R Z7067 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z262,Z3505,Z7691,Z262⟩,⟨Z1155,Z4758,Z1155,Z1155⟩,⟨Z1838,Z5856,Z1838,Z1838⟩,⟨(R u49 Z2530 49),Z7204,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3708,(R Z7765 u64 64),(R u16 Z371 16)⟩,⟨(R u93 Z1292 93),Z4890,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1974,Z6799,Z1974,Z1974⟩,⟨(R u126 Z2769 126),(R Z7319 u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u12 Z581 12),Z3885,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u60 Z1420 60),(R Z5436 u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2159,(R Z6877 u64 64),Z2159,Z2159⟩,⟨Z2881,Z7515,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3261 u111 111) u125 125),Z7625,(R u65 Z66 65)⟩,⟨(R u84 Z1029 84),Z4495,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1723,Z5666,Z1723,Z1723⟩,⟨(R u109 Z2364 109),Z7100,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z289,Z3564,Z7709,Z289⟩,⟨Z1195,Z4809,Z1195,Z1195⟩,⟨Z1857,(R Z6697 u64 64),Z1857,Z1857⟩,⟨(R u49 Z2579 49),Z7238,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3758,Z7785,(R Z403 u80 80)⟩,⟨Z1336,Z5104,Z1336,Z1336⟩,⟨(R (R u103 Z2029 103) u111 111),Z6821,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2809,Z7353,Z2809,Z2809⟩⟩,⟨⟨(R Z722 u77 77),Z4030,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1477 29),Z5476,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2219,Z6947,Z2219,Z2219⟩,⟨(R u113 Z2934 113),Z7531,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3333,Z7646,(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),Z4550,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1788 u39 39),Z5711,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2486 u80 80) u111 111),Z7132,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3614,(R Z7726 u64 64),(R (R Z325 u15 15) u39 39)⟩,⟨Z1221,Z4833,Z1221,Z1221⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6740,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2617 113),Z7259,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z502,Z3806,Z7804,Z502⟩,⟨Z1368,Z5133,Z1368,Z1368⟩,⟨(R u103 Z2057 103),Z6842,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2832 103),Z7383,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4151,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),Z5526,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u60 Z2245 60),Z6979,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3018,Z7547,Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u60 Z3072 60),Z7580,(R u65 Z20 65)⟩,⟨Z936,Z4352,Z936,Z936⟩,⟨(R u93 Z1583 93),(R Z5571 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2297 45),Z7011,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z180,Z3455,Z7671,Z180⟩,⟨Z1136,Z4691,Z1136,Z1136⟩,⟨Z1826,(R Z5769 u106 106),Z1826,Z1826⟩,⟨(R u113 Z2518 113),Z7156,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z359,Z3656,Z7749,Z359⟩,⟨(R u84 Z1244 84),Z4863,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1957,Z6769,Z1957,Z1957⟩,⟨(R u113 Z2726 113),(R Z7291 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u12 Z569 12),Z3860,(R Z7831 u64 64),(R u12 Z569 12)⟩,⟨Z1406,Z5183,Z1406,Z1406⟩,⟨(R u45 Z2084 45),(R Z6862 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2869,Z7503,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3211,Z7605,(R u1 Z37 1)⟩,⟨(R u84 Z1017 84),Z4419,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1656 u80 80),(R Z5618 u106 106),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z7085,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩⟩,⟨⟨Z269,Z3530,Z7695,Z269⟩,⟨Z1165,Z4763,Z1165,Z1165⟩,⟨Z1844,Z6001,Z1844,Z1844⟩,⟨(R u113 Z2550 113),Z7209,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z382,Z3715,Z7771,Z382⟩,⟨Z1307,Z4900,Z1307,Z1307⟩,⟨(R u103 Z2007 103),(R Z6805 u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2773,Z7333,Z2773,Z2773⟩⟩,⟨⟨(R u12 Z585 12),Z3980,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5448,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨Z2197,(R Z6883 u64 64),Z2197,Z2197⟩,⟨Z2888,Z7519,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 Z3294 126),Z7634,(R u65 Z70 65)⟩,⟨(R u84 Z1033 84),Z4516,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1737,Z5674,Z1737,Z1737⟩,⟨(R u45 Z2394 45),Z7111,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z293,Z3572,Z7713,Z293⟩,⟨Z1199,Z4816,Z1199,Z1199⟩,⟨Z1861,Z6721,Z1861,Z1861⟩,⟨(R u49 Z2589 49),Z7243,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3762,(R Z7790 u64 64),(R u65 Z434 65)⟩,⟨Z1347,Z5109,Z1347,Z1347⟩,⟨Z2043,Z6826,Z2043,Z2043⟩,⟨(R Z2813 u39 39),Z7357,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4035,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1486 93),(R Z5490 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2229,Z6951,Z2229,Z2229⟩,⟨(R u60 Z2950 60),Z7535,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3351,Z7652,(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),(R Z4563 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1797 103),(R Z5718 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2494 49),Z7137,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z332,Z3618,(R Z7732 u64 64),Z332⟩,⟨(R Z1226 u20 20),Z4839,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z1924,Z6745,Z1924,Z1924⟩,⟨(R u60 Z2639 60),Z7266,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3821,Z7808,(R (R Z509 u76 76) u106 106)⟩,⟨Z1380,(R Z5141 u106 106),Z1380,Z1380⟩,⟨(R u103 Z2061 103),Z6846,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2841,(R Z7391 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4170,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),Z5532,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6984,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3043,(R Z7551 u64 64),Z3043,Z3043⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 (R u29 Z3121 29) 45),Z7589,(R u65 Z24 65)⟩,⟨(R Z959 u20 20),Z4367,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5577,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2301 45),Z7019,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3489,Z7680,(R u1 Z195 1)⟩,⟨Z1142,Z4707,Z1142,Z1142⟩,⟨Z1830,Z5806,Z1830,Z1830⟩,⟨Z2522,Z7165,Z2522,Z2522⟩⟩,⟨⟨Z363,Z3674,(R Z7753 u64 64),Z363⟩,⟨Z1251,Z4870,Z1251,Z1251⟩,⟨Z1965,Z6774,Z1965,Z1965⟩,⟨Z2738,Z7309,Z2738,Z2738⟩⟩,⟨⟨(R u12 Z573 12),Z3866,(R Z7836 u64 64),(R u12 Z573 12)⟩,⟨Z1410,Z5422,Z1410,Z1410⟩,⟨(R u109 Z2128 109),Z6866,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2873,Z7507,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3235 u64 64),(R Z7611 u64 64),(R u1 Z42 1)⟩,⟨(R u84 Z1021 84),Z4452,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5653,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2333 45),Z7089,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z277,Z3539,Z7699,Z277⟩,⟨Z1177,Z4800,Z1177,Z1177⟩,⟨Z1848,Z6189,Z1848,Z1848⟩,⟨(R u113 Z2554 113),Z7227,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z389,Z3721,(R Z7775 u64 64),Z389⟩,⟨Z1321,Z5091,Z1321,Z1321⟩,⟨(R u103 Z2015 103),Z6810,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u126 Z2778 126),Z7338,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u16 Z682 16),Z4002,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u84 Z1444 84),Z5455,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2210,Z6907,Z2210,Z2210⟩,⟨(R u49 Z2895 49),Z7523,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u126 Z3304 126),Z7638,(R u1 Z89 1)⟩,⟨(R u84 Z1037 84),(R Z4528 u106 106),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1760 u106 106),(R Z5689 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2472,Z7118,Z2472,Z2472⟩⟩,⟨⟨Z297,Z3579,Z7718,Z297⟩,⟨Z1204,Z4821,Z1204,Z1204⟩,⟨Z1865,Z6726,Z1865,Z1865⟩,⟨(R u113 Z2603 113),Z7248,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3774,(R Z7796 u64 64),(R u65 Z447 65)⟩,⟨Z1354,Z5116,Z1354,Z1354⟩,⟨Z2047,Z6831,Z2047,Z2047⟩,⟨Z2818,Z7362,Z2818,Z2818⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z4130,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5505,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R Z2236 u111 111),Z6957,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u126 Z2979 126),Z7539,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3359,(R Z7659 u64 64),(R u65 Z127 65)⟩,⟨Z1108,(R Z4595 u106 106),Z1108,Z1108⟩,⟨(R u103 Z1808 103),Z5724,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2506 113),(R Z7144 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3633,Z7736,(R u103 Z336 103)⟩,⟨Z1230,Z4844,Z1230,Z1230⟩,⟨Z1940,Z6750,Z1940,Z1940⟩,⟨(R u84 Z2667 84),Z7272,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z538 u15 15),Z3827,Z7815,(R Z538 u15 15)⟩,⟨Z1384,Z5147,Z1384,Z1384⟩,⟨(R u103 Z2065 103),Z6850,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2847,Z7490,Z2847,Z2847⟩⟩,⟨⟨Z883,Z4175,Z883,Z883⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5537,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u12 Z2257 12),Z6990,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3048 u124 124),Z7555,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u126 Z3198 126),Z7594,(R u65 Z28 65)⟩,⟨(R u84 Z968 84),Z4387,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u16 Z1620 16),Z5594,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u45 Z2306 45),Z7050,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3498,(R Z7687 u64 64),(R u65 Z232 65)⟩,⟨Z1146,Z4754,Z1146,Z1146⟩,⟨Z1834,(R Z5838 u106 106),Z1834,Z1834⟩,⟨(R u49 Z2526 49),Z7183,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3690,Z7760,(R u16 Z367 16)⟩,⟨Z1278,(R Z4884 u106 106),Z1278,Z1278⟩,⟨Z1969,Z6795,Z1969,Z1969⟩,⟨(R u126 Z2762 126),Z7313,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z3881,Z7844,(R u16 (R u12 Z577 12) 16)⟩,⟨Z1414,Z5427,Z1414,Z1414⟩,⟨Z2151,Z6872,Z2151,Z2151⟩,⟨Z2877,(R Z7511 u64 64),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3255,(R Z7617 u64 64),(R u65 Z62 65)⟩,⟨(R u84 Z1025 84),Z4475,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5658,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2357 109),(R Z7094 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z285,Z3547,Z7705,Z285⟩,⟨Z1186,Z4804,Z1186,Z1186⟩,⟨Z1853,Z6541,Z1853,Z1853⟩,⟨(R u113 Z2558 113),Z7231,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z398,Z3735,Z7779,Z398⟩,⟨Z1327,Z5097,Z1327,Z1327⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z6817 u64 64),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2787,Z7345,Z2787,Z2787⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4011,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1469 29),Z5467,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2214,(R Z6916 u64 64),Z2214,Z2214⟩,⟨(R u113 Z2921 113),Z7527,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3315 u124 124),(R Z7642 u64 64),(R u1 Z99 1)⟩,⟨(R u84 Z1041 84),Z4536,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1765,Z5701,Z1765,Z1765⟩,⟨(R Z2482 u111 111),Z7124,(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨(R Z321 u15 15),Z3594,(R Z7722 u64 64),(R Z321 u15 15)⟩,⟨Z1211,Z4828,Z1211,Z1211⟩,⟨Z1869,Z6735,Z1869,Z1869⟩,⟨(R u113 Z2613 113),Z7252,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u12 Z472 12),Z3799,Z7800,(R u12 Z472 12)⟩,⟨Z1358,Z5123,Z1358,Z1358⟩,⟨(R Z2053 u39 39),(R Z6838 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2822,Z7372,Z2822,Z2822⟩⟩,⟨⟨(R u16 Z793 16),Z4142,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1503 29),Z5517,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2241 u111 111),Z6973,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u60 Z3005 60),Z7543,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨Z141,Z3378,Z7663,Z141⟩,⟨Z1119,Z4619,Z1119,Z1119⟩,⟨Z1818,(R Z5737 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2510 113),Z7148,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z3642,Z7741,(R u103 (R u79 Z344 79) 103)⟩,⟨(R u84 Z1234 84),Z4850,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1947,Z6755,Z1947,Z1947⟩,⟨Z2681,Z7278,Z2681,Z2681⟩⟩,⟨⟨(R u79 Z555 79),Z3831,Z7819,(R u79 Z555 79)⟩,⟨Z1394,(R Z5158 u106 106),Z1394,Z1394⟩,⟨Z2071,Z6854,Z2071,Z2071⟩,⟨Z2856,Z7494,Z2856,Z2856⟩⟩,⟨⟨(R Z907 u20 20),Z4314,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1555 29),Z5550,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6998,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u60 Z3055 60),(R Z7566 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u60 Z3066 60),Z7576,(R u1 Z12 1)⟩,⟨Z926,Z4335,Z926,Z926⟩,⟨(R u93 Z1580 93),(R Z5566 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z7004,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩⟩,⟨⟨Z174,Z3434,Z7668,Z174⟩,⟨Z1133,(R Z4671 u106 106),Z1133,Z1133⟩,⟨Z1823,Z5746,Z1823,Z1823⟩,⟨(R u113 Z2515 113),Z7153,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z356,Z3652,Z7746,Z356⟩,⟨Z1241,Z4858,Z1241,Z1241⟩,⟨Z1953,Z6760,Z1953,Z1953⟩,⟨(R u113 Z2714 113),Z7285,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z3854,(R Z7826 u64 64),(R u16 (R u12 Z566 12) 16)⟩,⟨Z1402,(R Z5174 u106 106),Z1402,Z1402⟩,⟨Z2076,Z6859,Z2076,Z2076⟩,⟨(R Z2866 u64 64),(R Z7500 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 (R Z3207 u125 125) 126),Z7599,(R u65 Z34 65)⟩,⟨Z980,Z4407,Z980,Z980⟩,⟨(R Z1653 u80 80),Z5603,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2314 109),Z7082,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z263,Z3506,Z7692,Z263⟩,⟨Z1158,Z4759,Z1158,Z1158⟩,⟨Z1839,Z5865,Z1839,Z1839⟩,⟨(R u49 Z2531 49),Z7206,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z372,Z3710,(R Z7768 u64 64),Z372⟩,⟨(R u93 Z1293 93),Z4893,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1976,Z6801,Z1976,Z1976⟩,⟨Z2770,Z7322,Z2770,Z2770⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z3886,(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5439,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨Z2160,Z6878,Z2160,Z2160⟩,⟨Z2883,Z7516,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3263 u111 111) u125 125),Z7628,(R u65 Z67 65)⟩,⟨(R u84 Z1030 84),Z4496,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1725,Z5667,Z1725,Z1725⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z7106 u64 64),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z290,Z3566,Z7710,Z290⟩,⟨Z1196,Z4812,Z1196,Z1196⟩,⟨Z1858,(R Z6709 u64 64),Z1858,Z1858⟩,⟨(R u49 Z2586 49),Z7240,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3759,(R Z7786 u64 64),(R Z404 u80 80)⟩,⟨Z1337,Z5105,Z1337,Z1337⟩,⟨Z2030,Z6822,Z2030,Z2030⟩,⟨(R Z2810 u39 39),Z7354,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u79 Z767 79),Z4031,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u29 Z1483 29),Z5477,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2223,Z6948,Z2223,Z2223⟩,⟨(R u113 Z2939 113),Z7532,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3335,Z7647,(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),Z4551,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1789,Z5712,Z1789,Z1789⟩,⟨(R u49 Z2490 49),Z7133,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3615,Z7728,(R u79 Z328 79)⟩,⟨(R Z1222 u20 20),Z4834,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u109 Z1906 109),Z6741,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2626,Z7263,Z2626,Z2626⟩⟩,⟨⟨(R Z506 u76 76),Z3811,Z7805,(R Z506 u76 76)⟩,⟨Z1369,Z5134,Z1369,Z1369⟩,⟨(R u103 Z2058 103),Z6843,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2833 103),Z7386,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4155,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),Z5527,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u12 Z2246 12),Z6980,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3037,Z7548,Z3037,Z3037⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u60 Z3073 60) u64 64),Z7581,(R u65 Z21 65)⟩,⟨Z954,Z4354,Z954,Z954⟩,⟨(R u93 Z1590 93),Z5572,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2298 45),Z7013,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3456,(R Z7672 u64 64),(R u84 Z183 84)⟩,⟨Z1137,Z4694,Z1137,Z1137⟩,⟨Z1827,Z5775,Z1827,Z1827⟩,⟨(R u113 Z2519 113),(R Z7157 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z360,Z3658,Z7750,Z360⟩,⟨(R u84 Z1245 84),Z4864,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1961,Z6770,Z1961,Z1961⟩,⟨(R Z2731 u125 125),(R Z7292 u64 64),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z3861,(R Z7832 u64 64),(R u16 (R u12 Z570 12) 16)⟩,⟨Z1407,Z5186,Z1407,Z1407⟩,⟨(R u45 Z2095 45),Z6863,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2870,Z7504,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3232 u64 64),Z7606,(R u1 Z38 1)⟩,⟨(R u84 Z1018 84),Z4427,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1657 u80 80),Z5639,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2329,Z7086,Z2329,Z2329⟩⟩,⟨⟨Z270,Z3531,(R Z7696 u64 64),Z270⟩,⟨Z1167,Z4764,Z1167,Z1167⟩,⟨Z1845,Z6053,Z1845,Z1845⟩,⟨(R u113 Z2551 113),Z7210,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z383,Z3716,Z7772,Z383⟩,⟨Z1309,Z5088,Z1309,Z1309⟩,⟨(R u103 Z2009 103),Z6807,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u126 Z2774 126),Z7334,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u12 Z589 12),Z3990,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5449,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨Z2198,Z6894,Z2198,Z2198⟩,⟨Z2889,Z7520,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3298,Z7635,(R u65 Z71 65)⟩,⟨(R u84 Z1034 84),Z4519,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1750,Z5675,Z1750,Z1750⟩,⟨Z2435,Z7115,Z2435,Z2435⟩⟩,⟨⟨Z294,Z3574,Z7715,Z294⟩,⟨Z1200,Z4817,Z1200,Z1200⟩,⟨Z1862,Z6722,Z1862,Z1862⟩,⟨(R u49 Z2590 49),Z7244,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3763,Z7792,(R u65 Z440 65)⟩,⟨Z1348,Z5110,Z1348,Z1348⟩,⟨Z2044,(R Z6828 u64 64),Z2044,Z2044⟩,⟨Z2815,Z7359,Z2815,Z2815⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4036,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1489 93),Z5494,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2230,Z6952,Z2230,Z2230⟩,⟨(R u60 Z2961 60),Z7536,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3352,Z7653,(R u65 Z118 65)⟩,⟨Z1091,Z4567,Z1091,Z1091⟩,⟨(R u103 Z1798 103),Z5719,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2495 49),Z7138,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3619,Z7733,(R u103 Z333 103)⟩,⟨(R Z1227 u20 20),Z4840,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z1925,Z6746,Z1925,Z1925⟩,⟨(R u60 Z2645 60),Z7268,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3823,Z7809,(R (R Z511 u76 76) u106 106)⟩,⟨Z1381,Z5142,Z1381,Z1381⟩,⟨(R u103 Z2062 103),(R Z6847 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2843,(R Z7394 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4171,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),Z5533,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u60 Z2254 60),Z6985,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3045,Z7552,Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 (R u29 Z3125 29) 45),Z7590,(R u65 Z25 65)⟩,⟨(R Z960 u20 20),Z4378,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1594 93),Z5583,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2302 45),Z7020,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3491,Z7683,(R u65 Z221 65)⟩,⟨Z1143,Z4708,Z1143,Z1143⟩,⟨Z1831,Z5807,Z1831,Z1831⟩,⟨(R u49 Z2523 49),(R Z7169 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3675,Z7754,(R u16 Z364 16)⟩,⟨Z1254,Z4871,Z1254,Z1254⟩,⟨Z1966,(R Z6778 u64 64),Z1966,Z1966⟩,⟨Z2746,Z7310,Z2746,Z2746⟩⟩,⟨⟨(R u12 Z574 12),Z3868,Z7840,(R u12 Z574 12)⟩,⟨Z1411,(R Z5424 u106 106),Z1411,Z1411⟩,⟨(R Z2133 u106 106),Z6867,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2874,Z7508,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3237,Z7612,(R u1 Z43 1)⟩,⟨(R u84 Z1022 84),Z4455,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5654,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2334 45),Z7091,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z281,Z3540,Z7700,Z281⟩,⟨Z1181,Z4801,Z1181,Z1181⟩,⟨Z1849,Z6191,Z1849,Z1849⟩,⟨(R u113 Z2555 113),Z7228,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z391,Z3722,Z7776,Z391⟩,⟨Z1322,Z5092,Z1322,Z1322⟩,⟨(R u103 Z2016 103),Z6811,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2779,(R Z7342 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z696,Z4003,Z696,Z696⟩,⟨(R u84 Z1450 84),Z5459,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2211,Z6911,Z2211,Z2211⟩,⟨(R u49 Z2902 49),Z7524,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u126 Z3305 126),Z7639,(R u1 Z90 1)⟩,⟨(R u84 Z1038 84),Z4531,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1761,Z5693,Z1761,Z1761⟩,⟨Z2473,Z7119,Z2473,Z2473⟩⟩,⟨⟨Z298,Z3589,Z7719,Z298⟩,⟨Z1205,Z4822,Z1205,Z1205⟩,⟨Z1866,Z6728,Z1866,Z1866⟩,⟨(R u113 Z2604 113),Z7249,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3793,Z7797,(R Z455 u77 77)⟩,⟨Z1355,Z5118,Z1355,Z1355⟩,⟨Z2049,Z6832,Z2049,Z2049⟩,⟨(R u103 Z2819 103),Z7364,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4131,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨Z1500,Z5510,Z1500,Z1500⟩,⟨(R Z2237 u111 111),(R Z6958 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u126 Z2990 126),Z7540,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3372,Z7660,(R u65 Z128 65)⟩,⟨Z1111,Z4599,Z1111,Z1111⟩,⟨(R u103 Z1809 103),(R Z5732 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2507 113),Z7145,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z3635,Z7738,(R u103 (R u79 Z341 79) 103)⟩,⟨Z1231,Z4845,Z1231,Z1231⟩,⟨Z1943,Z6751,Z1943,Z1943⟩,⟨(R u84 Z2670 84),Z7273,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u79 Z550 79),Z3828,(R Z7816 u64 64),(R u79 Z550 79)⟩,⟨Z1385,Z5152,Z1385,Z1385⟩,⟨(R u103 Z2066 103),Z6851,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2850,Z7491,Z2850,Z2850⟩⟩,⟨⟨Z901,Z4176,Z901,Z901⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5538,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6992,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R Z3049 u124 124),(R Z7556 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u126 Z3199 126),Z7595,(R u65 Z29 65)⟩,⟨(R u84 Z969 84),Z4399,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u16 Z1623 16),Z5598,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 Z2308 45),Z7054,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R Z244 u77 77),Z3500,Z7688,(R Z244 u77 77)⟩,⟨Z1147,Z4755,Z1147,Z1147⟩,⟨Z1835,(R Z5843 u106 106),Z1835,Z1835⟩,⟨(R u49 Z2527 49),(R Z7187 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3691,Z7761,(R u16 Z368 16)⟩,⟨(R u93 Z1281 93),(R Z4885 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1971,Z6796,Z1971,Z1971⟩,⟨Z2763,Z7314,Z2763,Z2763⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z3882,Z7846,(R u16 (R u12 Z578 12) 16)⟩,⟨(R u12 Z1416 12),Z5430,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2156,(R Z6873 u64 64),Z2156,Z2156⟩,⟨Z2878,Z7512,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3258 u111 111) u125 125),Z7621,(R u65 Z63 65)⟩,⟨(R u84 Z1026 84),Z4479,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5659,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7096,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z286,Z3550,Z7706,Z286⟩,⟨Z1190,(R Z4806 u106 106),Z1190,Z1190⟩,⟨Z1854,Z6573,Z1854,Z1854⟩,⟨Z2575,Z7232,Z2575,Z2575⟩⟩,⟨⟨(R Z400 u80 80),Z3737,Z7780,(R Z400 u80 80)⟩,⟨Z1328,Z5098,Z1328,Z1328⟩,⟨(R (R u103 Z2025 103) u111 111),Z6818,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2791,Z7346,Z2791,Z2791⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4015,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1470 29),Z5468,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2215,Z6922,Z2215,Z2215⟩,⟨(R u113 Z2927 113),Z7528,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3317,Z7643,(R u1 Z100 1)⟩,⟨Z1042,Z4538,Z1042,Z1042⟩,⟨Z1773,Z5704,Z1773,Z1773⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z7127 u64 64),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3595,Z7723,(R (R Z322 u15 15) u39 39)⟩,⟨Z1215,Z4829,Z1215,Z1215⟩,⟨Z1870,Z6737,Z1870,Z1870⟩,⟨(R u113 Z2614 113),(R Z7256 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3800,Z7801,(R u12 Z475 12)⟩,⟨Z1359,Z5127,Z1359,Z1359⟩,⟨(R Z2054 u39 39),Z6839,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u103 Z2823 103),(R Z7376 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z4143,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u29 Z1505 29),Z5520,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2242,Z6974,Z2242,Z2242⟩,⟨(R u60 Z3006 60),Z7544,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3382,Z7664,(R u12 Z150 12)⟩,⟨Z1124,(R Z4651 u106 106),Z1124,Z1124⟩,⟨Z1819,Z5738,Z1819,Z1819⟩,⟨(R u113 Z2511 113),Z7149,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3644,Z7742,(R u103 Z345 103)⟩,⟨Z1237,(R Z4852 u106 106),Z1237,Z1237⟩,⟨Z1948,Z6756,Z1948,Z1948⟩,⟨(R u49 Z2682 49),Z7280,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3833,Z7821,(R u79 Z556 79)⟩,⟨Z1395,Z5160,Z1395,Z1395⟩,⟨Z2072,(R Z6855 u64 64),Z2072,Z2072⟩,⟨Z2859,Z7495,Z2859,Z2859⟩⟩,⟨⟨(R u84 Z920 84),Z4315,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1557 29),Z5553,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2273,Z6999,Z2273,Z2273⟩,⟨(R u60 Z3056 60),Z7567,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35639 ok35639)
