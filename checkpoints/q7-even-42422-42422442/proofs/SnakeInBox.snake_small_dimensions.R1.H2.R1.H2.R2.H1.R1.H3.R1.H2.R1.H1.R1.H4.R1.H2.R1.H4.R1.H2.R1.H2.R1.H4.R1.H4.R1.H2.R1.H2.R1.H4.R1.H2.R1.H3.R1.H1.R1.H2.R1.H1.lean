import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s35283 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 140753058463800) (lf 57349)) (node (lf 88255274378863047984037892) (lf 7822176171160722800656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 8265060171711282511912) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 1130517865209397262) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740205152083120300038) (lf 3228009) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 90068884478223274941366282) (lf 9371900831738748370960) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 9150449847353957941294) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 1107976778201088038) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11745222795) (lf 1335452) (lf 11745222795) (lf 11745222795)) (node (lf 8929043885775664726162) (lf 963875883843240000) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 9298113876334496874550) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975162455) (lf 5239505895649074839560) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10256777044239291965458) (lf 12885450816) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1564861) (lf 7379562407478526738462) (lf 1564861) (lf 1564861)) (node (lf 9298167940976408625308) (lf 136354475212896) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445872513899808129212) (lf 8560226076996030562318) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1204363) (lf 3178809) (lf 130855843250256) (lf 1204363)) (node (lf 8412526040113556504708) (lf 6715398548333900709904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 7379508371979579588652) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577847527) (lf 936833944576983060) (lf 16577847527) (lf 16577847527))) (node (node (lf 1138699) (lf 3162487) (lf 1138699) (lf 1138699)) (node (lf 130303739125901) (lf 864778000343236638) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793800333) (lf 9371900848231422787630) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773452463) (lf 17181139000) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10035389073414974177288) (lf 1134993975838007326) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702859460773) (lf 1135023664799907924) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761367) (lf 112163071557696) (lf 1761367) (lf 1761367)) (node (lf 135805995245751) (lf 1153012773199069192) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7896026205551422750854) (lf 14227767363) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548349) (lf 9371909846634584522782) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1130493675550572552) (lf 1843297) (lf 1843297)) (node (lf 141304224751841) (lf 114359276273686) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 17181884534) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 9297969740255699828752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 9298023798844391161900) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915945) (lf 1130538756467507222) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 95118293049483) (lf 3506557) (lf 95118293049483) (lf 95118293049483)) (node (lf 96218744414351) (lf 1144006674798854184) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663119) (lf 8265006135112823734324) (lf 1663119) (lf 1663119)) (node (lf 68727597867061) (lf 140750642962500) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013723795) (lf 1135001675037114412) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 7084306415907579953182) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827037) (lf 136352327729216) (lf 1827037) (lf 1827037)) (node (lf 1693419988264583272) (lf 7674485122781442850828) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10551960982613777399830) (lf 756690508969213968) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091037) (lf 9297933724652820332584) (lf 16980091037) (lf 16980091037)) (node (lf 843843) (lf 140747891343368) (lf 843843) (lf 843843)) (node (lf 3449251) (lf 114360215797796) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617434119) (lf 3359067) (lf 2617434119) (lf 2617434119)) (node (lf 3825541129) (lf 9150449830861283524624) (lf 3825541129) (lf 3825541129)) (node (lf 128106595131529) (lf 9372080991117006307372) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 140754334023716) (lf 16040943819) (lf 16040943819))) (node (node (lf 7527046286980775231620) (lf 954842291477438480) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362444841) (lf 1135002774078980142) (lf 4362444841) (lf 4362444841)) (node (lf 15101206729) (lf 138550545711156) (lf 15101206729) (lf 15101206729)) (node (lf 136905641074869) (lf 16846274670) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14295474325) (lf 954862082686738484) (lf 14295474325) (lf 14295474325)) (node (lf 35737953558569) (lf 9371720695450234617886) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321749) (lf 123158993305676) (lf 6510321749) (lf 6510321749)) (node (lf 2072827) (lf 936825693676175372) (lf 2072827) (lf 2072827))) (node (node (lf 1843345) (lf 6641539514444890226704) (lf 1843345) (lf 1843345)) (node (lf 12819292335) (lf 7379517376979811090472) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 1044920335097200652) (lf 7315726437) (lf 7315726437)) (node (lf 3195157) (lf 17181229094) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155655) (lf 3309863) (lf 8560226106682844512324) (lf 155655)) (node (lf 125905692598437) (lf 9371702673355143708688) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412128261) (lf 9298113868637915480104) (lf 46734412128261) (lf 46734412128261)) (node (lf 9003074085041038983332) (lf 1130531059349127182) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11342520455) (lf 3178861) (lf 11342520455) (lf 11342520455)) (node (lf 11745452171) (lf 9371954874934276915216) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114897932) (lf 109962840309806) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1067481769849749676) (lf 107762541953080) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11745353871) (lf 774706001822973982) (lf 11745353871) (lf 11745353871)) (node (lf 64324987412501) (lf 1144019868938387520) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726246480931749908) (lf 9298167919530025418806) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 113039213249465437307715638) (lf 7674485120582419595272) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 12282159251) (lf 954875276826345539) (lf 12282159251) (lf 12282159251)) (node (lf 2056381) (lf 8265006123018195828766) (lf 2056381) (lf 2056381)) (node (lf 8523604055) (lf 138555109113976) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544365527102) (lf 1153052356020912142) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 872488965) (lf 3391803) (lf 8707908152260916215888) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 8264925050528321617936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026932878649892996) (lf 9297969755648862617644) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16577781927) (lf 1098963531162615828) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 3309943) (lf 11476770955) (lf 11476770955)) (node (lf 846771849111306380) (lf 10604478494) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707800064226900869260) (lf 138550143057966) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986913395) (lf 13154607172) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731956873) (lf 11275624488) (lf 9731956873) (lf 9731956873)) (node (lf 1098981675319574676) (lf 1135024764311535702) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12618104422856248672278) (lf 116561118134336) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 135805189939383) (lf 1062924286098341896) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10067542152) (lf 1135024762163740739) (lf 10067542152) (lf 10067542152)) (node (lf 4094074925) (lf 136350046027806) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348688) (lf 137997836550152) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1157564759124410560) (lf 1153052356557783062) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 1153055660864077932) (lf 11074117765)) (node (lf 22542605918217) (lf 7527091316375616405520) (lf 22542605918217) (lf 22542605918217)) (node (lf 1477237857751474244) (lf 116559775957036) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 136904835670185) (lf 137999715598372) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 112709673787525) (lf 3408255) (lf 112709673787525) (lf 112709673787525)) (node (lf 855780147877691534) (lf 918828892453175340) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1958031) (lf 9150485879449511854132) (lf 1958031) (lf 1958031)) (node (lf 112434528969722038816768052) (lf 1130531063778312272) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1220629) (lf 864786790262095907) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 9150341752166807830558) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810587) (lf 9372081002112122585152) (lf 1810587) (lf 1810587)) (node (lf 141303956300021) (lf 8707529812508821061644) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 8191210140077751713934) (lf 819740903752515600) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 7379481348182792060968) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 698140415009931276) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 1153051257985663012) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134610055) (lf 3375457) (lf 10134610055) (lf 10134610055)) (node (lf 92919941079177) (lf 9298059812248247402512) (lf 92919941079177) (lf 92919941079177)) (node (lf 7181279307) (lf 7822230230848925761582) (lf 7181279307) (lf 7181279307)) (node (lf 68726792478765) (lf 1130511269750145062) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 17043571204103) (lf 9664225296) (lf 17043571204103) (lf 17043571204103)) (node (lf 11215908652483279650832) (lf 12080873524) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1008921229187940496) (lf 7896071254737473241142) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 134705544077493) (lf 16846340214) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 99516339626117) (lf 918834390481076278) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524816023605) (lf 95668115193886) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389369941) (lf 9372062994310682837068) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 114358605185036) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 7822131135164449013776) (lf 319523) (lf 319523)) (node (lf 17114325167) (lf 7822284270745919422504) (lf 17114325167) (lf 17114325167)) (node (lf 7852630117) (lf 1071941932861472780) (lf 7852630117) (lf 7852630117)) (node (lf 3293463) (lf 1153055656166457382) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 129755526299716) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 7084324422609508073488) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 138549740404776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 1130537656418992142) (lf 7047274535) (lf 7047274535))) (node (node (lf 110510650499205) (lf 3162479) (lf 110510650499205) (lf 110510650499205)) (node (lf 7315234859) (lf 9298275985030361579536) (lf 7315234859) (lf 7315234859)) (node (lf 112713566560397) (lf 7822338317239982850094) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 1269816) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 918823944785068062) (lf 1140973581) (lf 1140973581)) (node (lf 64325524299797) (lf 1144024266984898632) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510330671253) (lf 139650191573046) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204444672231) (lf 90169080578056) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14429708439) (lf 13690830883) (lf 14429708439) (lf 14429708439)) (node (lf 2056383) (lf 9371810767442782191646) (lf 2056383) (lf 2056383)) (node (lf 1843423) (lf 698134917183275016) (lf 1843423) (lf 1843423)) (node (lf 9445881521099733975230) (lf 114359142055956) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 129757942218856) (lf 1409392645)) (node (lf 127005338443943) (lf 9371729694952907980816) (lf 127005338443943) (lf 127005338443943)) (node (lf 1892553) (lf 100067101294636) (lf 1892553) (lf 1892553)) (node (lf 57731139051561) (lf 747682760361295894) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 774711505353801768) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712331) (lf 7379517383576880857140) (lf 1712331) (lf 1712331)) (node (lf 16577880275) (lf 1130531062973005892) (lf 16577880275) (lf 16577880275))) (node (node (lf 114908697043081) (lf 810742501865848876) (lf 114908697043081) (lf 114908697043081)) (node (lf 1499191) (lf 17046929534) (lf 1499191) (lf 1499191)) (node (lf 16577650839) (lf 117660629778496) (lf 16577650839) (lf 16577650839)) (node (lf 9150697582724241866934) (lf 114358336749576) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269907) (lf 1144037459110920259) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 6641602578033813061672) (lf 12953559213) (lf 12953559213)) (node (lf 15101305041) (lf 1130517864806744072) (lf 15101305041) (lf 15101305041)) (node (lf 1157563659344150720) (lf 8707610890496253411364) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 13221798021) (lf 3342673) (lf 13221798021) (lf 13221798021)) (node (lf 31338833174537) (lf 9150404794865009737744) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027399365) (lf 117659287601196) (lf 14027399365) (lf 14027399365)) (node (lf 9150634525732254580904) (lf 1044925283906158628) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 95118293049477) (lf 89620667826192) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 1135001674567352364) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535388905489) (lf 7896125296833490157620) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104664576213) (lf 1130537660848177232) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10537312403) (lf 11678277678) (lf 10537312403) (lf 10537312403)) (node (lf 1107989974220161190) (lf 6641602572536254922782) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826971) (lf 139651399532616) (lf 1826971) (lf 1826971)) (node (lf 1153058410315284712) (lf 1153003977374351372) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1302673) (lf 1008892088102420496) (lf 1302673) (lf 1302673)) (node (lf 8523341879) (lf 9150368779262130241576) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 1130494775330652172) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 1044926379994841126) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1237127) (lf 3490145) (lf 1237127) (lf 1237127)) (node (lf 92919873962120) (lf 112159850332176) (lf 92919873962120) (lf 92919873962120)) (node (lf 15772262603) (lf 7379517380278345973806) (lf 15772262603) (lf 15772262603)) (node (lf 13429788191944845590572) (lf 16845684774) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9961448974183116652550) (lf 1143993478645571600) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3691421747) (lf 954863187030343734) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 9298023804341949300790) (lf 14430150867) (lf 14430150867)) (node (lf 9150688575524852891828) (lf 1071984265065775208) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7822230220957683957892) (lf 1135007169977540662) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11511308769138242388008) (lf 7084360459103108497438) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 16980386013) (lf 138552693194836) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675216444) (lf 17181016076) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1368227) (lf 9297870661063897497616) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 9371810772940340330536) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564517) (lf 738675560569667598) (lf 7852564517) (lf 7852564517)) (node (lf 3440927) (lf 13959299128) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3195187) (lf 1153052359644790852) (lf 1335429)) (node (lf 6641602578041397330052) (lf 9150359758868735950864) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377215173) (lf 95669054717996) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927463) (lf 1130493676355878932) (lf 16040927463) (lf 16040927463))) (node (node (lf 11342585993) (lf 3309935) (lf 11342585993) (lf 11342585993)) (node (lf 7315234829) (lf 774706007795662878) (lf 7315234829) (lf 7315234829)) (node (lf 130306960662733) (lf 9371864819434403758126) (lf 130306960662733) (lf 130306960662733)) (node (lf 17114718443) (lf 138004547862584) (lf 17114718443) (lf 17114718443))) (node (node (lf 1140957193) (lf 1008893184392585246) (lf 1140957193) (lf 1140957193)) (node (lf 99517816152213) (lf 1135019266753396812) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364884) (lf 9298059838636526469184) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775440055) (lf 7674593206973476683784) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 118208171532435) (lf 1135019264605519939) (lf 118208171532435) (lf 118208171532435)) (node (lf 1400987) (lf 9298077834343338311710) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 698139315229851656) (lf 14967038111) (lf 14967038111)) (node (lf 141304359002337) (lf 8707601875600417259542) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 17181802604) (lf 4630683653)) (node (lf 127005875364007) (lf 7822230214356251344912) (lf 127005875364007) (lf 127005875364007)) (node (lf 1761415) (lf 7822284272944942678060) (lf 1761415) (lf 1761415)) (node (lf 108807751456828358694338600) (lf 16845553686) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9887652990688889487364) (lf 3391869) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3154436111) (lf 954855490448949288) (lf 3154436111) (lf 3154436111)) (node (lf 1958097) (lf 9297978767246163886132) (lf 1958097) (lf 1958097)) (node (lf 2007157) (lf 1098986071620747332) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 1008900885470511148) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508503) (lf 6346436652957855711262) (lf 65424767508503) (lf 65424767508503)) (node (lf 761931) (lf 123158187999296) (lf 761931) (lf 761931)) (node (lf 66528440393833) (lf 127552476479496) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1302559) (lf 17046683715) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 7527046293573482151976) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 1130531058946473992) (lf 843877) (lf 843877)) (node (lf 3227907) (lf 1062939679261130788) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1543577607) (lf 3408215) (lf 1543577607) (lf 1543577607)) (node (lf 2751766537) (lf 7527136352371890192400) (lf 2751766537) (lf 2751766537)) (node (lf 14027399305) (lf 138550008840236) (lf 14027399305) (lf 14027399305)) (node (lf 7449960523) (lf 1098968479434702884) (lf 7449960523) (lf 7449960523))) (node (node (lf 6346382602072256233604) (lf 783715955024183312) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154485265) (lf 954858788983832622) (lf 3154485265) (lf 3154485265)) (node (lf 1513262256791060496) (lf 116560312827956) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 139104933028053) (lf 16846225512) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117108525670547) (lf 1144009973803499566) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 7895981169550786134046) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 9298113888429124780108) (lf 2056395) (lf 2056395)) (node (lf 140754200461544) (lf 1153011673955860492) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1286289) (lf 1144000076923781136) (lf 1286289) (lf 1286289)) (node (lf 12953575607) (lf 7084360464600666636328) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 936833944040112140) (lf 1925283) (lf 1925283)) (node (lf 3162383) (lf 114360350015526) (lf 3162383) (lf 3162383)))) (node (node (node (lf 40134926016521) (lf 3228003) (lf 40134926016521) (lf 40134926016521)) (node (lf 127554691580040) (lf 8265096187314162008080) (lf 127554691580040) (lf 127554691580040)) (node (lf 1679437) (lf 7527136368864564609070) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 1071947981182058534) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731956871) (lf 95667980976163) (lf 9731956871) (lf 9731956871)) (node (lf 16308936883) (lf 1144014371380248630) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 7822338321638029361206) (lf 14430134419) (lf 14430134419)) (node (lf 69827109511255) (lf 140754334613612) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47830836371463) (lf 963875879145463872) (lf 47830836371463) (lf 47830836371463)) (node (lf 1007677) (lf 9150395795362336374814) (lf 1007677) (lf 1007677)) (node (lf 14832803997) (lf 123159664394326) (lf 14832803997) (lf 14832803997)) (node (lf 139104664527069) (lf 936826793187803150) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 29140078370853) (lf 6715371526736136437776) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 109962437656616) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 137998239203342) (lf 15638241477) (lf 15638241477)) (node (lf 3178789) (lf 16375513144) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90117) (lf 3211559) (lf 140753863868472) (lf 90117)) (node (lf 88255274414891845003001860) (lf 92368640737296) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 42336097181701) (lf 112161460944936) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443547845) (lf 10403037198) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740205152083120300036) (lf 3260777) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11745468587) (lf 117657408552976) (lf 11745468587) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 9298023799943902789678) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127393965) (lf 1130538757541249062) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938911367) (lf 1278019) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482805) (lf 12886179904) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879364) (lf 117659958689846) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 69826975031351) (lf 7674476113383164837896) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10256777044238822162438) (lf 1135012667535679552) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548467) (lf 7527136360068471586846) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 138553498501216) (lf 6510338135) (lf 6510338135)) (node (lf 9335178535360133824700) (lf 1153035863346249742) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335435) (lf 3211577) (lf 134154378182736) (lf 1335435)) (node (lf 1368103) (lf 7084333429808762830864) (lf 1368103) (lf 1368103)) (node (lf 125908377182341) (lf 7527082324569524437036) (lf 125908377182341) (lf 125908377182341)) (node (lf 1958119) (lf 9933119508) (lf 1958119) (lf 1958119))) (node (node (lf 1006739467) (lf 3211639) (lf 1006739467) (lf 1006739467)) (node (lf 103915460010125) (lf 900806797362266142) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886822541) (lf 117659421818926) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 936856485035114564) (lf 16040911023) (lf 16040911023))) (node (node (lf 79724190736521) (lf 1144001175226966046) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322458773) (lf 1144030864054665300) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003799) (lf 9298077853035035983936) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310323415) (lf 936823494652919816) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1237141) (lf 1135023662652096579) (lf 1237141) (lf 1237141)) (node (lf 4362575925) (lf 123155906297886) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348688) (lf 747682759421771784) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224751809) (lf 8560226081394077073430) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 11074084997) (lf 3457353) (lf 1153055660595642472) (lf 11074084997)) (node (lf 1384489) (lf 9371756716550672252944) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 9371810775139363586092) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899593) (lf 140747891458070) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112710479093899) (lf 3539325) (lf 112710479093899) (lf 112710479093899)) (node (lf 131403384971431) (lf 783720903631814700) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040681615) (lf 105565196386356) (lf 16040681615) (lf 16040681615)) (node (lf 66528305913909) (lf 13959913552) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161207443) (lf 1135001672419401772) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 7379454321087469649950) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810643) (lf 138551351017536) (lf 1810643) (lf 1810643)) (node (lf 1693419988264583224) (lf 78074720927756) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10551960982613777399822) (lf 774704907478728720) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9298023808193998979228) (lf 9371720700947792756776) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 876611) (lf 140754333794312) (lf 876611) (lf 876611)) (node (lf 3457285) (lf 129753378816036) (lf 3457285) (lf 3457285)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 9597689991) (lf 9597689991)) (node (lf 7046897705) (lf 9298023783451228373008) (lf 7046897705) (lf 7046897705)) (node (lf 128107132035209) (lf 7084360467899201519662) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 91269867438118) (lf 16040943787) (lf 16040943787))) (node (node (lf 7527046286980976582788) (lf 963849490866397200) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3020234769) (lf 1144009973333737518) (lf 3020234769) (lf 3020234769)) (node (lf 14027399313) (lf 139650057355316) (lf 14027399313) (lf 14027399313)) (node (lf 139104664461525) (lf 16375832692) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12147925125) (lf 1008905279020490804) (lf 12147925125) (lf 12147925125)) (node (lf 66524816023607) (lf 6641611579735509680158) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321741) (lf 136353133035596) (lf 6510321741) (lf 6510321741)) (node (lf 2089211) (lf 1062926485121597452) (lf 2089211) (lf 2089211))) (node (node (lf 1843393) (lf 6715326490739862650896) (lf 1843393) (lf 1843393)) (node (lf 12819292319) (lf 100066832859176) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 1130531059214909452) (lf 7852597349) (lf 7852597349)) (node (lf 3211543) (lf 1153049059096592422) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548871) (lf 3326247) (lf 8707800059272789360708) (lf 548871)) (node (lf 99517145063557) (lf 6420241635954756255760) (lf 99517145063557) (lf 99517145063557)) (node (lf 55530505150469) (lf 117659019165736) (lf 55530505150469) (lf 55530505150469)) (node (lf 1892455) (lf 1130533258372415502) (lf 1892455) (lf 1892455))) (node (node (lf 13490004103) (lf 3195245) (lf 13490004103) (lf 13490004103)) (node (lf 15772016811) (lf 136349106503696) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082885) (lf 9150485876150976970798) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413930401964) (lf 138001863180344) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 6420178585566483398790) (lf 810734798842003486) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339638464533) (lf 13423050824) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319301) (lf 9371954895824997842998) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204444672243) (lf 78074452492296) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14429642899) (lf 963882481382768716) (lf 14429642899) (lf 14429642899)) (node (lf 1564851) (lf 105563719991326) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 139654620758136) (lf 6376054815) (lf 6376054815)) (node (lf 141304358953199) (lf 1153056754067488782) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 1153049061915164752) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 95667175669776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026937276696404100) (lf 9371756731943835041836) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1892519) (lf 1130537656821645332) (lf 1892519) (lf 1892519))) (node (node (lf 13624254603) (lf 3342711) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763674276) (lf 1116979579476443166) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898132620) (lf 139649654702126) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577896691) (lf 13154345028) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697059465) (lf 1144006675268616232) (lf 114908697059465) (lf 114908697059465)) (node (lf 1098977826827436180) (lf 15033663584) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16577650899) (lf 9150539929242110165056) (lf 16577650899) (lf 16577650899)) (node (lf 9372063017957968363734) (lf 140746615619592) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 253979) (lf 15033720928) (lf 253979) (lf 253979)) (node (lf 8389107765) (lf 138549069316126) (lf 8389107765) (lf 8389107765)) (node (lf 193520556818512) (lf 882790748243132424) (lf 193520556818512) (lf 193520556818512)) (node (lf 9482770506747171569856) (lf 747687701855387684) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 13221601413) (lf 3457357) (lf 1153055660998295662) (lf 13221601413)) (node (lf 3825541159) (lf 7822239221555506102288) (lf 3825541159) (lf 3825541159)) (node (lf 1477224663142137864) (lf 9150539918246993887276) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1117020816129425608) (lf 882795697320525860) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 95118293082253) (lf 3441023) (lf 95118293082253) (lf 95118293082253)) (node (lf 1071961176664260774) (lf 954857689472204844) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1071978771065159822) (lf 9298059832039456702516) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 139104933028083) (lf 1071971070926241872) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 46732801122323) (lf 900815587817930787) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802505322663) (lf 9297915704756752678942) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827027) (lf 112163608428616) (lf 1827027) (lf 1827027)) (node (lf 136905775554793) (lf 1153002877862707212) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1302685) (lf 864776900026302480) (lf 1302685) (lf 1302685)) (node (lf 4362592287) (lf 7822203205952626606120) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 738675560435449868) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 1153052357497307172) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402149) (lf 9371846788543219826704) (lf 128104447402149) (lf 128104447402149)) (node (lf 5167996939) (lf 98967723868206) (lf 5167996939) (lf 5167996939)) (node (lf 68726792429645) (lf 936839992360697894) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 25840603766799) (lf 1116971880478695440) (lf 25840603766799) (lf 25840603766799)) (node (lf 1369119578441187344) (lf 1144013271868620852) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 1728595) (lf 8265006136212335362102) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618513108) (lf 2097307) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 117108525670533) (lf 12214255651) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524279119913) (lf 9297942726354516951070) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389369933) (lf 9372081008709192351820) (lf 8389369933) (lf 8389369933)) (node (lf 68727329366077) (lf 8560226075896518934540) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 352291) (lf 8264852992934283558928) (lf 352291) (lf 352291)) (node (lf 17114325151) (lf 105564391079976) (lf 17114325151) (lf 17114325151)) (node (lf 7315693637) (lf 140747891376140) (lf 7315693637) (lf 7315693637)) (node (lf 3326231) (lf 936856480001851448) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 17181474884) (lf 1106053)) (node (lf 125906229502117) (lf 7527046280379342618640) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 139649252048936) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986864231) (lf 140747891392526) (lf 7986864231) (lf 7986864231))) (node (node (lf 11342520453) (lf 3211631) (lf 11342520453) (lf 11342520453)) (node (lf 59926403964965) (lf 9372062961325334003728) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510062301381) (lf 112161863598126) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826438324271) (lf 2056248) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1140973577) (lf 918821190502998046) (lf 1140973577) (lf 1140973577)) (node (lf 64324987297813) (lf 954875281658249292) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 8265042170506912530496) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204444672215) (lf 8707601867903835865096) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12282159239) (lf 13691543628) (lf 12282159239) (lf 12282159239)) (node (lf 1466539) (lf 109961766567966) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 1130480481410842632) (lf 17114603743) (lf 17114603743)) (node (lf 9445881521099197104318) (lf 8560226080294565445652) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 134155988795496) (lf 2483134469)) (node (lf 100616656707719) (lf 6715425569931664982032) (lf 100616656707719) (lf 100616656707719)) (node (lf 1646727) (lf 9150404810258172526636) (lf 1646727) (lf 1646727)) (node (lf 66527500509225) (lf 882790749182656534) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 24740152582149) (lf 3187075) (lf 24740152582149) (lf 24740152582149)) (node (lf 1062952877763625100) (lf 783718704608559144) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040730827) (lf 7822239241346715402292) (lf 16040730827) (lf 16040730827)) (node (lf 16577880243) (lf 1130533261996294212) (lf 16577880243) (lf 16577880243))) (node (node (lf 14026940557) (lf 819749701120606252) (lf 14026940557) (lf 14026940557)) (node (lf 31339772796951) (lf 1135043456009207928) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568553951382) (lf 9150548936441364922432) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372063017957162926262) (lf 8560226073697495678984) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1269899) (lf 16643981379) (lf 1269899) (lf 1269899)) (node (lf 12953559197) (lf 6715389554328785485864) (lf 12953559197) (lf 12953559197)) (node (lf 17248821469) (lf 10402988040) (lf 17248821469) (lf 17248821469)) (node (lf 3162371) (lf 1153012775078117412) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57728185999399) (lf 9297978747454954586128) (lf 57728185999399) (lf 57728185999399)) (node (lf 15638012101) (lf 123156845821996) (lf 15638012101) (lf 15638012101)) (node (lf 1117020816129196200) (lf 1062939682415673380) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 112710479093893) (lf 711647910458277904) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781505959233624260750) (lf 1144008873822109740) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395921) (lf 112162266251316) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104664576181) (lf 1130538760359821392) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12147925139) (lf 11677491246) (lf 12147925139) (lf 12147925139)) (node (lf 1107989974220161174) (lf 6715389548831227346974) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728715) (lf 7896161338824648720460) (lf 1728715) (lf 1728715)) (node (lf 140754200477940) (lf 6125057699778824273932) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1581215) (lf 10470162448) (lf 1581215) (lf 1581215)) (node (lf 4228243487) (lf 9297942731852075089960) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 85221546852364) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 1062940778772758566) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (node (lf 127554691580068) (lf 9150503874056812068880) (lf 127554691580068) (lf 127554691580068)) (node (lf 13758980235) (lf 100067235512366) (lf 13758980235) (lf 13758980235)) (node (lf 13429720636300764741676) (lf 1044926383417786406) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 96216999387275) (lf 89620802142238) (lf 96216999387275) (lf 96216999387275)) (node (lf 92487031301390908245950482) (lf 12215091254) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309199059) (lf 9371810780636921724982) (lf 16309199059) (lf 16309199059)) (node (lf 9298262528114529304756) (lf 1130534363923857512) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1237015) (lf 1144014369366499382) (lf 1237015) (lf 1237015)) (node (lf 516157) (lf 7379508364282998194206) (lf 516157) (lf 516157)) (node (lf 15101304989) (lf 139652204838996) (lf 15101304989) (lf 15101304989)) (node (lf 14020088513050138345532) (lf 1153055654421626892) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1400995) (lf 9371657637358869921808) (lf 1400995) (lf 1400995)) (node (lf 17248559295) (lf 7527172394363048755240) (lf 17248559295) (lf 17248559295)) (node (lf 6778560549) (lf 747682759824424974) (lf 6778560549) (lf 6778560549)) (node (lf 3473695) (lf 1044949469739221048) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 1153055658179723332) (lf 1138823)) (node (lf 8412526040113757855906) (lf 9297933711458680799248) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117111478853765) (lf 9297942734051098345516) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577798375) (lf 747682760227078164) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490069641) (lf 3342703) (lf 13490069641) (lf 13490069641)) (node (lf 59926403915789) (lf 783713207050420254) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301325) (lf 116559910174766) (lf 121510062301325) (lf 121510062301325)) (node (lf 140203773485231) (lf 138004682096696) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 44531361882121) (lf 10940039198) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573477) (lf 1144026466008154188) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098995421161226388) (lf 9371846814931498893376) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775308983) (lf 91268592222216) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118209782145171) (lf 1144026466477916236) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056363) (lf 116558836432926) (lf 2056363) (lf 2056363)) (node (lf 2089183) (lf 698140414741495816) (lf 2089183) (lf 2089183)) (node (lf 141304359002305) (lf 936831191234314262) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 17181818990) (lf 4630814725)) (node (lf 6715398561535624495238) (lf 8264952072126085890064) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1892487) (lf 7896071249239915102252) (lf 1892487) (lf 1892487)) (node (lf 13282196222757367775272) (lf 1130531059885998102) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 11275567144) (lf 7449468967) (lf 7449468967)) (node (lf 1712271) (lf 7379562419573154644020) (lf 1712271) (lf 1712271)) (node (lf 68727329415253) (lf 1130537660042870852) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3422740499) (lf 1008900880973979692) (lf 3422740499) (lf 3422740499)) (node (lf 65424633258007) (lf 6420223629252828135454) (lf 65424633258007) (lf 65424633258007)) (node (lf 778315) (lf 9150593972437638709312) (lf 778315) (lf 778315)) (node (lf 66528440393785) (lf 17180983304) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 34636696838159) (lf 1135043453861691459) (lf 34636696838159) (lf 34636696838159)) (node (lf 16980091061) (lf 7822194198753371848744) (lf 16980091061) (lf 16980091061)) (node (lf 827459) (lf 1071941932593037320) (lf 827459) (lf 827459)) (node (lf 3293443) (lf 140748494667812) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 2617319431) (lf 2617319431)) (node (lf 7046766629) (lf 7822284257551779889168) (lf 7046766629) (lf 7046766629)) (node (lf 15638012041) (lf 139649520484396) (lf 15638012041) (lf 15638012041)) (node (lf 16040960235) (lf 1130537657895387172) (lf 16040960235) (lf 16040960235))) (node (node (lf 7526974222789667537028) (lf 810737552788455440) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362461225) (lf 963865988238589998) (lf 4362461225) (lf 4362461225)) (node (lf 14027432137) (lf 117659824472116) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028021) (lf 15838961772) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117110136283283) (lf 1144009971319988270) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558581) (lf 94568603549726) (lf 35737953558581) (lf 35737953558581)) (node (lf 1663131) (lf 9371900864724097204300) (lf 1663131) (lf 1663131)) (node (lf 2056315) (lf 7674593209172499939340) (lf 2056315) (lf 2056315))) (node (node (lf 1581213) (lf 6198817656675055681552) (lf 1581213) (lf 1581213)) (node (lf 12953575599) (lf 7379508369780556333096) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 1130517865075179532) (lf 1990819) (lf 1990819)) (node (lf 3244303) (lf 8560226090190170095654) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740061023700435124228) (lf 3309923) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127554691563656) (lf 116557896908816) (lf 127554691563656) (lf 127554691563656)) (node (lf 59928820162629) (lf 7822284274044454305838) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 1130534359494672422) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745239183) (lf 95668451639342) (lf 11745239183) (lf 11745239183)) (node (lf 12282388627) (lf 900825489059938368) (lf 12282388627) (lf 12282388627)) (node (lf 16309182611) (lf 112162400469046) (lf 16309182611) (lf 16309182611)) (node (lf 69827109511223) (lf 1108016360619688046) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47832447049751) (lf 1008911876090257472) (lf 47832447049751) (lf 47832447049751)) (node (lf 516123) (lf 7084369466302363254814) (lf 516123) (lf 516123)) (node (lf 16980353229) (lf 136353804124246) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131228) (lf 7674728318260832927758) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 29140078338053) (lf 7084306408210998558736) (lf 29140078338053) (lf 29140078338053)) (node (lf 614467) (lf 9298059825442386935848) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 882790748645785614) (lf 15638241445) (lf 15638241445)) (node (lf 3195173) (lf 16509747256) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 548869) (lf 3227943) (lf 140753998102584) (lf 548869)) (node (lf 99517413531813) (lf 9150341744470226436112) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734143692805) (lf 9298077839840896450600) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443547813) (lf 16845488142) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731907719) (lf 3309929) (lf 9731907719) (lf 9731907719)) (node (lf 11611234443) (lf 123154966773776) (lf 11611234443) (lf 11611234443)) (node (lf 100344827885064449117683724) (lf 9371810776238875213870) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413930598604) (lf 140748629696550) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10671480967) (lf 139648916750462) (lf 10671480967) (lf 10671480967)) (node (lf 31339638579221) (lf 1116998271174115392) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544200348022960848916) (lf 123157516910646) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 113039213253971786519593014) (lf 76974940848136) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 10256777044239291965446) (lf 13423108168) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1548459) (lf 7822284265248361283614) (lf 1548459) (lf 1548459)) (node (lf 8523620447) (lf 139653010145376) (lf 8523620447) (lf 8523620447)) (node (lf 2089087) (lf 17181032462) (lf 2089087) (lf 2089087)))) (node (node (node (lf 729663413244969092) (lf 3277113) (lf 135253889826896) (lf 729663413244969092)) (node (lf 88858040197222780681601030) (lf 7379481334988652527632) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026937276964864197) (lf 7822230229749414133804) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16040911015) (lf 16845537300) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033287691) (lf 3252619) (lf 5033287691) (lf 5033287691)) (node (lf 130304812884133) (lf 954849992890810398) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132676) (lf 123156980039726) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718383) (lf 1130517868833275972) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731956877) (lf 774711505823563816) (lf 9731956877) (lf 9731956877)) (node (lf 846776247694688404) (lf 14362574934) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1540295950055694418) (lf 9371864829330008408128) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 140204310323383) (lf 9127264264) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1237129) (lf 1008923970718318659) (lf 1237129) (lf 1237129)) (node (lf 4362575917) (lf 9298167906335885885470) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348688) (lf 1130494775062216712) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224555201) (lf 1153035863883120662) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13221568645) (lf 3244363) (lf 1153056760107286632) (lf 13221568645)) (node (lf 2751782949) (lf 7084369458605781860368) (lf 2751782949) (lf 2751782949)) (node (lf 57729259970569) (lf 7822338316140471222316) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899561) (lf 747687708499165220) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 112711552835723) (lf 3359103) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384971407) (lf 819749700650844204) (lf 131403384971407) (lf 131403384971407)) (node (lf 1958111) (lf 9150449850652492824628) (lf 1958111) (lf 1958111)) (node (lf 68727329300533) (lf 16846028880) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14161436819) (lf 1144008874291871788) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 7822176178857304195102) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810635) (lf 139650862661696) (lf 1810635) (lf 1810635)) (node (lf 1693419988264484920) (lf 1152999579327774732) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 10671546511) (lf 783712106733486096) (lf 10671546511) (lf 10671546511)) (node (lf 1564735) (lf 6641611585233067819048) (lf 1564735) (lf 1564735)) (node (lf 942147) (lf 698136016963354636) (lf 942147) (lf 942147)) (node (lf 3547567) (lf 17181212708) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3440987) (lf 11208302727) (lf 11208302727)) (node (lf 7046766601) (lf 9371810759746200797200) (lf 7046766601) (lf 7046766601)) (node (lf 1044949476249731208) (lf 7379508373079091216430) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9224444023324234301610) (lf 137999849816102) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 1008885487811190800) (lf 1171471) (lf 1171471)) (node (lf 4362444817) (lf 819754098697355316) (lf 4362444817) (lf 4362444817)) (node (lf 15101206673) (lf 7379562420672666271798) (lf 15101206673) (lf 15101206673)) (node (lf 139104664461493) (lf 16846323828) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14295408773) (lf 12080144436) (lf 14295408773) (lf 14295408773)) (node (lf 66524279136297) (lf 7084333437505344225310) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389402717) (lf 138552156323916) (lf 8389402717) (lf 8389402717)) (node (lf 2056435) (lf 7674728317161321299980) (lf 2056435) (lf 2056435))) (node (node (lf 1008911880251736208) (lf 7084261372214724771856) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 17114325175) (lf 9150404808059149271080) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 1062934733606715404) (lf 7047258181) (lf 7047258181)) (node (lf 3227927) (lf 1153051258119880742) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286739) (lf 3195179) (lf 1153035866970128452) (lf 286739)) (node (lf 125906229469349) (lf 6641602564839673528336) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926090784102505085681668) (lf 123156577386536) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449944167) (lf 1071941932995690510) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731907717) (lf 3244397) (lf 9731907717) (lf 9731907717)) (node (lf 8633859947400709554314) (lf 138548129792016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082829) (lf 9298059828740921819182) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298226494919463764140) (lf 114359611818040) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1187857) (lf 819741998096760862) (lf 1187857) (lf 1187857)) (node (lf 64325255864357) (lf 1117002669220626504) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 136351656640566) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775538391) (lf 1152999579059339272) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10671546503) (lf 963882476215304259) (lf 10671546503) (lf 10671546503)) (node (lf 1564843) (lf 9150449838557864919070) (lf 1564843) (lf 1564843)) (node (lf 8523603999) (lf 139654889193596) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099734106334) (lf 936830091722686484) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 9076897076931306881104) (lf 2483101701)) (node (lf 100617059377319) (lf 9150368766067990708240) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026937276964839556) (lf 7084369473998944649260) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1908841) (lf 1107970730417373204) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3424633) (lf 11476787339) (lf 11476787339)) (node (lf 1062944631225090188) (lf 1134993977985957918) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 9372080992216517935150) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662547) (lf 16845930564) (lf 16443662547) (lf 16443662547))) (node (node (lf 14026940559) (lf 1144006672785104936) (lf 14026940559) (lf 14026940559)) (node (lf 9002857884217955877012) (lf 16644276344) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134423) (lf 9298113881832055013440) (lf 14430134423) (lf 14430134423)) (node (lf 9372063017957968363702) (lf 107761266884616) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1286299) (lf 15033172035) (lf 1286299) (lf 1286299)) (node (lf 8389107757) (lf 139648580960286) (lf 8389107757) (lf 8389107757)) (node (lf 193520556802128) (lf 1130511267736879112) (lf 193520556802128) (lf 193520556802128)) (node (lf 1157564759124213952) (lf 91270471270436) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 11074183301) (lf 3211601) (lf 1153056760509939822) (lf 11074183301)) (node (lf 2751782921) (lf 8264961079325340647440) (lf 2751782921) (lf 2751782921)) (node (lf 1477237857751474184) (lf 9298113870836938735660) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 1117020816129425576) (lf 11007123492) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 112710479126669) (lf 3506559) (lf 112710479126669) (lf 112710479126669)) (node (lf 1071952929991475342) (lf 11544002604) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712209) (lf 9371846808334429126708) (lf 1712209) (lf 1712209)) (node (lf 136905641320661) (lf 1130534362313244752) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 46732801122309) (lf 900815593925050414) (lf 46732801122309) (lf 46732801122309)) (node (lf 135801968320663) (lf 9371702681051725103134) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 9298113886230101524552) (lf 1827019) (lf 1827019)) (node (lf 141303956300009) (lf 7674521151578461880332) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10671595665) (lf 900805697045331984) (lf 10671595665) (lf 10671595665)) (node (lf 8523358271) (lf 7895990182247599030312) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 1130493675819008012) (lf 1990885) (lf 1990885)) (node (lf 3227913) (lf 936839987327336486) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1171591) (lf 3440993) (lf 1171591) (lf 1171591)) (node (lf 128104447402121) (lf 7822338300747308433424) (lf 128104447402121) (lf 128104447402121)) (node (lf 12175328511995280900106) (lf 9297969756748374245422) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68726792429613) (lf 1130517866820010022) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 25840603750411) (lf 1134986279256612880) (lf 25840603750411) (lf 25840603750411)) (node (lf 1369129474045837328) (lf 864791194482769974) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 5839167571) (lf 105565330604086) (lf 5839167571) (lf 5839167571)) (node (lf 9298276040563618513076) (lf 2097403) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 117110136348821) (lf 12215148598) (lf 117110136348821) (lf 117110136348821)) (node (lf 66524816023593) (lf 9371729702649489375262) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101305045) (lf 123159530176596) (lf 15101305045) (lf 15101305045)) (node (lf 14020088513050675347548) (lf 1153035863212032012) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 417827) (lf 86871082516496) (lf 417827) (lf 417827)) (node (lf 9371810785588483047582) (lf 9150449844055423057960) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7315693605) (lf 140754333827084) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 13153894456) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 1153049061109858372) (lf 1138821)) (node (lf 125905692565637) (lf 7822194185559232315408) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747322053) (lf 7527055302971760164908) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 140754333843470) (lf 7449927719) (lf 7449927719))) (node (node (lf 13490004101) (lf 3244399) (lf 13490004101) (lf 13490004101)) (node (lf 3020201997) (lf 9372080975723843518480) (lf 3020201997) (lf 3020201997)) (node (lf 130306155323589) (lf 9150503890549486485550) (lf 130306155323589) (lf 130306155323589)) (node (lf 1648386740300103782) (lf 127553751547960) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 44531361898505) (lf 954849988058832926) (lf 44531361898505) (lf 44531361898505)) (node (lf 93089501971846011145191444) (lf 13691486284) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269653364932) (lf 109964048269376) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204444672183) (lf 1153011673687425032) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14429642887) (lf 13690830915) (lf 14429642887) (lf 14429642887)) (node (lf 1466523) (lf 7822338308443889827870) (lf 1466523) (lf 1466523)) (node (lf 1827031) (lf 698136016694919176) (lf 1827031) (lf 1827031)) (node (lf 9408965512754617893054) (lf 1153035863748902932) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 135255500439656) (lf 4630618117)) (node (lf 127005875314855) (lf 7084360451406527102992) (lf 127005875314855) (lf 127005875314855)) (node (lf 14430052487) (lf 9297978762848117375020) (lf 14430052487) (lf 14430052487)) (node (lf 13282196222757368004648) (lf 936833944711200790) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 42332338626565) (lf 3219847) (lf 42332338626565) (lf 42332338626565)) (node (lf 1433647) (lf 819747501627588648) (lf 1433647) (lf 1433647)) (node (lf 14027415695) (lf 8264961099116549947444) (lf 14027415695) (lf 14027415695)) (node (lf 16309182643) (lf 1071964473856475204) (lf 16309182643) (lf 16309182643))) (node (node (lf 14026940553) (lf 954857684640227372) (lf 14026940553) (lf 14026940553)) (node (lf 31339772698647) (lf 1144050655263965304) (lf 31339772698647) (lf 31339772698647)) (node (lf 778333) (lf 9298122889031309770816) (lf 778333) (lf 778333)) (node (lf 9372058511608756486326) (lf 8707800026287440527368) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10537312397) (lf 16912449603) (lf 10537312397) (lf 10537312397)) (node (lf 16980123837) (lf 7084324435803647606824) (lf 16980123837) (lf 16980123837)) (node (lf 17248821457) (lf 16845438984) (lf 17248821457) (lf 17248821457)) (node (lf 3195139) (lf 11006312484) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3424597) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 9371765723749927010320) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490495625) (lf 9371954890327439704108) (lf 13490495625) (lf 13490495625)) (node (lf 1117020815994978472) (lf 1130533259848810532) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 112711552835717) (lf 756694357259911184) (lf 112711552835717) (lf 112711552835717)) (node (lf 3154485289) (lf 819750800162471982) (lf 3154485289) (lf 3154485289)) (node (lf 53331750363153) (lf 9298077846437966217268) (lf 53331750363153) (lf 53331750363153)) (node (lf 134706483601589) (lf 140751448268880) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14295408787) (lf 1135002771930857507) (lf 14295408787) (lf 14295408787)) (node (lf 1107986125593821334) (lf 7084324430306089467934) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056403) (lf 116561923440716) (lf 2056403) (lf 2056403)) (node (lf 136905708437736) (lf 90169349013516) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1843359) (lf 1116978479159509008) (lf 1843359) (lf 1843359)) (node (lf 8523341871) (lf 9371729708147047514152) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 882790748511567884) (lf 1892515) (lf 1892515)) (node (lf 3195149) (lf 140748628885542) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122313) (lf 3539297) (lf 1122313) (lf 1122313)) (node (lf 1044928033423917192) (lf 9298077826646756917264) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1925323) (lf 9297978763947629002798) (lf 1925323) (lf 1925323)) (node (lf 13429788191944845393964) (lf 1130531060959739942) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 9731956875) (lf 92369916756008) (lf 9731956875) (lf 9731956875)) (node (lf 12282405043) (lf 1116992773615976502) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 109963377180726) (lf 14295916691) (lf 14295916691)) (node (lf 9298276040562678857908) (lf 1130534364192292972) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 30238650327059) (lf 918839882200670272) (lf 30238650327059) (lf 30238650327059)) (node (lf 499763) (lf 7527082316872943042590) (lf 499763) (lf 499763)) (node (lf 14832804045) (lf 9298276022413756923988) (lf 14832804045) (lf 14832804045)) (node (lf 141304224719085) (lf 1153003977508569102) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1466531) (lf 6346436645261274316816) (lf 1466531) (lf 1466531)) (node (lf 17248559293) (lf 7822320299542938452008) (lf 17248559293) (lf 17248559293)) (node (lf 15906709733) (lf 1130494775464869902) (lf 15906709733) (lf 15906709733)) (node (lf 3490079) (lf 140751447654456) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 127557308317776) (lf 1204359)) (node (lf 8412490009117514285188) (lf 9371720687753653223440) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377247941) (lf 9371729710346070769708) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908967) (lf 137998641856532) (lf 1908967) (lf 1908967))) (node (node (lf 13490266249) (lf 3482023) (lf 13490266249) (lf 13490266249)) (node (lf 95119232770189) (lf 810734804814692382) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 9150539919346505515054) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943791) (lf 138005084799032) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957261) (lf 10603749406) (lf 5435957261) (lf 5435957261)) (node (lf 134702322573461) (lf 14228357204) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 7822338327135587500096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310421719) (lf 8560036922513145774088) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118209782210711) (lf 963886874261880899) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056347) (lf 9150539910550412492830) (lf 2056347) (lf 2056347)) (node (lf 1826975) (lf 1130485978969063432) (lf 1826975) (lf 1826975)) (node (lf 141304358969569) (lf 10066788374) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 78582687194285503361908741) (lf 3227973) (lf 135256305746036) (lf 78582687194285503361908741)) (node (lf 8486285992611741450374) (lf 98965710602256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 126458200129670) (lf 105564659515436) (lf 126458200129670) (lf 126458200129670)) (node (lf 13282196222757233557544) (lf 1071941933532561430) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 95117487743115) (lf 3441021) (lf 95117487743115) (lf 95117487743115)) (node (lf 7449468943) (lf 1116985077034582056) (lf 7449468943) (lf 7449468943)) (node (lf 16040730767) (lf 7527136372163099492404) (lf 16040730767) (lf 16040730767)) (node (lf 68727329415221) (lf 1107993270875504708) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12013707411) (lf 11544059948) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 6641584558137745408030) (lf 65424633159703) (lf 65424633159703)) (node (lf 680011) (lf 9298167925027583557696) (lf 680011) (lf 680011)) (node (lf 66528440295481) (lf 1153049057083326472) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10551816850382935736334) (lf 1144052852273938499) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12684992669) (lf 94569274638376) (lf 12684992669) (lf 12684992669)) (node (lf 827427) (lf 1130534357481406472) (lf 827427) (lf 827427)) (node (lf 3391749) (lf 107763145932836) (lf 3391749) (lf 3391749)))) (node (node (node (lf 1543626759) (lf 3490135) (lf 1543626759) (lf 1543626759)) (node (lf 31338833158153) (lf 8265006115321614434320) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035269) (lf 9298276000423524368428) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 1107975678689460260) (lf 15906726091) (lf 15906726091))) (node (node (lf 7527046280383705464964) (lf 819744752043212816) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154452497) (lf 11678220334) (lf 3154452497) (lf 3154452497)) (node (lf 15101206733) (lf 123157382692916) (lf 15101206733) (lf 15101206733)) (node (lf 136905641205973) (lf 16846258284) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10537312389) (lf 819754099167117364) (lf 10537312389) (lf 10537312389)) (node (lf 31339772813353) (lf 9150359766565317345310) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956932425629850) (lf 117661435084876) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024123) (lf 8707610877302113878028) (lf 1024123) (lf 1024123))) (node (node (lf 1843357) (lf 6346391609265000529936) (lf 1843357) (lf 1843357)) (node (lf 12953575583) (lf 98967321215016) (lf 12953575583) (lf 12953575583)) (node (lf 1089999768121016482) (lf 10403020812) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3326223) (lf 1153035864956862502) (lf 3326223) (lf 3326223)))) (node (node (node (lf 79791760605864921497911300) (lf 3178857) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 9150539902853831098384) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 7896071250339426730030) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 1098969578946330662) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96217938911371) (lf 100066498150454) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308953267) (lf 918839887569453120) (lf 16308953267) (lf 16308953267)) (node (lf 1089988771796639890) (lf 9371864823832450269238) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 66528440148023) (lf 1130538762373087342) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10256632915856606773254) (lf 12885426211) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1007679) (lf 100066161770526) (lf 1007679) (lf 1007679)) (node (lf 14832738461) (lf 138552827412566) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345131196) (lf 1153029266276384782) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 55528894275589) (lf 7379454313390888255504) (lf 55528894275589) (lf 55528894275589)) (node (lf 680003) (lf 9371846801737359360040) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 1130511268139532302) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 2097208) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90119) (lf 3260711) (lf 114362363281476) (lf 90119)) (node (lf 95119098552453) (lf 9297915697060171284496) (lf 95119098552453) (lf 95119098552453)) (node (lf 55531042086981) (lf 116559507521576) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 1044920335231418382) (lf 15369543845) (lf 15369543845))) (node (node (lf 92918464454791) (lf 3342697) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772000427) (lf 9298167898639304491024) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 7527172397661583638574) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930598572) (lf 140754334040102) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11745222791) (lf 774708756708950046) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864371) (lf 1135012669683630144) (lf 64325255864371) (lf 64325255864371)) (node (lf 12544308438262509879316) (lf 9150593966940080570422) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 113038991888536552793096246) (lf 1152998479547695112) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10671546515) (lf 954875282128011340) (lf 10671546515) (lf 10671546515)) (node (lf 1548443) (lf 7896071241543333707806) (lf 1548443) (lf 1548443)) (node (lf 6510338079) (lf 9372081019704308629600) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544902398014) (lf 1153051256509267982) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1089541) (lf 3359035) (lf 17181573200) (lf 1089541)) (node (lf 88859811120685952419553314) (lf 7527055287578597376016) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 954875284611965060) (lf 98967589650476) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 2023655) (lf 1071941933398343700) (lf 2023655) (lf 2023655))) (node (node (lf 9597722763) (lf 3277175) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 963857192145567774) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 136351119769646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144045712696983726) (lf 13153894427) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 114908697059469) (lf 783718705078321192) (lf 114908697059469) (lf 114908697059469)) (node (lf 1098981675319574692) (lf 1117010365802020950) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1540282755446358038) (lf 8265096213702441074752) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 140204310192311) (lf 1044909887320424456) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1220745) (lf 14362001475) (lf 1220745) (lf 1220745)) (node (lf 8389140541) (lf 9371954882630858309662) (lf 8389140541) (lf 8389140541)) (node (lf 193520556818524) (lf 85221278416904) (lf 193520556818524) (lf 193520556818524)) (node (lf 1157564759124410592) (lf 17181098006) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 10000375941) (lf 3293515) (lf 1153052362329145452) (lf 10000375941)) (node (lf 31338833174565) (lf 7379517363785671557136) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874249) (lf 112161729380396) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474212521) (lf 90170355810340) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95117487743109) (lf 3383707) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384938639) (lf 864785696924631084) (lf 131403384938639) (lf 131403384938639)) (node (lf 1826959) (lf 9298023803242437673012) (lf 1826959) (lf 1826959)) (node (lf 68727329169461) (lf 1044949473161969744) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7748434236364146507923) (lf 1144008871808360492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418967) (lf 92369580261406) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056413) (lf 9298276011418640646208) (lf 2056413) (lf 2056413)) (node (lf 1693419988130267192) (lf 7674512144379207122956) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 14966579351) (lf 810733704497758224) (lf 14966579351) (lf 14966579351)) (node (lf 4362592311) (lf 6715398561528040243240) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 698139315498287116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3383707) (lf 1153049058962374692) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (node (lf 57728185999369) (lf 109960827043856) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 7527082325669036064814) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 882796796832153638) (lf 1941613) (lf 1941613))) (node (node (lf 17043571204107) (lf 10939924496) (lf 17043571204107) (lf 17043571204107)) (node (lf 4362412049) (lf 864790094971142196) (lf 4362412049) (lf 4362412049)) (node (lf 114912724066449) (lf 7822284278442500816950) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664330421) (lf 16510050422) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14295670933) (lf 1135006070465912884) (lf 14295670933) (lf 14295670933)) (node (lf 35737953542185) (lf 7527055295275178770462) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241820749) (lf 139651667968076) (lf 6241820749) (lf 6241820749)) (node (lf 2056427) (lf 107761535320076) (lf 2056427) (lf 2056427))) (node (node (lf 303139) (lf 7526983229984559317008) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 7379562412976084877352) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 1130533258238197772) (lf 7047258149) (lf 7047258149)) (node (lf 3277079) (lf 1153052357631524902) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548883) (lf 3309867) (lf 127556503011396) (lf 548883)) (node (lf 125905424130181) (lf 6715389541134645952528) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926681079912863791333380) (lf 136350717116456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986815079) (lf 1130534357884059662) (lf 7986815079) (lf 7986815079))) (node (node (lf 92918464454789) (lf 3309933) (lf 92918464454789) (lf 92918464454789)) (node (lf 1417261) (lf 139647641436176) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 9371846805035894243374) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413527748780) (lf 138002668585016) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 9346855575561) (lf 864777994370547742) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864341) (lf 1135017067730141256) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206597) (lf 138550679928886) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775538359) (lf 738665109437841416) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12282224791) (lf 1008918473160097859) (lf 12282224791) (lf 12282224791)) (node (lf 1564827) (lf 9298023791147809767454) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 2056219) (lf 15101321431) (lf 15101321431)) (node (lf 9445881521099734106302) (lf 7674728321559367811092) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 1153055658985029712) (lf 4630585349)) (node (lf 96218610196615) (lf 9297942718657935556624) (lf 96218610196615) (lf 96218610196615)) (node (lf 1761481) (lf 7822239236948668891180) (lf 1761481) (lf 1761481)) (node (lf 66527500738633) (lf 738675561106538518) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877763674252) (lf 1144001177240715294) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898083468) (lf 7084369478396991160372) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662515) (lf 1044942876092203076) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731940489) (lf 783720904101576748) (lf 9731940489) (lf 9731940489)) (node (lf 1098981675319459988) (lf 16912711804) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16577716439) (lf 9371900858127027437632) (lf 16577716439) (lf 16577716439)) (node (lf 9372063017957968232630) (lf 1153029265873731592) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1302683) (lf 1135030259721961539) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 6420241649148895789096) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490641) (lf 936833943771676680) (lf 141302345490641) (lf 141302345490641)) (node (lf 1157564758855778496) (lf 8560036937906308562980) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 13221666949) (lf 3244369) (lf 1153056760912593012) (lf 13221666949)) (node (lf 7046766631) (lf 100065222246416) (lf 7046766631) (lf 7046766631)) (node (lf 12101532530700077006856) (lf 9371900847131911159852) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1049465172316979368) (lf 16845668388) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112711552868493) (lf 3539327) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071961176664260750) (lf 1116987276057837612) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750395977) (lf 7822338320538517733428) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905641320629) (lf 1098992668690514000) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1243022085866012676) (lf 900815587818102830) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 855784546461073558) (lf 6420241643651337650206) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056415) (lf 123158724870216) (lf 2056415) (lf 2056415)) (node (lf 141303956283625) (lf 8707538819708075819020) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12953313437) (lf 954848892573876240) (lf 12953313437) (lf 12953313437)) (node (lf 4228309023) (lf 95668786282536) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 747682759690207244) (lf 1876131) (lf 1876131)) (node (lf 3260681) (lf 11140530214) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 11208417415) (lf 11208417415)) (node (lf 128104447385737) (lf 8265060158517142978576) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679563) (lf 7084369475098456277038) (lf 1679563) (lf 1679563)) (node (lf 68726792233005) (lf 11141341222) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81604190059559036492267526) (lf 1144003925214478352) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1466419) (lf 918834390011314230) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 9150449851752004452406) (lf 5704933395) (lf 5704933395)) (node (lf 9298276040563618382004) (lf 1130533264412213352) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 117110136283269) (lf 12214362166) (lf 117110136283269) (lf 117110136283269)) (node (lf 11511308765289750364200) (lf 6715425577628246376478) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 15101305037) (lf 136353669906516) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675347516) (lf 129751768203276) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351843) (lf 9150296708473952649232) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 9298023796645367906344) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 698140415144149006) (lf 7852564549) (lf 7852564549)) (node (lf 3408159) (lf 1044942872669356088) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 1153051260133146692) (lf 1204357)) (node (lf 125906229436549) (lf 94567664025616) (lf 125906229436549) (lf 125906229436549)) (node (lf 112713432342661) (lf 7822203208151649861676) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798631) (lf 738675560972320788) (lf 7986798631) (lf 7986798631))) (node (node (lf 110512261111941) (lf 3285391) (lf 110512261111941) (lf 110512261111941)) (node (lf 7315234853) (lf 756691609286148126) (lf 7315234853) (lf 7315234853)) (node (lf 114912724033677) (lf 9298077843139431333934) (lf 114912724033677) (lf 114912724033677)) (node (lf 1648378493627318318) (lf 138004279394360) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 5435957263) (lf 963857187447791646) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337380) (lf 1117004868243882060) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 990909030104334484) (lf 9150485886046581620800) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775440087) (lf 747672308692598792) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 14429905047) (lf 1117004865827602499) (lf 14429905047) (lf 14429905047)) (node (lf 2056371) (lf 112160789856286) (lf 2056371) (lf 2056371)) (node (lf 17114587351) (lf 1130481580922486792) (lf 17114587351) (lf 17114587351)) (node (lf 141304359002361) (lf 17181081620) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 17181769832) (lf 2483200005)) (node (lf 100617059360903) (lf 7527082309176361648144) (lf 100617059360903) (lf 100617059360903)) (node (lf 1892567) (lf 9371765739143089799212) (lf 1892567) (lf 1892567)) (node (lf 13282128667113555558440) (lf 10403102742) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 42334217707533) (lf 3375485) (lf 42334217707533) (lf 42334217707533)) (node (lf 3154468879) (lf 864783497901375528) (lf 3154468879) (lf 3154468879)) (node (lf 1827025) (lf 100067638165556) (lf 1827025) (lf 1827025)) (node (lf 9224480056519836713138) (lf 1130534361507938372) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 936828446616682632) (lf 963864884029186092) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424767508519) (lf 1144052854287220860) (lf 65424767508519) (lf 65424767508519)) (node (lf 761939) (lf 9371909865326282195008) (lf 761939) (lf 761939)) (node (lf 2039929) (lf 1153035862943596552) (lf 2039929) (lf 2039929))) (node (node (lf 8117414155484147122316) (lf 17046986878) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 7379472340983537303592) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942032) (lf 1044920334828765192) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3219847) (lf 1044925280483213348) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3359063) (lf 1006706695) (lf 1006706695)) (node (lf 3825541157) (lf 7379562399781945344016) (lf 3825541157) (lf 3825541157)) (node (lf 15638077641) (lf 136350985551916) (lf 15638077641) (lf 15638077641)) (node (lf 7449976939) (lf 1071946881670430756) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552966797) (lf 774708755769425936) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362461229) (lf 864786796436258862) (lf 4362461229) (lf 4362461229)) (node (lf 1513254010118275088) (lf 9371864822732938641460) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 139104933028069) (lf 15570526312) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 99516339626131) (lf 1135002771931029550) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974220062870) (lf 7527046288075924013086) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728667) (lf 9150539935839179931724) (lf 1728667) (lf 1728667)) (node (lf 140754200477928) (lf 8707601870102859120652) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 15101075615) (lf 1134992877669023760) (lf 15101075615) (lf 15101075615)) (node (lf 8523341855) (lf 6715425583125804515368) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 1130511268005314572) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 1153029267886997542) (lf 3244301) (lf 3244301)))) (node (node (node (lf 22541129293829) (lf 3195235) (lf 22541129293829) (lf 22541129293829)) (node (lf 1044928033423917192) (lf 9371864802941729341456) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663115) (lf 7379562416274619760686) (lf 1663115) (lf 1663115)) (node (lf 139104127639757) (lf 1130533259983028262) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 96216999387271) (lf 94568940011564) (lf 96216999387271) (lf 96216999387271)) (node (lf 12148170899) (lf 1135007172125491254) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 9150485880549023481910) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 1130537662727225452) (lf 2023543) (lf 2023543))) (node (node (lf 47830836371475) (lf 954868679756505152) (lf 47830836371475) (lf 47830836371475)) (node (lf 499739) (lf 98966650126366) (lf 499739) (lf 499739)) (node (lf 16980353237) (lf 9372081013107238862932) (lf 16980353237) (lf 16980353237)) (node (lf 141304224653533) (lf 1153012773601722382) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1351717) (lf 6641584550441164013584) (lf 1351717) (lf 1351717)) (node (lf 140750441922748) (lf 7896107275837910876200) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443580645) (lf 85221681070094) (lf 16443580645) (lf 16443580645)) (node (lf 3522847) (lf 15570108472) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 129756331606096) (lf 1335431)) (node (lf 8412526037914533249156) (lf 6641611572038928285712) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111747289221) (lf 6715425585324827770924) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 882790749048438804) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379454313395251101828) (lf 3195253) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739125925) (lf 819742004069449758) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 9298113871936450363438) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718439) (lf 138005219033144) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957257) (lf 1116979577060089886) (lf 5435957257) (lf 5435957257)) (node (lf 103915996881045) (lf 1117009266290393172) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653250196) (lf 8265060184905422045248) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310421687) (lf 8707610875103090622472) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118209782145159) (lf 1008922871206674499) (lf 118209782145159) (lf 118209782145159)) (node (lf 9224227824150015983770) (lf 117658348077086) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587295) (lf 738675560167014408) (lf 17114587295) (lf 17114587295)) (node (lf 141304358969537) (lf 7674728322658879438870) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 9463472261) (lf 3293509) (lf 17181868148) (lf 9463472261)) (node (lf 8486322021408760414342) (lf 9150395787665754980368) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646665) (lf 9150449846254446313516) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 1130537656955863062) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112709673787531) (lf 3473789) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026049777679) (lf 1134999475544096808) (lf 61026049777679) (lf 61026049777679)) (node (lf 1958091) (lf 7822284277342989189172) (lf 1958091) (lf 1958091)) (node (lf 68727597867093) (lf 1130538759554515012) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161191059) (lf 1116987273641484332) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 6715371534432717832222) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608356753915930) (lf 9371954901322555981888) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528306077753) (lf 1153051256106614792) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960965571011592206) (lf 711654512695427088) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980091053) (lf 9150359772062875484200) (lf 16980091053) (lf 16980091053)) (node (lf 942183) (lf 1130538755527983112) (lf 942183) (lf 942183)) (node (lf 3416479) (lf 1153029267752779812) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617368583) (lf 3539287) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999397) (lf 105562780467216) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455598217) (lf 9372062976718496792620) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 140748495478820) (lf 15906726059) (lf 15906726059))) (node (node (lf 7527046286980976582794) (lf 918813493921341456) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362461201) (lf 1116988375569465390) (lf 4362461201) (lf 4362461201)) (node (lf 14027432081) (lf 9150593965840568942644) (lf 14027432081) (lf 14027432081)) (node (lf 136905641205941) (lf 15973179502) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12147990677) (lf 918833285130903604) (lf 12147990677) (lf 12147990677)) (node (lf 66524279136309) (lf 9297933719155262193694) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 9150548943038434689100) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 1153012773467504652) (lf 1040507) (lf 1040507))) (node (node (lf 1581201) (lf 6420178585559972954128) (lf 1581201) (lf 1581201)) (node (lf 17114341567) (lf 7084369471799921393704) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 16845471756) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 127554489745446) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9740205152082650513412) (lf 3211625) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3154485291) (lf 9298113855443775946768) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 105564793733166) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590573) (lf 1130537658029604902) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671480971) (lf 1277987) (lf 10671480971) (lf 10671480971)) (node (lf 16308920467) (lf 954868684588482624) (lf 16308920467) (lf 16308920467)) (node (lf 1744981) (lf 116560447045686) (lf 1744981) (lf 1744981)) (node (lf 69826975260759) (lf 140754334629998) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10256777031044682629126) (lf 12886237248) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 94905178124558540946620442) (lf 9150404802561591132190) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353181) (lf 139652339056726) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345000124) (lf 114358739402766) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88253503491431971867082756) (lf 7527028265980833103888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 7822338313941447966760) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 936833944174329870) (lf 15906676933) (lf 15906676933)) (node (lf 3309861) (lf 1062977062656868408) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p35283 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x202c416889a8fd7231c413837e801b195c38388a3115622d441688770fd6171c0068182a38319142ee51938c3a464a8c5c1e9049a462a8dfc5910b6d46f6355872aa37717d404151b983e242728dbd17101e1147e38d83548a37146c2a1851ea36b0e4c1644811902220022dec5bd0b7246ce19a822aa34b012c8d251b188de132a8a0c1e9228146be32b8672a35b06d406d51ab8272060a8d4c5d50049469e2fa804b08a64696251842889231284248855ca32717e48c951a38a5615728d0c5950ab9467e0da804701b5467630f864ca3371c2c2ee434b8d5e0e7a1a2c34506960e7a8ccc4530c9d465e45a88770b8d08fe0f8823e914322cc450519583d2016c8a0c6172281020e32d8688810302040008082a327114c3255191851e1a228c1d1830d09463e35587750dd544be145839e907744bc41d518d917621ac2d2513983d20cd489c8080a3170ae41144887910e202a889c3350e7e0c3c8899172a29f18843c5914f2313175c3535187857608a28c2c6872307175c375512188aa44828c0c04f035145fe2788532a2fb1aac30185dca2f7011c0da914a910f20b44438634a2f3219c3e851778c4e0d5e033843c86ab0d541c58356a22b079c88a51758dd60be4347517383d2201a8b8c8050fb722943ed48078c22018411547e783d204e419a822b03060cbe40388970fcd05be105816f06570cbc1c1832aa13b01cc84e516f8322166429950ed82c215e428c50a987d242a2614c45d0bf2192a37ac3a707460e9461446ef8e2a43b2347c6f50b9a1bba345c68f0b961a2a8b6c6c10d8634b28b5c607044145a6286855ca2cf029c06c51658d561bb28b1c3e1069d45862ed8024a2b7456c80e515f8b92172c353515d905a221a100c1e700660a6c100515ba0461cfc7f8515982da0ca28abc0a70215455605380dca2a71d8c3b087aa8e671aac378472f8e5e174c399515183e209063148240915f0f6c857482b919e0dfc41c882a903f22bc40f514f8c421e2c396514d85560acc14280daa297029c06d5149836606b406d514789e61ada44fc8b5113d45160f982850049450e3c586a6a2830cdc115503da07a1cfc7fd513f85ea0e7a89ec73b1fed44ee0f886250bb944e61159137906e1f2289ac063222144ce8998a410d7e28e2899c6c10d8629fa898c07d0ff71fec897c8b50f9520564528814a25b18dc895c229225320dc43e481191662042893c283059138ae74e830b1c5544962819123917a21564578854a243011421548b98bba1d94358855c8f7f22e43df911f90d6169a456c8bd0e861f063e088ac881f0fe4207511d8a92156c253511b83ce08023b7c75d0edd1db63ae876ca22f1d9488b511987f21794220840ea22f1ab42ae51158616179c01b8202a2270dbc40088b31041444614180ad0215443e373877ea21b06442cc81c881c7167c1f5879281bf037c00a80e2a21715d420a84a6a2130f7c3b1870b0f3e1e42883c6e30da21772882c3ad0cde1dca29cc87110e620d2244c65b21fd121624285390911440e2b085a290b71d842bb86d90f051fc61ef87928a5314a442d87f08f0315ec3c0510188ea1d9c2cd86990f260e3433250ff8ec21dfc3c086ab0bfa17723dbc04f084d1ed600887b70f6943f63b1870b0f22152c35b50fb8b521e2487cc8c510d143de1f48794a1eb17e421250f38bf609ac32750f18c1a18ea877c5e7040143b61f2878ea1d70d4c29982f509e205c2874c50b0a1e1572873c5a103c90b0605682c10215439617e839ea1c715d425550e18dc21d5286fc45721bb187421e50db85ea0d4286cd0c91045425e0d690968f2b1d8c3ca4825912e209286bc1ef00a2009286ac4f10ab9434e21684db085543462ba855c8fc322d43f0489191662242867c3af03c9383e7078e0d0ab94336864887ea197181c0288428907f219c41f50c9916a1fea863c13d073d02be0d980aea12f15741c481b68fdb425c3f650c58ade11bc26e84a6a1870c6c30286af0de543061038024a17b12ec85e50b7a16e1fb285fc691059d1f1e3f687c710d216a285ec4b9059d42ee3b182410c4a18a43ca50b983e2090285bc8c710d142d60b58159004942ce0aa8165004942c608490af85060b3a856c5750a2d42ae84c85a8a1531d8c2cd86a50f25429e0f8862b0481429641e87d7914a1f5a446c8a51119428e35586eaa1431d843c0509f916a20ea84ec62b047d426e4348857918e215a84cd05d10d5425e46388b690bb21cc42e485b8f82216a847d08f1722076c557508f83a6423a84ac83f10ce1ffa849c57b095942461d89074a11f072c584508d850641b2845c6490ead1e3e3b1878ea1130f341ea8c76a10f1b041d58770a10b196c343508385060b2a840c61b0c9541fe14186810cab082415546538ca6172432a507d8c421cb283dc16f083e147a1acc35920f30e4c169507783e607d41cf507585060aba839c4730ab941c63b083bf0d061e0a1a0c3c7068141be83283f0a0db08141db82a8903722ec40d506b89da14a2834c2f520cf0a0c1db839ea0cb4174418434185e20d02831c603085520de45988008f8b1f1441b506189e2146282fc20b04ed417645d88b8a0b720bc82cc8c70fd9415e46687f590e61fd2462c8c7118941561db82aaa0a72314463882e8b5b06ac2c383cb038116ae2d685350b55414633283990ab9) (ReplayFast.packedGroup 6 0x4a4e8bc807a864701343028323043d4a4642c8524a51f012c213528d8bce00ca331c60700a210b2146c66305194a2e0d183528b97175c2e586f0a49f179c306924f00654a2608c8080a50f01442155285857e12ba941c451092d4a0631b927f910a45e4040527d8bf2117424b51ab809e46aa24bc04b092d49ee14a82eaa48b09ac92244c78bf24992260c4c1098d461e30a9186a4f306d40929166a4ef135c41487cca4df0c3493752758bee1d3c325527388f249c62f9840ea4df17c4101526d82ce0ca2935c4710cc949a617a8352a1b343641b7526780de4912932c4530851498e315823c806700cc14a911a807300e418582028457018419a822aa4c3181410f525f85ea0f841a9525d8a8214ca92dc3b720e949662fd92578c3a193a92ac16720c1494e0c58146a4a317ec10e524fa19221fc31b524d89e24682925c30b222a0dc686c8370a4930bec1a952478c32192a922c61f0bf6490e11f823d043e41a410e52418c0e087a91fc38d055d48f6033809ea477181c10e52398b2a46c2894c611225112be3088255045112a62548545095d48de31580fb04790b1e1638625217141ee163907a89f713ec3598146a46b1b2c2ee52338b4e48c6406886aa45f0bd4192522d8c5208f2915c2fd228d48a614585dca44f152c2a984caa35b11bc23b91aca44b0af434b52238a2610b2910c5d10d09487e2ce81c8a43b44ac23e863ca14b17ac0518035053202ec852840ea43718642fa864ca43311ec88c463d8c7a135a90bc74f2309485623784a4a4270f941cf52118ae21dea8d9c0612365483e2b68516a25344a489c520d8d561d241a6520b82b6051a904c5e30e7e18e2895c0352255481e2f78410a40b16741f181c8a4070ae41145201808a47fe2fc8428a10f0ae484351fd90fa18d28dbd1b7044947ee265846f0156036a8fcc26d00ca027a8fbca4f02f62a0a8fac46f094d18f6414883c8c7718f42dc863aa3d720a426b51d58bfe47a27d7cfaf1f6946ae2899062a31f019c86e518b8c32193a8b8c59f039145a623980ae86b30f841ac513d8bea193a894d129225944e602f82b90c2208a2896c5e50c6d44ae23e9118a21f1d643558756a20b178c39f863ca1df17fc21450bb88ee0092843c0f122e208a27d7c26304963eba83dc625047941462f08634918f195c45148bb8c5610f245ac455235522ce1289138914f184489648a58bc247aa44ec6112255225e310916890f707c485d48798ece4142439c05723a921c602d918a8b7b01842de48678e7244f2432c1e721dd218e3ae910490c31d84887484f8aea41ea0dec1ab0379070e0d581c283ff079c0ff420383ce080a206c3f90819104e1fc841286830d6c1a041c1835607020dfc1ab037d08960f48224845307a4114422783d2089a3c3c75f0f0d212e3ae90868ee31d743b847738eba1dca3c4c75f0f1120e63a4918e8fef20e43fb482d90e621c23eec82d0fb91f4e41687d28f87219c3e147bb90ce1eea3f4c8670fd100f644e803c909322744254843913a210a3efc89d0fbd203645d880c86ff22ec1bf47b991761ee2423c8bb1091203e463880e903b231c40e4845912e229a236c8a508d920a6452884e85e722d417947bd916a1ef23eac8b50fa91ece45987b28b8f21ec2e3481990f2171a29fc8650a7d203e430853e901b218c29f446d908a11b23e1c84708d90dfe414837e85e720641794281901e0a023dec80d050100f63e1803c8f731ef401e40118f7200423d9c7b300211eee3dd8010a30b1dd42fe9184a2d707bc8b551478eca451a100c5ed040144360d7910c8f031d843c0511584be44523f8c7630fe143ce30f90f2858301ac16041478362051a35bc7650d6d0a360f9828c8f1b1d8c3c647918ec61e423c9c7630f2508f60f8823c836f06b40db422183de088210fc1ef043d086e0f7821a843b07bc10e423b83e208ea332c7670cc91dfe3b0877e8efb1d843be477b8ec21dea180c1f5060108660f78218839306bc0e447838ec21e0a8d1c59b2345473e31391ce81c71d8c07150a780e6429a838c57b20e1125e24b8428a3e70e4c1c68350a3e3061c01242b38f5e1b643d642ad855a0e1415951ef8a8a132a8d5c0450c064484214850f0a16471a403c06103d246ac1978806a25b093c89651ed8cb61a128d2c5ff234941a61f09068901720b440551eb84c618da8d9c253236544ae12781e921e20aec89551e988de12aa1a6c621069944b60f482bb2259479e8948636a3cb165c87b511384a6444a8f1c50310d6214e45d8852a3c3445c2ae814309f9477e09f855ca2d3462439545118a2245a28eec1e9057e08a2208c3f9082108ae0f4822aa36707a430891b2a3b70eec1cf434d8f161caa120c06f03e20d34120518f8bfa463a001c00300f900ae015807ea3b30404012518783d2461a8ebc623087942760f8834d21394756308918aa3a717943068636a31b14148c68852a3a319742ae515da2ba1f4a8d1c6a521ed14be29791a28fa301ec14c87d105d6219c40b4801900222cc3e4807a898f131c2ae51cf80e214c421e51cd822601ea43bc6970b8e224c45a88768fcf01843f351cb8aea14628e4c04f085610a428891c6a1f7161487d400d8c260032445c8b51115471e237855c8fb322cc3ec4895914a22528e2c2990bd612048d751c390220baa451c697104f)) (q (ReplayFast.packedGroup 6 0xbac17682bb272e493c9cd9384a49f04646f28e53004e4e7c85393a1087e114c9278ec6a74345e445d819700f6016471a539f870e0e64157939b942e04b41f78769071e0e5427184e51176429c99787ad1c254e5e0d981af1be639ac9bfc12d02154dde8e68dc4982b0e1c1cc82af1ca6228c0768de5182a372c9bf824304b609146f093771b9d4dfe2f680450cae009c88d87fd111a19cc9c2937f1b8a0af40498baea6ff06cc0d7937e982b15242ad8e53008a12b41c38399055e228c07686571bca06cc0d79397182a17b410087fd111a20548e28673270a4e649bf8dfaa7330af408882ea982b01140d981af1c96120460a8bb9057a023c0858df0a72f01149cb93991c954e5e121804504b609149cb84811d5e4ddc7335397982a0b74046c08d142503b66f2855b0a9237a472b80ed273636ec02284ad1d6a12045dc825b048a4e5a9cdc0ed1bd2009c08c825913ea08043fe87ff0fae4e6a9cec48117714e6e8bc8de902324e6c09691cd1c194e6e9ce8de881db17b46f48027048608043fe87ff0fae45e441f80ed008a36ec08c939b273b3b2c23f939ca737090c2ad85510a92155c8e6939aa73b02ec003807a81db37a4013855b0a9206bc2568eb5090230545ab840f01da024c6dd40ed8ab615442a485570232110c05d8ecb01da4e6e25d8e0e91470e1c1cc82af0ab606c40d685490366435c25688a31d6a37a4240829915914e5e73c8ef126ef187c11e48a38a92156c0d981b121ae12b47298043070e0e64157865726ee4e5c6c888a324c6373a451c24d11454e5e14c9397273312046235397853236ac9cb8e67047a187c757826517794e5e15d824d175d4dde9bb93972731204615d861500b60bac4088228a73306cc0d890d71d5145768ae9288a72f0a649c6c1ad09022b229bbc2430cae010c0d981b121ae009c6ea8d910bd6228c6e7826b1ba63784222860d26ee22946ec887f213e4862451c2bb0c2a016c45182289ca74e3c729537980fa45748964e53870e0e641578de5036206cc9c64de59ca64de46f24e53852a0a647295395a72a0af415c8e78a72b156c2a885490aae37cc15d8e0ea72706cc0d784df02154e4673382b91bf54e3e0d881b327114e3649e8024a71744dc03e538983de00929c3c3cb07e14e169c2847f08f637529c2cdd909023a8a9c1d383048a09646d153839c8a09346cf5381a702096c1278e44a70339441228e72a6ff04ac085537d83e200929bdc1b1036624bc0125379852e372a9bbc1b30362435c6ea8027008636442228637110a45e49bad1cd09763712430c577077621829b9c22d04f14dc60b381a8a6df17fc2fe8514a6db166438d819d0a654dae40f88328cc31d9c330855ca6d30a2416753678da61b942ee53658b0a4b1c87c85a6a6c7174c2e486f0a58f0f4496353618c0646ac215935f81a606da2a6c5530a9a14ca9aec1c326b742dc2d353598b0a161c5c8535787ba0fac3d7535588de12b280ac44308823cf2806d00d1e5e111c80a535384660d529a8c3c10efd4c762bf931ca69f057c19552eb870a0e0411792eaa69b1814110534b845e09c29a4c23304e14d1e35282cca68b0fa4168c7130b2e1e42166c2d1071a0b329a1c5952683062c299533f8e26468a99ec22d06a94cbe393932e99ef33dc6648363196133de1b4835b19ed4cee0b08516a67308b48f9d1f305954cde1f48792a66b1594425533389f2051a998c06b04754cbe0cb8352a65b0f5c2c68788a657165c3f8532988ee02ba993c3ad161d4a962fe92a50d1146262e99188a64b1ac427e53238d664ab285fc0e5217d086e300821aa6430e141c08383045a0b2c3c58350a63f18143008782a58f1614963531d87824282431c56b10c54c6e3d093198db61dfa041c5fd01054c5e23b80f5015d4c5611b9162a5d316249745313879a1e1a44bc34f06a2065c44b531187561b1c3b85305818e4c12986c28301f61a94986530f85064c361f482cea61741ec1aa5309840a0c92983c61f0c954c1605e8024a60703dc0d05301840a09c297fc2f506514bf62ff842aa5f71bdc0b98354a5f3163496452f78ae21dfa97ac1670a314bce111833ea5e3180c21452ef918a1e22976c4f5028d4bae07b82c891631f1445852e98df21e1a973c15f06514b961028326a5c710dc2ee52e180d6009296fc08904f54b7606782aea5b70f5c3c3905703854b6688b86f09af71bec3818d7aa5af0e4c15552d589e21452969c38d05554b462b486bf0ee14b3e3a187c11195215642a8502a59b0f6c16752cb8e061e1a964c3d1258f1bec3c3485d90ba2332962c605043522fe45f8849090d4b0e15492c1850e1a1295fc5190a2a43be02790eea57b17f437685d70d094aee0b986f706a54ae611682c88fe717ec10d47df8fbe1fca95bc5f300654ad6021821ca31f116c8c751998bf2466286cd26f061a4362959c5f72551473602b91cc807300e43fd8080a39317e48e452b1823e02028edc6f10dd60bd48ed52af8b7208a2956c13d06010b1e03582c6a55718442f38636a55318643a7864ca54f221431b52078a02481a83dc06b20f54a962eb86f0a547028c11280ef81de05d60ba87b4a5431f2441b8872a53f1f4c040529d80961284214529b809208720ffc30b03fd4a1e3039286a53309642f8831300f61fec101529788a610aa94ac6af0601) (q (ReplayFast.packedGroup 6 0x111425d88a39d6a0e640d6838f059e37ec15e8adc8067394c6d98e2f0066228c0d981b121ae09949449179110a457676f91d31d51429602b8e029ca712e471748a3836606c486b8dd5005e179445140339c5e36cc0198dcb0bce00b4451c265097237a430688a30c6d38be6ee855b0a9206cc0d88e5321ae129c003860103de36cc6f28265004a38bc32d8689040e01ec5014e2f8ab615240d981b11ca6435c2538db31bca18b47178ea908ca11f46a54e2f836606c486b8e2f1d45394e6d9803380663932346c5d70d1938be132915d23a648747654de5823e04646ec4c15822604646e24b5784b64a32451c88522f24dd4412c0812512047c6ec48138cb644ea3eac5ff09b11f3e10882a88bdb06c40d9916089b3125421442e9836206cc8d4412d866e2f5a076c6d90a31023608e847d1425001e76d8e53070e0e6415780ed000e1524022855b095a377414c938d008a0a6425c8ea3270a0474046400781da001c6ee84b9025902ee0518111017504b614c838707320abc2ad8549095636bc23f8c46800f03b40038e53004e06c40d984b91bb2047c09690d71baa4e142f584430c7a103a096c00701da394c0138dcb0bda096409687ff22f213249bb412d9bca446c6e5400781da12e400380ed1ca6009c096847f270a3b1c02882651f824a343ff9179099247346ff412d8ab615242558119053201d4076838707320abc509807b899204da019c259251a1ffc8bc9288800f03b4729812d09b209642f680330ffe45e43fe87d702320a64013807b000e015c05d847f05d1136625c80ec85d313246ff412d82320a647298027070e0e64157855b036215242ab81b3025a0ba412184d921ae01342fd820b095a1f3c10084811d12399c02d807b0f9220dc8a08ebd0d561d2c28b86f08f9f15242ad84ad035a2b242408e891d72387c1878c2689b301d413842ed907601f2174c12d053201d41c38399055e0ba49c18bbc85d303b4729838707320abc2ad81b10a9206cc86b804d0bf61fcc25682e90532398c744824d27390ba614c8387072a098426c412d853203b4729838707320abc2ad81b10a920e540d982ed04c204b417490d7009a17ec3f984ad09b30ca45dc92a909023b02174c619047a0ad411f907b04c2046414c8387072a37c47178e5f01461f3495984d9102a0c9c5df82e906d22ec2096c2ed01da186408c829900ea394c01385490aae09ac2648df1025a204c05187cf0f961f5405d84790902392c02785f908ba30a487a913b0d9a1462409c2ed01da186408c829900ea394c0138df1025a028c3e787cb0faa02ec2408e4b1852136434e90b88f9f098401391cc89b31cdc13081190532009c1988e2f0f961f3c3ea882501761204725804f1c2e0dbc1878e5f0e9e3962176c2ed04d6391a176c0ed023206c40d9907b1c8e435c879843f1bee3a2424090a4825b0e1c1cc82af0ab6152425581371f8211fc50940ed825a13641308dd30a92156c7298399071e03b409684d904b2098440984ad059e0e1c157811905da0a6407d8a12911f223c41f840e9027014472344d9825a394c26c881307fe19d440bc2571b4d204e26c8d9105320e1c1cc82af071e03b4167855b0a9212b46d5848101f6204c50944d987320e3c07682cf0252394c022812d09b219d412b8e8889b30e641c780ed1ca6010c6f285490ab60114256812d070e0abc26c8dcb0902284c08e90bd1f81136612b82010902374a100c1ad159104b61cc80ed056a394c0138387055e04b410084d90cea0a5c2f6911b0ffa223440b8dbb008a3ad240bc6750bda0a5c1cc838f0cae19cc4098045217a4e12409c399071e205a26cc38707320abc15a8201071e0b3c2ad854907fe12b426c8813102f364408e90bd1b5d204e2a4855b07fe12b40218de51026372a26cc5eb004e0a5c88d87fd111a13646f48dbb102712040498bb889b317ac1ff865705da19ca100c02709b208046c88045008637546f28dcb0bd60bac88d87d1a192204a100c29905d6204c44590c9238a080433ac67500a201146cf46759b56010c72544d98ab615246f48dbb053201142568eb509022ee40478a12825b0e641c780ed059e0ad4729802709b2379409685ed22361ff440a82eb07320e3c33a44d987320e3c07682cf1ca6136433ac11f023242f46ec44d9836606c486b82b5004e136440b87d10ce9205e40b807c89b306cc0d890d709b2020440bc7cd102a0bac14c8ddc89b3001c26c8674902312ec76546759baa110c25d8dd889b30a6417588130faa02ec176c4bb270904b60138de51b9604641758813102e1f548bc807b000e02ec23f84bb1f8103b6729838707320abc4518de501da30546ee924f1b3e04649cb812d10223912096c8a3182a493c9cb8ddd1b3e04641c38399055e394c07686571bca156c2a481b3035e18ac85c8e2f0f961f34445881510524e6417682eb1be20f24085812d09563f0423f84d916ae19d42b2939b8b0e4d72717d2890232009c21f807b00b238bc0cb88baa72f367c121938304ca08f430f8e50a49f3054451924f04864e0c12c825b047a187c6db524f8bda377460a838707320abc72988a301da195c6f281b3035e08043fe888d102a19cc9cc847f249e36bc9bf8d94a49f37741c38399055e394c45180ed0cae37942f682010ffa2234339847f102a4e6433887ff0232) (ReplayFast.packedGroup 6 0x2ac25abc03301da07c40d881b31b3200cc0768e2f0c7a156c2a481f1246e129c1cc8387071e0aa493182b5059e377408e87d101f602323e8ceaf1c9637946db87d116ad3796757825b1c9518f66f28ed503e248dc729863d0882378477dc2951ca118f60f892371ca606c40d98025004e377408e829508fa394431e91189c5f00cc07680070bea09b430f8e2f047d3b566ec82951f81394e7298dd49c5f0e3c1ca918f08b619445d7c197107f1c6c1a940ed81da27d40768129006503b61c383991c5e0aa40768033000e0e3c1648ed5175e4e5477d9129052a381c5ab87ff107e486c8959390a43724f491b4e079c0e0ae473951299c8a0ae46f84efb8cb60e1c2a485f52376186488e86870d4e448477d9192975f0e3c1cc82c9035a23ec0768ed5023a0e3c1cc82c9070e38bc1548033000e156c0d88549036648dc2539129004a486c9c08baf052a392c2208e50975f282c0478baea437156c2a8921aa46f06c40d98045004944a60768ed5023a0e3c1cc82c9070e38bc1548033000e156c0d881ad0aa215240d984a7004a44a49c0921ba376132a894cea1139a023c5e44ed587320e1c71782a901da00cc003855b036215442a481b31b9e37146e582450996486c0128045094e375476a91bb2252378290dc03301da0e3c1cc82c91c5e372c6e782451b8a045c15c89270132236277dc6d91de31e5c3bf4ed58ab615242538dd5237611046f04ea1812e02444e04e5f8132239a729c2951c9538be0198de5836206cc6dd40ed806606c40d980ed1b7707bc6ccc043004903b60768e6b1bb200cc1cc8387071e0aa47e08295048a04a41648dff05722ebc047937a81db37644fa8dff022203b24fac399071e06cc0d7810b114713241654417836206cc492802485d70aa434440ed9cd63764019839903620e1c1c781b3059237fc15c88d9004a010c1548fc1052a282a03dc2710c9d00ce0198ed7036606c403d81f1004a03b40038399070e0e542ab85f505d6196c89d881504d60aa43448687223a105c8c988bb0e1a1b2c35b48158bea196c89d862b0ab615241ca85572372466490d870f094e1adc365868485d70bac07688151b66209675484431d8520560768db31bca156c2a482eb094e01ec40a8deb1d4209840408ed50f9643241308ec108fa394c601826b1cbd20566ee80ed1d8603b46d98de50ab6152417584a7036606c403d81f1004a009c00388151d12098441287cb219227d413588a3246e280a4fac399070e0aa4725868b24de1dd475c481587320e1c23e8dbb180609ac1548e4d052a311a33ac58d25b50bae076807b070e0e640d981b121ae0aa41758de51bba15442ad84cb08a622ec0d981b103e2009402786750fb7429c3e6c197035119d607d81b30362435c50b82951c990bae0d981b103e2009402790d707fe364433a82951b320e1c1ca8da7064a0c2c613407b9b6646a46ee87cd00f61874175843f005203b46f2855b0a92129c3ed8815100227d26dbd27b1c9527d673584431ccd200602d8801230d205676584431d691f6e00385f5073206c41c381b30cb61a2432782a9040e4e223e6c0ed1bca01ec30e80070bea156c1cc81b1070e15241ca855703660bac25387cd0cb61a2434282a903de00942ee820724361b2c35b874d0efd1f3601487cd00b601f43e48837230e3b7a3e6ce6b1cce11f493b808085d701ec0d881b321ae1874138919880f703b4019839903620e1c0d98de11b6e3b1c7398119049a0bac77887cd1d5e435c1548e5104ea0a5403d89f48f9b0bac778805b049a0464014847d088601f43e587c9213e20dc20785b910e238ba175c05b049a046401481b103660aec8c38805101220548bc82eb00fa0a542218e5121ae3aba076c03301da36dc1cc84b9071e12ec1678efb1bc2381c0518ef1057a015c08c802901e21f6c3e691cc9df7090c12692631ce503b630e8399070e03b415480070bea07bc0d881b308ae0094103864e982b00a40178dd481db36cc07684bb182903b625c8399071e03b425d82ce81db12e400380ed09b617d40d693931df6493c944939513894a261c3838f072a187c85c864b07ee1d341a9819721bd493e26f80eca35309341308e629df703b426f8c299456297c3f9c2d7142d03b6003868b0bea12e41cc81ad071e03b43f982cb09764e5456e40ed88ae0e1c614800701da06cc0d885f50d121764012868b0a921dfc2e884b907320e3c327864b04e21d3425d82cf1df543be12c82611c8d30a622b8c289df70e3c1ca87f321724a2c0294c29800e1a2c3ba81b3036217d434485d9004a174407684b907320e3c1ca864f0c96090c3a58c290fe6014c25d82cf251642e2614cdb309720e641c781b3035e0b2c9bf8c1521de3bec73c8e0d0c2e30a2877cc151d0a18547098c299852028c6ee4c2980ae421a076c5f50a92155c24a845d21de1094344868b0ba203b46145161836206cc01247f3870e0e5430f826b0c9a1fcc9c786db009a0ca2729c259256d38be2648e069b77098474840339b7612e40194dab9b5611142238ea29b5736bc2208daa9b7736ec019c0331b66111c7614dbb9c5e36ec6ee8edf097609947268e03052a4a343e893989b7738bc6c88dbb1b3e0a5412d928d0ffa20549cc84bb1b2938be0198399071e38bc6dd84bb1b2a0b3c15e81ad15b938be0d981b121ae)))) (q (q (ReplayFast.packedGroup 6 0x20e432d84b91f823b3c43285fd232120e65db804900ea0e641c78839059e09ec20b483981ca20468e987338ab615442a485571022383a208c817011e39cc439804b1c36047c20884c924fe4572307ce4b0bce3ad430692808823012c08f8049008e023c76d84111c96387c6fd85e700ae01f43e591792192221410186370626183c3068eb91d7a398c75a44118096047c02480470032023c208929f108110460478e51011e49fc86485e5082213fc0478edb225a18ec30787371072385c716820306061b0c71485fd0e6520e6047863b0e6e44b430791d32192179420884ff0c563b6c9038e5904060c0c0478edb070e1524771915d10723b9a72cce571cba3964731c65b0d5617f489d48398cb61a3c41c90fe9c37047c0478081102e21cc024804700960064739808f22f222147318e9522f222143e5909f011e3b6c7338db71c36196c3119207225a39f430785fd1d021aac2ee4e95811e45e444292aa9cc7392c7228e078bca184431b48739ce6205c0478edb036206cc5db8e6308f2128c08f8e951d4201f43e587c9213e20dc88c8e4b1cce07bc439802500da381a750c1b10366015402d802503de391274ac8171ce6398c08f8bb700ea023c0fb82751d4201f402b8e9500f93a8676d84a308f2023c3e59179213e221488c92ab1ccd3a560d881b300aa016c0128df3024a2352731cbb71ce6205c04781ad036603848a4828f021a398c43287ff22f201f402d8057024a37ca731d149021a3b6c0d981ad01c20a9c1478bb7011e391402d8611012201f472b87c922f220dc4428873225a398a739c81700ea3b6c0d681b3004e00bc0168bb71bc2128c07082a71c99398e2648e069bc337847254e5388f2371c7174e518f960202723c28f01c138be24e84a31d45381e0d681b31bf637c42518e03854e03826f2d2a100f9378613c8d9e9bab372c6dd90fe9b9715441c783950aae1adc3ba87909b8f17942074dbb8cb6450a228c4510fa9205e003807300ea09e440b4db79ce639e48e98e669b4711446d14daba1561dca6d1c4952195205e003806d00e6023403a808f102e381c9ca8da300da10cc25c813713f9368e9ca8447097239ac15c8dfe902f0e3c003806d073201cc16481ad1565023e76d8da30486205c6cf8007011e01cc8d44d9f809236aa40bcda321de205c6cf4dab8c020a9c10e4da39b46090c6d3845b247a02160978085000d368e6d18da7802600fc0034da39b4e3a546d1824b1ce5369e6d18263049e398a6d1c1b1036607c403280249b3712748a442eb836206cc1754d99836206cc2ec80249b2b093415c8335239a44dc1124d9187320e1c0d681b301b6037c02482aa977704c45dcc03f013d2ede0d881b303e201cc01249f7855627da5abc5f3007644c488d49f78ab606b42a481b301be036402584a4939b099c040481580924e3a3fec2b9144d1f462c681c28c7b36ac9bc8ea289b33b2c8c38e6a88c7416c1f8445f888a3aa220bc07324c503b60d681af03c902ee1f781e4812f0aec639408f800e023c0368d9481230aec8e19186811f001c0398071071e03941cc82c91b460ae40478d9b1b460e3c1ca8da7069e092c19a8bc6811f090c00380731b4601c46c880a3011a01546d382b91b360cd48db408d8066023408881131b210236003808d00da3712046c0330232365403680068067019c003c007011e0e1c1cc80330552081c174820903de17b4076867b0bb900ce01981b1036636ec0038033011a024404781b10366117c05d8e53026a235c04b40bb9bba00d4047824301da393423c92b7052a1ff43eb80bb082d117e6ee8111082f023425d8e0281db00cc0768093011d03b60d881b301da0bae2e7802481db06c40d980ed0049080602f908681db001c1cc838703de176417540918bfe011422f84d8811f023c04881ef03e24e040d688f4812302441c383990066458402182a901da080414a8ddc840306b455840ed80863932048c03322c2010c048826304b6391a048ced7011f023401980070bea118c92b408d8066001c076808d0122023c763826d1029023e01980ed03e206c40d98d9901223764076808d011e41ec6ff8111006607c491b8ea3000e196c2ad8549094e0e641c381ad0aae0aa476a8fc104b6105c5dc80411d422edc2008689177617f428e4091806603b40f881b10366024404bc0930049024604b800701da00cc0f89237011a2054048811d073206c41c381b3004a010c1548201243a010c0d68e531bca3a845db42018882394c6f28bbc812f001c076855b0a9200cc0f89237094e023440a8091073206c41c381b31d5e11f401280430552394414a8200812303b40468007011e024440a8de0812303b4046808f20f600cc0f881b1036636640f892371baa11046e28117036206cc0128dcb04b601046e38dcb070e0e546e9832506162f6c04889f6811f00cc07681f101264582046c03301da07c491b81b1035a38bc31e824304d23b0c0468dcb1bc237a46ea8dd30076179c22091d310fe427c86484110406445427f83031b8e01040b8408d806603b40f892371c5e18f41348ec3070e0e64154855b0a92129c08e826903e248dc2ad81b1035a15440d981af004a023c04b89cd0996042c15a87d1011a110477d463d9c5e00cc07681f1073206c41c381ad036618f45ab8ec7004a010c1548fc104b6) (ReplayFast.packedGroup 6 0x369c0d881b305d24df417489f5011e05d421f8edb1b4e0ba4003805501de452423c84a3036606b406c828f00f606c4473802480f701fc070807a85d3022c0bac0331b4e05d403382e882eb3b6c6d380ef02ea019c04f8bb704e503862f980e082eb369c8a48edb036606b406c867b0d0201543258da723f2156c1cc8551071e155c033843d13ea0b2426586a70e2604de0d2853281df06b40d982a701b1038601d845e80ff3a8c08b8dfa80f73f0408b8df080ab04c46cd4039807617cc88d402b805601fc76d855b073215441c78bb70072001c03682c909b2132c0158bb71cde023c03f802b176e00e4046800700e201b476d838f07320b2426c881100f6015471b8d951d2101ee6f988011c1900e60158bb7007201b42284039807210fc76d91a500f612e4412407b8ab615442658edb0056104201cc02b1db601fc047839903620e3c0d9803910222edc22b84bb059212e49ca894d004a01540388411071e0e6416493951296253c1ca808d00fa1f2c3e488370fb201ec8c38dcf1be638c4077834f18e101ee2ad85510a92155c6f48e791c1e4a8c71e4039826e00ac5db840d08a200ac5db803900b6015c6f94039871e00ac5db839905921f540d981b1081a00940f785ed026e01fc76d91a7011e05d401c8dfb1cce392c15c802d129a249c03e842f0c921f247608837069a480c30b8ebc807307bc03f8edb234e00ac5db808f005e01f43e587c9213e20dc01c807b08f249c42079129255d01ee047802b176e01fc76d91a703de00e4017807d0f9220dc1c78399059218742fa8075035a06cc070828f00f62d5c2179129124e08a411286490c2e0cc43988e5c807306b40d98e4505da00e45ab440d826e01fc76d91a700562edc0478399035a0e3c0d9805500e201b43ea82c909b24e540ba82a701c211e431e802f00fa1f2c3e4909f106e103420785ef09fe16e490b82291d0918f67198e671d6a3a2430a88b28bdf00bc20785b90bde08a473e44d9803e18742fa865b0d4e1774219863d0c9505d63ea87fd02ea3a8c26c802f27151ff60d681b31cae3ad40168b5700fa0a3c3e580e1213e49ca0bac1ad036605d414780e108f20bb48c391eb10090bb67228e67005a0bb49384175812239145ab8e66826f023c0158007011a20e440b80551db601fc2fa807507320e3c5db807100da49941648137182a01f43e581751b9e37246e28d951ba505d61ca838f069e06bc3fe8e671c6237cc1fc847d0146237c4f3817514911ff643888651c661ff46f748719d1237dc3fec47d0ff921961c78395066a36541a78dfb08fa292241cc0551bb22edc038806d005239ac71a8dff1b2a3a3240bd11d000e007c046802b1db601fc2fa807507320e3c40b861d176e01b41648137144a4e5432d86a70bba18f48c94817a23a114c03f4811805a00bc0d681b308ba3054725849d1c051f5608f887281df028c0774733845e0b2231ec551071e0e542ab870b0f2249d435b445f881e425488d445d88ba1f5201cc4791c8d00ae009800700fe01d476d80390446117c0154451824a27d2015c05b0c3a0124023804b004e006476d85f5011e2094228802b1c2e388408f807d16ae1f2c3e4828f213e20dc938918708f246ec713402b8096209402d8049004e023c76d802b0f961f2484f8837230e3b0c08f863d081e393476f847916ae0a3c8dd463d8092023c76d85b90be608a472b82b5003217d41c385490cb617743538dd50c1f1a1406a868688a3209402d808f1db6387c7258ea3023e00ac40092990f923ad475c88370cb617743558ebd0c2e21c42648dfa807301fc30e80131db617d41cc8551071e155c737803908ae437c85e864b214e1c6c0cb8532807300e408f8ec28073004c003804908a2012c047860f1d52393474885f30071183e2288013000e01240238e170096387c2f9802700fe023c76d855b035a154404087cb213e4324938911b08f20a3c8dd80df024a132a22fc61d0026001c024845704e244f2228ce6f00fe004c21f90dd0c3a001c0258edb0bea0e641c78395104a42f43258baf214d01fe76d881700fe10fc8d2845f1dad10460998d9a80ff3b5c40b80751db606b40d9841100fe009c017802d176e38bc6f080e110720a9c7e0407f8822205c03f84511b6e2edc02584b91d45114640b841100fe023c2288bb700960124751860f022612ec6fd4451902e104403f8451011e3b6c0d881b30c7a435c41c8fc11d9639ac2f388108c7b399c31e805b1bf6044c399807c907317fc9414733a72a20e2228cedb1c5e023c009805500e601b48a48865021a114403e8e67254237ea03fc411102e023c76d81ad03660ffc03f8733002601540368865093a12e46cd80e1021a0a3c153807d16ae44a441c486590ca39aa399c07f08221ccc6dbc4b91cd6016c04784b9099221966ff81131bc91cce03f85e507fe104440b808f0c7a4e5439980571072044c03e48398f9245e441b8885095e36da399cdf30e66204602d88a68c7b01d407289f50e660434093860d1cd6016c31e407f8822205c41c8e1b021a2edc024808f1db606b4089881110fe221484f90c922f2394c03f80df214a0a3c25d88651f81386e26484b910e7044c6ff4839902e2edc0238411011e49fc41c8e2123a612e47134839811e2edc40b804924fe104476d80810f96427c8648e53240e)) (q (ReplayFast.packedGroup 6 0x4cb277dc3e91df54aa66c085511ad91a5606882a88ce31a543384ea38af23a8a951c0d70afa47a2946c2f523d641a43b2928c858f167c1f582c6a5430e9c3b8527b8e4e1e523b7cb2b0ede314c0af912905060eec2bf81b701a2030493d86d30dca3a541028325055607d417b86790bba237c9508024a4f7057c1dd927aa543186496f529983460c72946c2f520d20f843b38e46a517165445d52898dc24a160b3832a9c8b0edc7228324a5030814156527b8afe4d3c0db82a70f0549de3cb90a89df71a8434d8efaa4e71b7c106832aa4e311bc2568e6f250d10ee21d8024a4cf0a2c81e526588ea1a643324ba583962e92931d1a31dc618a4165525784160c92928c20b065521ee1f486a1059618a4754476f8ede360a163c87b058e3aa2927c775065522260b183248d2b222444886948edf1dbc629523ba40a079273ec6490eb1233e73e88ce91bf0e2c1c988dea4533714911d057038148766e292bb0381486e2a18553095931561728c54a42f069420881e49d5f07d47fc476f876e0e9c7578b2b02be3a54102876f03960c945d182f51a0a230e1e688c2a40f4cb485f87d0a40b064418e4eaf9d5e3612901d14303c93abe8948283076e1da43b183e92326480c0d6815f20ee3b9c74a8eaf040a41b49a780d10bfa17cc34d8684a40704340f2912920d71a94835520182be3b9a8f8c767050e0e7a8f5c3b704261b7c1934ec78b1a3b1a461c8b71186479e5ab8e7ca3cb06348f851d980c6027a3b7c3b7040a1dba773c0d71dcd475610986df0655470e35c8e1aa25b0414896476f864a0cac31e86b90cce1dba8dbc20504e546b635c91a989e243b28d3ce8910e5466e1e981c2a333041c8ec519383620bdc83350fb820643ea8c8c21102c60caa8c1cfdd1f4a0cd47fa517b82d24d7a8b8c0eb07a639e28b5c067035108f6037823ca2c31bac194515d82ae05a4012515987260b2a8a1c18f06393ad62ba8eb4a2730cac6f9851aa26f0ee48ac5131876e0e4c18c82a8a25b03fc012487b848221ec0358410a2571924928512985be3292163c2c710f601bc0e4511987260e141cc8ed4a1ff0e4c1c28326a1f703f401250ef85f21ada852c3270652013410e508793561772835c3e92161416e38991e4a07b11d43324ff985ee009277dc3b720ce41dc17c85dc9caf15d420a8e570a293b9e2be81b6865b1ae41964e918e4a3a42771c2cb1d9e0b3a76fc28905a53b6e1f487630e4a1c7c76ad07724520e7a177c2ef07260cfc11182d29d9f01ac11f4ecb85f20e7a763c0eb03853b062e685c90e613af6722832c9d73012c21646b18d62177211dc06504753ad620a84a498a70b946294eaf876e0b7c74a8ca5040a38d2754c59f07d61e52751c16d036d3a8635085dc9d2b0b9c6064e918e3e1772746c28724d53a2638a91a29d030f1c8374e7d8f8a0fc273cc58b038539ce26d910a9cdf136c8f44e6b877a035c83a4e6787c60e7a731c2870cc939760bd858b038139661db82050c7a0cb272bc5530949394e1db816d01ae06da728c1670a35393617a818f06a5392e20a851a9c8f177438c823906a139161c982b08e331c3c38c85dc9c7b081413d4e378b2a132a71ac283055538ce01b92989c631d7c87d4d9580b63652717c5610a0d38b613592669ba71b846e94bbb8c062eea4a5c46f12952ede2c1906a811f2edc04747f385be1fca714c3e5265d389e27c93429c4302249a44e1f89e24cea70dc3b925cd385e1db92e483ff00dc0ff4e0f808e46b2706c05b25090bce0f682f2850307ac14047bd83d61ef2236c3fb08d91f0e1fd87c29b8b16346e24d9b87a2366a60ac591182920e62c888388f930eec3e444d98b361362257c56f095d05d603381749b7718846dd4e038ad24c426ffc61d233137ee12791389bef195c34b49f5a07a1ce439e8ff8863b16744fa413d863a04f2077c60301dd37ce028923a9be315fc9a8446188c2480245dc073117537be028916a9bd31d840d683c10f0619f433b855d09ee17726f2c3d720b223142c68dc503821bdc0b985329bc30fa435082312105377686591a5055137662da84e89bab05ac0db4dd385ea45626e7c58d116e416446281c31b930af49964dc587ae1e1a6dbc3bb02ce1b9c1944da7845a458a6cdc589259531c62c983e50f21305623784dd09952eee212857d26c12d5e2c69059118a070419c878693eb0f9c08481c8929f189c295843c929b16142d3494ba3aa129a46fc2f70be522ce99f88738f6242a2438cddf1bba1572432c19d240920e62b784dd0b6d14a629481c0904b0e341c082aa902f167c1f58795031e4c2c208481188de15ec8388683212612ac156860300a2434c373821e9003169c3fed0f90f0d1f661f092b88fab1b8497a47c98db61df231ec3930706081415545f385960b3c05392e08bdf0edc96b83268bdb0edc10292d725c915461d392d089b31a7c388878c895f11bc26e84aa893f1c4c3a9445388a6132a247c04f0a224bf222fc6830f01116e34c85dc88af1f1c0e1445380da455a228c711233510461f59170881b123c24f855c85db04948bd413d827a4a52174c05b095d05d622c8bba81df013c91140e1a31e165422d85f9224248042ba84f1238d023e2fc845324ca01cc21590dd010b15d4237924c80ff17f48c1407ba3ce08a202ac6d90efd00ae0158db3010a) (q (ReplayFast.packedGroup 6 0x527e2e48601275d5276a008e36a9374f4469c549982c23b9a1acc0e506b148a61f0822d07ae16346d3922906a1117e1df845ea6d70bc41e3941326d60cfaa3bc20728ed525e1df86cb0efd5256348946ea9270efc1cf5491897a47a2a47c6010d09523606282b0a917008c00f810aa9130f942cd947b0d321e52a43c6fd0e85521633c867f1d21520e389917ea9031c543ca547f8f3651f61d883f6a8f7166c2ee8e910d3e1e52a3cc72722fd51de06a82a8a8eb0f7c9d5c79f07ed34ee35a84f90601341e1ad941299d70efc341926120e1337e37d93aa996b33ac6608cdf196933ae6758cdf1a0d33ae69d835f19d551ce17e8350a8e308b41f092aaa3df15048f7546f845a0f84841546da8d2047408f8f06a19b433431a546b9f06044c79b54699eda046479b546786021acc3aa54658eca0bfc1cf54638042005c06d4185a0b22314903418187465132004c18500120602a30c6d920e1517e93882b0a43f063c90f545d840e024c13d4881910219caa2dc1ef03e209caa2cc71b0ead515e8948d3880ab15dc02a54558f460fdaa29c20701aa0ab2a28c03f01b5513e2e486a6a89b0f34a25c36907e1512641788c525d1337e1ad836319bd341e1b48d06a88f36146cd8d78a4f7416446287d1265a039493d544588a21dee2bd877aa887011c01f81a8a8830d6c682543184e650c413c435982e61bdc3488358a4f71a44169482b831e1042149c29310551dee33e86d70ef548d61f2927a8f0315ec3c0877f0cee19f491a543f87b20fdaa1ec61d0bb950ee36c877aa873186c1aa42c3845a1f641668393058550de1f0822d286e1fd44668dc5265a1bdc34891f2a86f0f5c2c687d103820394a1ac173286750cc3ec5159837e05cc99e8da70f16456218bc293062d50ce1c98da6858b0bec6d3428d858a0a32a18c04326994bce37b92f2a85f1e7c85448178e2a205aa16c237059150ae17d839ea8530a0c83a82ab009217ec10f542781ca4c3e352930ea84b069c2325423834e051aa10d059118a48741c99206a83f065c20b851ea83b17ec156510ba7b6154c885541b832e16548bf54198dba1b3475054178bee1bca767c61f1d9d505636e8758a8270f1c1f8541187b65042903c3d7240d504614194109cbb0f3c72e5411a6f61a9484153c387ce4f0aa07c61b0e6949060289240a81b17dc376540b87b60fdaa04c6dd0bb9498615782ab00924982a03c0230032036aa02cfaf280a096c12c8f26a80b095c7d754038092011c19253aba75620ba750c69b1d414b3e37d92cea80310bc27448dfa78a237a852c3bb214a1e0a9ffc329009a0c9a9fec1b525354fee00d801301b94fe63cd90a89113082c44453f78b1a0f5c0e053f587761b9c2bb878296af0f5c5ab53f3834e4fc23e8c3d70fa114762ba84ad0aa614729f8d3cb00860c929f7d1b905a53b7e3108edf00494fb61298f20a7d7167c084831d08de1a948d184cb09b6473a9f4c289018645a29f3c5fb0bee0caa9f2cc531a714f8e34880e505994f868dc82cca7bf175c2e88730a7bb13c49edc41521594f662fe86868edf4f443b7421782d2085c19553d78c521cc2161c78b05854f561449328a7a707cc0f882caa7a3076c59553cf8b2e1e529e6c3b91d4605b494d53cb864a478410e53c98c021a1a9e3c2f50dbe1b3c723512f8ece44ba161c2c306a14f1634e86a30bb94e162788575082a145213ec8c5270a1d7c1e781ab20b223143e8833b01ca1fac13e82cea787042418e93bf00de0b2219dc3d10b1a371419d81c09d971d9476553c1808e012419553bf859e0b24312823e9de30eec36d8ef0a1ab15d486a428d815a0a329dec3eb0b3e1e542988410a7771b6c3cb8df0a2f715f41dc917aa773217429253b789f2157292bc3b902d2495a9dac6e7226d4b8e265847525c54ece3709136a7631b842bc93b0a537478494d8324a43b16341eb9059118a48728f0c3250c0a0ca20e3c1c723c1399e17a8e66a76305b483050a5864e180485253af84e609ec03290b8a75b03ac33a53ab918a3712928c16324a14ea638a8352a2cf455c0099166a74f15d425253a58c4e1cb29d1c2f51c514e86102934ea5bf030496f8024a68718649a1539f8dfa13b4294c58b0a514e2634c9388a73b455c009914a9d2b3a5469c4881911a22029ccc06300ca0b2298ac19326294e5e1c9831b05554e56167881305914b4e96983f68cc710b4331804b05514e4e0b9831c8d2b0edc1088694a7230edc10892daa71f1894353538d8f360fda9c5c59b0f261e4434c8e90a7131a7c9b352298dee05cc9144fd184c209941268fd0a70b1a44996538389ee1c3436790eea70340f42ee537f8e9e1e9a3b7c76f1a7148061db9200a4470f5c2c6922326593c5679e825b1e294df6217864aa6f71a948d186291dc54aae1eb92aaa6f30bd41a753778802401a9bad111073d370e6e181131c294d860d28270a6a344b490f53499b52098c6dc53438c361e52997d11122ae0aba988c32507260aa2729c5791ca54c2e30d872ca5eb018c04f801502154b9e2cd84d908b61e4a972c58b07ae366c0bd9222a5c30c641cf50bb8b3a44b40e484cb031a42ea96dc03f05514b2e0349110a5570a0c164908301ca1a4495587d0a577084c2f752b9859e0b2431292b780ca08fa959c27b04e64abe03291508edf0fbc3b752aba0ae) (ReplayFast.packedGroup 6 0x15844c355498b0a161c5a6554787020d4aaa2c863158d550e39a8754aa830844192553f8a5a1302a9ecc4326ca30b2929c15324a554ee09f81a8a98317e4a6055398b0a161c2c18ba0a97b03aca5e55378b0a161c4f948018b0e0f5c4004c7d98de32149728c7ca33703ac8cd5535a9e21942781c1130222045c78155338a9e15642654f01823e047478055318036004c06c54e7a9ce16a2a97c62b0bb954b661692e5187554ae0e181170b514e060fa93809e87146428b86e9009610a2782cf051e1604647a155299c6e10f275cc4a31d714e061c982f927013af675e8426a997532c7bf4cf9a58e33e2a93c5c908793c1608881131e0954962a985450a31548e1dd87828ffb1ff42d452efa5de21a2a90c2d91885547e2c29312983b0b7c1728c1ca43f0f8c90f551d87160e04193551ba14e219445d55198042005c06e5517848a096478c4d1d83de3472a8ac57f0f05236646b82d511b1544e1e68e30aa23432c28d4c058aca158c602550f8aca2c3aa86c39305ea3b8a751c3b91d45542e1eb8bd4a41713d4905514785f2451aa84c445200d399e0d78e66a9af0a9c9a75349a69209841328e96a983012c2154d1d83e60aaa4eec5630ac234724edd4c113b60b9c4ee49dba9ae276aa83c6670055494e27c925297ff270c16b89c495872ffc56382df15852ffe17282d915ad29b62b1856114d92fce2b1856105ce2ffa4ffc19726f127f64ff8bf313f9541686584250f6e180c1954ff79fee09841318f389fef3c941328ff6aa072cfc9638b48aa0317dc2fd8326a72f15849b24a13942629627fdc5650ac234b2699c6fb0e0634ca7cecf9d1ff60cf47e74a31943a28c416b8a649627158c2b08b129d7b014475e4fd1876e4e5a793c3bb26ce1e0a78ec58510013c5e7e88f1d049e098c78b4f1d9fa23c741258f268d1b173434654ff87723abc194832703de457278dcf1b048a3c42a78c1ef29e106fe2c387c7037d014e1058052a9fb10a400c85dc8193032401254fb85ea0f941a7520b85ee482a95ac6012569494e17b9252a9f3427416654f78dd20c9a58cc5650ac62c624eec9dd05c253028a3c6d5228d48b6035922ca9eb15942b18a7497cf0054009810a944b2f9c51282e705ba31da512ca5705b628925f3c9fd17920b7c5f354f390a6140a590c5650ac22c82593cb271cba2bd2a78c1f104e153be16b8a98a45b166c853922d07ca1e52a76c5ff08493ae62ff8eb88e3f0f9438f9472a9d70e941d38ad0a9d3019c021809ea9cf42dc0e0535b8b0e4d6c0e054e5866a4362a71ce910f29538602191d8a4271d8c17a9212838b07140d454df82c6537a4ffc4d5099e27faa6fc15322593af61db804b009e3af2a5fd4c5297d537610985f70bdd536e0a9816323315366300832a80d301a40359378a9af0b9459c4a13944e0b5c5094b998aca158c5cc54d58aca4a82a69ce5d148953462b285631a45533e1dc81ad1ff341dc7fc839ea99b0b9c5e954cb8226045c79854bf96aa52fc5b254c987161e52a63c5d30b921baa59dc06900c606a24efc9df298e0b7c1738b3a93bf277c4f282db13b5531e5b282dd168141be2a883a720dd5316a628b4f05be2772a62c2d705ca277aa61c5870796115aa60cb4116aa0b8c4f2433f878e0cfaa5fc2d913c952f61e9939aa9772d4c1b18b5c990f13542698c86a97330d4617855118652fce2698bf29ab315942b185611ab14d762c383cb26b9458619486ab23c24582a04c5830a49481e462905905060f8490346cd8d9a5022871c46f019e137c871543b8aee50eaa22c4d90b36511433b9100a88b1e04a2283810f21020e6f88083263952de2bb91070efd52d60c9823706a9515e991839e83ef2cac0fb90a928ae0ecca5754b182c206daa57c3df07ed387e2bc8e1ea9530b041a2548ba9161772a4dc6410ead52666f782210c0212920a0c3470281515601f914aa883008400e810a8d631ac42ae54218cfe1b5c3be53e58b2e4cda0a0c14127254f46105809304e14e4e3598300a55317f437942c583120b12773c6e124d93a561de8ee683ef07dc9e88e949d8f05cc37b80e50d2237562a6949c9b0b15e41de80d11ba9360e1ea8ec69adb16648bf49ab87c2508210dd2c504361df2331c3b507b251521a0c3b500a907de6c2949b03ee2cac3b78d6d0cc652c44d58cdd1b0234141d1944d0df620bc462881d1b8a0d049c98ba293570a0c98e8df10bfa0f043b081ad28de0f844d5839f05fa4f126b6d49b03ee2cac33183bd0ede33746c18d8107465134418905d2552212c2b594991ac1198e629949a83ef3614a4d876f295e510459581f72962526c6f886cb0dae0f0402a931d07de04346b693e508be0a0c33c86631ac2421c320823104f202746a784e9295107dea57949b0ede51040fb5447809a0aa20fbd49b295e52c4595876f19ba34141d1941305e220bc41888c5103641740fb9446862b16546f241f78ede33746c18e031ada15e41d18c53077a0a0c0fb8d610ad61dcc3b886670d7241d40da906083ef0ef406b8ee7055205240fb8314a96706b404254afa962526c59583e1045a0fbc9f292ab295d5106a208cdca96344a4a4d54af83962e8aa56c3a70ee552ae2bc924ca95313442008feaa94f13e40a383970ab922e631388b8a94b1bdc3a154a38802140a13fc27f07520dfaa50c56b1095))))) (q (q (q (ReplayFast.packedGroup 6 0x69c0a38025015e125c7498ee90e7a221a703c4b91dc1025e1cd839105960e5c1a88ebf1cd23a2c04b8eb6910f39c47498ee91dc23ab419b82bb0bca221c1134ded98ae329c16b8d409b2b0e6c1c882cb072e0d447698e6d1d1e3b3404bc337012d257613782691bda090c4ae88371d2e39d46ca81a51c7536560308335230e08946ca8ef29bdb257441b8243034a37b43088dfb1c72018411591871bf2132474d4ded84d239c26f5c73d1d25257643e8269048625746d54dc18ece1d940f786070bb936ae1378ed89b2b0ae42648e0892bb1d9c2ac839d0a9e151c0f786390c0e22e4749863b0e7a3ba231cc6391cca381c74546398ece15643b2839d0a9e151c0f7895d1172177430586230c723adc75f873d21e118e62f291d30c721cf477e4c119dea474c759495d8c0218144528611220a39fa452c8a524123bda497ce711bf6381203dc05f049e0ae403d489f852e3d52410c065008609a404f47fb8c064dba3e5ca8d0cde29c2358ca1714060b8452f407b8c2201ea2f8c94d0a72504a2dfc3cd0aca558a2dec7631df514362c38daa898b0f84a71448baad2194a22ec3bb0ae24c6a047c3632825016623790d080531d34ab58059005209b47f04029aad61d343a58c11087e00a402c91c5011e090c25d8f3b087e00bc7c2903f1fc2473487987cb1f8a4324937408f8486406c7eb8f2f21e612ec7df8f7d005a47343fd926e80b31cdc3a6874b182255ac0148059044610fc809903f204e023c79d91cf097649ac7c2408f848609bc7e2803b239e53947d34059848610fc26691c504de09b48e78fe1202640fc7e28fa700760cd4030926f0ff220dc8c3822520760ae42648f84805355ac21f8c110e961d34014845d0916131481f8fe104da43cc79d8fc5239e3e9c047811f00b2013c7198f96898b090c21f902f1fba09b48798f3727a63f048e7808f24de3e9c02587ff00b251b4949448b8e9a3bac3a6874b0052117481f848b087e473c7d380612ad6090c60883710e6e038479d90271f8a014494384ff0b7a047c181830f04423e5c147850d23921314048903a8b7b0cd41b788210b7e20dc2de448b98221d3421f91cf1f4e0cd4ab5824306e21cdc18685f1091610ac27f836f0b7f208c410889f106e16fa245c02721b111763a68eec80670cd44ae4029887e0dc430d874d24fa12ec245802907220e243b2839b0ece385425c85dd29fa3bfc0f781f1092a0ac47308e8705a63be414d82bf125d00a624584bb087e473c93e8c110e9a11747218e13096e023c742802900663702014c0291b2912de0278493808a06a222ec43f0926023c22e449381c210fc8e79180891712ec21f91cf24fa1d2c3a68ded1ee637ac7a88f4501c20174783848b1ebe43cc0478f59009e044c7198f4a891749f43a68c11087e473c7a88deb0e963dcc6f6956b04861cdc111833508ba009c02890d91eb1117625b91cf06e21d2c30d874d085610a422e84930916144483090df003e12e435847d78fae2012ab5c43f2ad30dc430d864ea4d700bc7f08d951f4d471679d90130886409a358c575239641842a5855509e61ac49358393071a0d3c3c987349f073db40888f82911f016c126807c8d93120401a888f238916fe36485bf04554b4e14b8038a12b10042824fbd86263e321b8c5fb0c861d2c1b88fbd269e2c2a7dec74d0bf2404c9698fbd080a30443a585fb0e9a190c322909517c6473c8dc8fa7066a3f8284ac737066240fc86c8fc49f7b0dc432285fb25a64a246034c118e9a3ff21b8c64506e24b4c5ee48cf919e4c4a1b8c74d0e9617ec2fc83711822146c0d39094982319142fc874b0a36058455d43718e9a1d2c32185fb0bea17e432283711f7a3044ab48d29180e0d9c7fe55698d8e40fa7ded31d0f9250eca10877b2ad234846618c3d1a2a2fac694840103f23ef2ab4cb0b157655ac1b39569202555ae7f68fb52ad207e46248401188d55a666c840119a530463a6864506e2350c6088ffd06ce0d846708d0f05ea47ac6a18c1105c23162a98c5870b5243e46e24fd38aa6151428a4f29989219bc6aa4f1f8a9616da533cf1f14ce133c5384f1f89aa134c6a54bb9aa622ee2789cfd31e263ca41238f1e9fa73f4c12e82511f613f4e7dc82491fa5559e2c287fcaacb15d428a50959ffa42547e2437186e24b4e3a685fb1ffa095c7e2509584ba3cea209c3b125a50dc63a6874b0c8617ec2fa85f90c8a5594ab383ef0bbe1cdc5fc90130826301c2028fc5207e3ff436383708827404c23c84ff1f8a40fc7fe803b24de42542095567980640e47e2903f1ffa19bc1868bbd0bde2f721b8c37124dd5596322874b0bea1d3460883b50ef94dbe2b69060a3a34dbc342876723a1558e1d3894d1e3a21ac43a905d0f8a4a8439d83f0aac30bd493648ad915a4a8246fc2f911bd557e36d9522a88b1e5ca2243418f460d02aaec3e90f1d556e33b926aaab319f43718782aaaf0f5c974544b8746512aaaac5830b4d554e1ea8f1ca1630f9c858533b8af24ceaa10c3bf2841374e1dc8dd2a7ab04049ea52678d3a499aaa8c3990056199c1c382aea7a700b47e04de98afe37a22f9d3d30be536ae2b28daaa8cb0f4463752ef836251926e7c3c91b9d4a5e2c292ef0b4d3ce62fc92969e5b3cb42208f38aa9f0c9c8d58324aa9b2bdc9b28b36aa970eb43b849878ac6) (ReplayFast.packedGroup 6 0x4c40488081072e15540f7804300ce3b642f0803508f61b2403e80571bbd01f6601869107360e44167841719260af441e40358bc2019c348839b07220e5c2aa803500ae0b3c6fe841700f639a202bc123014e452c0128151034a051a01ac66707360e241578dd708fe0a6462340039d8a00d40018e4100ae36e2001ce41006a3b14048808107360e4403e8851000639d203ece41049a220473a4035806a381c76240578102179201acec5006a199c04080570086019c22c94e90256025c2dc95270439015e762860d006a1784048808107360e4402b8dad04ca18dc43e883700fa2144734407d85760ba202bcec5006a02442f086c90c5a02049a491d310fa224402b807d056a0aec20b8dd080fb18346fb803480af0244316934923a621f44488ec50c1a00d432b808100ae1a5c15a82bb082e369202bc08101223b1401a91d3005e1a44442917900ae280c089887d1122183432b839b07221a5c25d90bd057620ea02bc39b07220434093888f00fa0b3c02b883b882e37d2317c83b111d00d67208ed9097202041cd8391006a2144040824f04ca36942f2c459026a53a201ac035012202041cd839103de3acc75b86011d0a38cc73482cb0c5e0aec44e8bc900b611646d64035812207bc01a8c110c023a1431c403590fe427c2f2809101022fe422c8edd0c0218d401a8479005e103a440c08107360e44428d0bd082d20f6704824f1be918d63b38761291d18c63b087630f4d10fe5fd8bf50d8e2f6a100c2512329025e1cd8389012d04c604085590a8e129c6cf84a4812f04c41574091887e02441008db50102010c03394e9073615641c881ef0c6205d425c812b059e02bc20b80250c6a494c8bb84df2196025a31ac08107360e2410c821f0c020aba318c0910c62231c048863101020e440f78df30c0e3704742862321062574738824f05762f3a318c0811c820e6c1c881ef1d62181c6e08e850c4639d477982cb05762f3c1258e968403024472082011d620afe72081ef0c0e3a1473a80811be609346f14201812210fc22382010c62099415f46319d5a37ac2a781ef0a8e1d9c2ac839d0c0e22e4774462f8e7a3a2a15fc08103de3ab46f986071b82432c1478e850c16188c23c82bf1dc23704305863500b6432c23c80811be60a3c43f887d111620dc70691af1cc2368c6d542bf9b2a39ec32b888120a10806048843f0ece15641ce854f0a8e07bc2ef86310bc218bc74288b91b2a3ab40408391072e490494382010dc20d447498ee9066e2f92048c1ef0eca1d9c41e85dd0c46182c2a785470ab20e7445c8e85041e110422285e5087e02041cd83910ec602446d88da51b7e36f421b84bb05a6365c15f824f1bf62f345ea88370df247f2094cdbd1b4a0e6c1c882cb049e04a2048c1ef0eca1d9c2ee86231d0a020402194e9043a0a3c0868ec51dc204ac7028e71049e017c048483d841e11141ff843f118e20f40338db4907b20f40218db4907b172421e84bb0c0236d42dcc081073615641c481ef02ea02bc157802524a60862107ce411db104a615d8bc6810304a4721826b010218ac6e08ead1db211146da408190a220f42dc8d931c8609ac12181ef1d0a18043028209041e02044528ec90226382a452c10d0ab2151c08c8113114a12946ed91551c0122966e388a5097637e26e3c4bb1c212296017873f0c7621fc84f8dc708f2377c8aa8e048103090c721826b1b2607bc74286051db23a4c0409179110a385431d4851907a16e46c98e4304d6090c0f78ea51d163ac474286051d761cfc31d888522f2020408984bb1bf920f672181ef114916e672181ef0b72181474245b99b26390c13581ef0b7220f43158dc11d0a177c121811f10a2135c040847b22f24a9c7584851a53e214273bc02f243122963038e84907b20f42dc8d9304863a1c3008e991cee2292743ce4303de3a163b387652a5d20f6721826b0ece1d940f78eef0c563a122dccd931c8609ac3b3876503de182c6e085b9107a3a14777483d8486390c1358d930c1637040f785b90ece1d9408f883d1d0b18042ee483d9d3220f477b45b9848616e44e6ce8b1d623aec08f883d8e7e18ec4429179139916e62dc8829805e11ec207883d1052047c26b4d93825236d201ac7670ec24f2434282a708f2364c01a8dc69d071d943b186290e5539de08f927e9cdb1d943b193a49cc337ec8c38ecd09923802100c5e10bc63bdc6d18ed08007016c25c84bb1de6382430a91870226202410091790005378e1478dc10c0e016c3118ef31cc2378c9418ec9023e0242730cdc10c463bcc147805b02320242721c12904f239060f78e409a2f1d8c3d38cf783c61ea2672ccf719ca32ec1af8d169c8317ec71dc7670eca50f2719c7670ab20e742a7854711723afa70ac73f1dc9384e30e82789c1712ec7044dab8976382a6cace6d1cd2368c73b495d9d5a3b843118dc0910f1c0c74f8e83066a3902094c7670ab20e742a7854703de09a44ae8dab034a04a431388b91b82180446384b9110e3a4a463cead08823b12443ce711c723b8476e861123660aec463412984d20e5c1c881a5069e36ac4ae843f0086090c1cd854f0aaa07bc033853323ae0b2c44395330252069c0a38025014e36547388e931dd23b846ef8337057604745104887887e019c2a785550a66475c21e85c90c160e6c2ac83970976)) (q (ReplayFast.packedGroup 6 0x3b9475686032356025c24b83251c4a3b74158887106160a6c5d8402d80060e5c1c486b9064e18b413b805b072200b46d0830d1822473c1a78d9d066a2f5a016c003072e0e2435c832700b6393c016835124de04b43fc91cf106e46cc71c443f862618b4001813504ee016c5fc430f9c2a3a4a0f6c6110fcd04d61898eed026a0114001862d04e61d843b18067013e07840f6413587220e5c7768313034a0d3c001862d04e6016c3b3839b07121d8409a843f061e231c0ba82a927b237345de443f8e9239b2187c76317fa0e441cb834f17c2153c2aa8533110e2fda09ac391072e0c4c0d2834f000618b4139805b0712151c3b08555064e145409a8be1087e3a7473f83351c7d04d600183130c5a09cc02d88c700ce0c3c0208134861f000c1cb8389064e0c3c5ee46ed8eca151c3b085550dda1a3c301851686a3382c749412d872e0e441a88e931ce204b47744c119b7e000c6d08da907220e5c6d28351025b091c09643139db20c4c3b087651dda309460880030ece0e6c1c48d171bf238242fa82ab000638047498e4f1c1a384614b8edc9c1b2ec4705c30d1dc938060018e011b52095c6d04e098eca1d9c6fc8e3b0baa193a700c00304b209847244df9a9e2380268bc7611a2e3bb2612c0030ece1d941c48397064e54043a78c250bba187c1388652984b1754a9a43139db23bb42a78391072e15540d281a7062600fc09791f9069e37e4299918e98231d3ca06431380060e5c1c483251dda1d9c1cd85590a8e1d843b18555055238346e68e091c16118428b8c110bee0c3c6108c2508023ab2187c0030626392472d830f1c3130463b0876500060e5c1c483250aaa151c28b86f31822309c189ce2b061a0c4c70e4e0d8bea1a1a705c5470aaa153c2ac909707360e2400182a91dda1d843b18dcd1592382625684ab0bf2011421585b526fe1462703c61f04da4ada700c641238137e63a68df89bcf36d42238ec49b9b000c6f38dcd1ca9379e14b82951bcd37f6001839b07120aa48d28bcc9b9b0a646e641338266037a6fcc7650ec64c2a6fbc2af0556029c8604df59bae0aaa034c3e105060bd4834919303665544a01802500d250b26f5c3df279d378e1c983850649377e1b8864e819302fc0644ddb8c02204a6ebc815000d3746355947288ff1c7c750447d88fa11fc7b4847b1ecd11fe23f8481200d11f680f8f6f08fa4042271c4e308c9371e0af93088be30e8c1ad85f09b831b6c9a74011912a0042018c6130a7a196428285030d2e04e43548893232e1ed42f48031090936f617987ea9b731be49894bb78dee2eda6d6c7af10c136ae9ae82bd252d164e2c9878c9b471e8c22f4d9781960aa26cac3b12815364e2c286068bc3178496347f18f361fc26c0c7a30f91353e2b2954a848b09147d74c118006393a607c7bf0ee52f361cd8bcc981b545c7e04bfb9f5609347874bf5852e3d625f2c3d11c611ce65f28739208a1cec80047398e721cfc8024be5a006413c39e904297b70f7ca3e4bcd80060aaa5d4d015201927361dd9318925f0f7c497495d80060e6c1c482aa925f0ed49c648498b4a212443745398a720fc212dc3eb05a1049e12d812691734d841a748a78006490a452c3e31c9922760b08e9491370bd44204891a0ca4e1a447c57d019a06da41dc3cd107522162bf813311030f040db4851875e4bfa420c6db07760ca241ec2f507ca4ea241dc3a328925132414c7af03ed1f761ec834e8fa7081419546c9879a3c7231cc3af295d18d6435862fa0ba380a311c7ad0ea5181e26985a88bd71b8472845e58f460ed41fb45e1a1f2168a10fc26f043d16e63798758848b096c1228fde8b5f0f6c893450f87b6420a078c89b0fba03c2280c1a51f4112563a480e285870f941614459852a3dba09ac135013d10962cb855c881f068c28d42e98b0e0f3ca7342bf85ea0edc98441ed83be1eb20f5c1eb03da0dfa10ec65b0cbe0b3a107c5c90ba21a22098c6e72ac104a60948b468257145c9788518825318cc5d4412784ae3fca04bc4950bfa1094287850b0eea4744342868b0b5e197c2cd82b307623772048c65b289e1a12040cd81181a18cc6a7407d852e095c88d402f8c4e45f2001c0031b82189c017407b9bd63ba2017c02f0102000c920820f0c5a43847748deb012e303a017c02f0006181c890405b849e098c732402f8006370430380810ece15641ce854f0722151c1cb81ef005e36a47208e851172188c6dc8da506a236fc19b8128806b134c6b1402f80060afc03a80031b8218b4218809101024d245fc400383de00bc74285df00fa390401a80030122016c4148eb080b701f401a80030122016c73b88410fa60994958405b800607bc0178e850c0a390401a809104ca2732017c07d1c8200d40018091005e17840938e6900f6016c6fe88a709923ada093c00300fa024401a8e41005e39dc84f887f04ca18e2017ceb11cea00bc2f5847b023e18bc20740359c8200d403ecedd00061334098863480af188c2ee4035806a015c76c8ead03de01f474286051dca07bc03e8e850c0a15542a38515000611ec26681311aaa14040d38e24812f098c749407d800611ec26681310122020403e8e71049e18442f0863710fa20dc264892e80fb39ec1278c0280af015c0014035800600d402bcdad08f6133409880812692300a01ac003099a) (q (ReplayFast.packedGroup 6 0xf6c1d783f702d21274153924e893b0f6c1d7816905da01ec83490670506415431e8fd10f060124838857f03be12720b4c2ed07b601ec83383af20ee0a0c0b48767a0aa084c02488de893b452c5b993be82d30bb41ed8283075e01ec24e80c501aa05a47fc449d82ae0bb4153832b0bfa0f6c03d828323261a1432d821d0be60494068849d03c61dba24ec1e313a10bb603d906907b6419c14183af20da0aa410882ed1d5e04049df4319a372143a176c3af05060aa41ed807b24b618047659077278a22bc035850e82af0a0c03d83af07b6055c8989551073d055e03d83db05060ebc0ab905506320e7c0ebc81502d301b403982c882af01ec333802b20d20f6c0da828302ae172434082ed059205a411f81df16e505a60ab85f5034e38f20abc3db00f6199c0159067075e41dc02388de80f70f6c1d783f7072e1d843b2839b0ece000c0168327064a01ec5e682a90bfa055c3758eb90e9e1a1424e942482af0ebc1cb8003064a0f6c1cd807b055206d4a018327179a17f41fb87670eca1d843b186e102b617cc89d87a703ae015c47992ab120901ee0f183af072e000c19283270ece0e6c3b287610ec60f6c1fb815700f60b3c164913b0dbe1e9a0abc397075e000c19383250ece1d843b183db07ee1e9c9bf93d90dbe37345ee8bd702d2055c5f081f116f92f861cd8be123320b225f0c7670eca0e6c89d9199059d2f7600187670eca09cca2d82310bb92f5e55881a726912df6122892496e7006c00980da88c7118c0e0496d8bd6432c944496b84d24ada2f3c28b2ab502d626f91e880232dcc05a81dd1a0a076c676896d05be0b941738c7318622f8c14193d500220ef41548d11040e0f342c285e716fa25ac8cc8025045e0b34348932d119a1fd40e1808909723c0a4b5cb7d12d633ec0a88e94976315fc0a881b68bcf0a0c154820727aa04241f382cf090a4bbc2f3476b89aa16aa05ac0b503ba34140ed8ced0aca158c6878cfb019a1dac52740b583b633b405a8c3105ca2dce0ec8a4e816b076c67681cb16fa0f2c0da81dd1a0a032c74a8a4f19f60b7c2698c73298600440728d11016a1a44718496b83ba34142b184d318e6161c0ed8ced079616a4a61886901ca4c3c4628d110f121a4405a48c78802112a450c5f72145221e35288ae90ff12243c848718b06125a0ccc4f9033214ca426c7230e3a17723f3c587233505ae1e0857f02d64d7a3dfc46f078215fc341907101ae39bc5dd90928ed70b7c1728c7318621d6e3418e6a8e671614398c5610f7e380a395c7130d960a9430544858506121231dc283215e121616490751bb60aa2018c28301820404994401185061a941f48763059e041c08084850ec60fa414186a5059e041c080863b01ca0ef40d6930d149e42c45be90a9196e00c43958e9520ba33ec0088d050f321e7468794a11a191cae1e587ef1062070c9c3858706d234143ce8d0c8c770e8c65b8af3090b1a54a6740f181e21a5a05acc73115e33b414182cf07ce2df4166811705ce044c5f1858d0ac616a443488c51b8a1bdc82c85ad02e6043423c85a1002237546818db91a1a1d5c1368f3a8023161c1f784d30ac6168408684790b52530c43480e501d60b9482c88c518e630c42d68173261e34449968dc500221a4437b8dd51a050046269858b0ac616a4434905919da0f2c0e08177298603ac07480e710d6214c42388c50b4206ac4b7896b0ebe1e149968dc50f5a1ebc30986ff0a4648cc23480110d2e33fc44991970f6a02d42058af3090a0f04333885a8c43105467a460b8b2e1e322f3c02523321cca018c76328ae468a008c46b08d21c0401886970812004222dc6c106d222b2152c69f08b50a7e14f82a5073d178e30d86b30bb9156693786a90ff22284383454f8b36442204ac095011600922a3c5d105ea174c2e48e4689af0efca4b9421214219e42ee44898c42122485043338e2a31c2179c6192279015e32d8056827704ec19982f30fc6060a24bc5610b4d10fe2c683d720b223143e8878901ca1a4460a43d19ffa410419b8fe086a30e5c3b0838900060c9437943138312064c064430f8b0e539a14dc6ab0e921cc2149c59b08ea1a64265421f8e62484c395420380963ae421686030f0504d6022806708aa10f48908085085104b60269244812f010c10f407d8aca1614607407b808e49e202dc045084d00b618980031c9e3a4c6c7807b00b600b40f8862d07121d6c3b08763072e3a1445d85ff0c063b74193830f1dca0d446668ccb19921dac3aa871b0dee473c8538cb11c720c7471a83d106662dcc61082931b8901ee02d802d03e20c4c0018e4f1d263ab412f8e8500f6213443f91d31dc212e42648ec51c0a045c31d84d7061e11ec2fe8edc80f7000c727803b1d26097c2f390c90072080c1a885fd1c21016e016831300f6231c25c8e9300b61ae418785e30006393c7568ee104be00ec30690cd24dd01ee189802d00b61ae4001839707120c9c0f88e4f06a23a142ff8edd1bfa0a5c613405b9d2607c40018e4f1dca179c02d88c71d5a3a1425c803b097617f47708e051dba183432b92251126432403e405b8006393c12f85e703e21d9c3b2860323561774712860b0c52445403d90cc805b0c4c3168eed0006016c09a8277087e379c7388e93005a36d4001839b0ab20e741c4854f0a8e0e5c2aa84451c9e) (ReplayFast.packedGroup 6 0x229a1a1c34906860e7a3d9c13900ba1eca604c77500fd301617d93328e1f1c3c17e835297fb13cc02c4bfb86e25052248c1ad0b2e13c42488e1e97f31d4c014875897eb0f04a8a4be1955a380c5524bdd83624c14aa84127824e3f0231dc3e105060b2411b8761077e18ec98281b1285518ee1df876107c20a0caa890e50c752f361b4835c936f165c4db4bc18e36506a4a0c3a312810d463b28350853f000c14f47dd879e1f72579c5851b7104b6001812c936f065ca3c499b800638b22f1c003248914362b6850c83eb07d42f149938aee2f320ccc5990331262e1ec90da930f15b496a4131877604c24c2c57b2ab124461c6891092d3004457943338f3a0cca04bc5fb012d256633d8e8c92a3034496f49458c523b7a177c38b05dd25061ad936a927b0ee49fe493987c24f1a499c59525c524c61f4937a925753b475e492787ca51ea2eac5f5293d10ee2ea843a924b17d4a6e491b87ca4e2a488c39b2231241e55d87a503b2280a480c4df010a06cc0d884390192009420f911c91fb165c87b85e7109923ee23784df1c6d23de1da83df10fd23d617e86b691e713545fc487f8f3621fc3f848ef8ec252ca3d2c5630f4a300a473c79700a91e962b087a5180d236e4d5882e8f4b1e940ed8aba8f4b176c44e8aba8bb72fac1728bbc8bb31b641e0816110b6392c28d91a505a9173e2b285cf140e15846048c05157e076c0b08bef1d2a0b945e042d187be1e7c16843b3885e0eca2e7c56503b22afa29cd2891be617aa1aec5390b4d07ce1df868325b9036606c8f8905723f9a0f8c1db120107be3b09492804724f400cc023003100ce1f4839e803324040f981ef077a0aa406b8d1d0bb2173c342801911cd008e0f981ef12020ef46cb401f9b921f4200cc019021a1d841ae83bf003e41dc61080ec803f043401183f3003e076c5f0402380460f9c0194023803217642ea85cf0bb600cc1f09087003204340f2891b06ba008c46d87a503e20d7401187a50bb217542e785db0ac6261c4778e1f085e53f20f8c58703e216a44349059118a1f2c4db48dd81d6530a3d2c35d0f4a0f7ca3f47a586ba0efc00c810d0ec207cc0fa80ed073e0fa4019c97f05be2542011c3bf03e607bc34180d7056100660ee810d00322f8446e4019821a1e9400c802311ba00cc60a80da91df25a44cd891125ca262a46ec1f303de007c5ee8032803f07cc0f783b50552007a46dc4d3132523661f58713221a235e2648ea891ab1e7416848d186b622e61d38e810ee122b62b486bf115922462b283a706d2224442548b18aca5354440d0992aa91f760bd939e8f971f449f1932c8e8b417499a450d8b1e16da1fac5650b4d0f762c28788876700b404243a18ec602121aec10d003e00ca16ac57f11010a561f888b10e8909fe00f8bfd006725fc60788e6803f07d40f7801f070200cc192827f003e0f6c0ef82950f96236214ac927124a0b6446a427f834e53c2019c01f07ba00cc0ed88f28067007c1ed83df006625144ac82d512562ff416c88ee8067077c14a801f07b2076c13f803312660b6446e427f92620b6446d403383be1d7c0d5801f078a0bc413f87ef1b0600cc46b427f803e0f1413f88f6852b007c1ed81db11f5036615e82bb1eed00ce17881ab0ebe09fc3f78d8303be234200fc01f127a077c0ed85cf0ec2176400c802301b21a1c6e6401f83e607d400f83b50529007e49e835d006607cc00f81f5073e06b41d0800680670fd41d9835d00660e840f7829917e90e8600c8023025e03621aec03306ba53c41d0892503be1f2c46b43a1a9e20ecc00c802312520a641d081df01b10e860f881ef052e2fec1258f5286bb07cc0fa8295873e077c6124033805641dc01983af052a0fd41d0850d03be07bc46b81a503f21f7446e835d1f75143614a81ef03e217642e786871e250e860ef88da852b0e8472f8294874307c40f78271052b077c46a4033805641dc01994f10f9624a2019c3b300661f2c47a403391fa0ecc1d783a103de00cc08e8fc1052a078c0e9850c80670064011810d01b207c40fa81ef013a22e40f181a5034e00cc59584d5130900ce0f881ef1f823d6c7b08f4d00663d1a47ec3b30032008c08680d9075e0e840f881f503de133463881a5034e22e40f181d311fa3d5c7ae8f631e9e00cc7a448fd83e207bc28682951f623ee47cc833511f914364a089390a1a241a638c5d90b9e1a1a019c30b0065309600c801f004606b406c8006984307cc0fa83b11a3a541c1cf4c158d060efc68e4c118852145a607c2e512792ff604c94f08fbb07c40fa87dc97ef19243aa4be18032008c06c845f280d2f761df82a897af065c28f4bcd8db241825bec7a10ae246fa4e8c597290524163d790a0902b1c9c8d147cb85c624f23b3c7230c15183e1f08283059e06b41de839f05f60bf424280c101a2009224ec093040e09c2176c6e724a9075e11690da82d33c0c7808f0902323d020abc7cb142d01ee03d955107b60a0c1d7839502ae075c192407b80f60f6c14183af20ee419c176876707b60ebc1fb815705da0a9c195877505063b2c2fe807b20ce05a42d09395093a464c2f980d52722183c83486850f4e1744a868e3d24ea468c21793de8c1f17f41ed83af07ee1dd43a786851c7a1744a86449d814e0a9c19585fd0eea0a0c32d860f16763fe20b4c2ed02ae)))) (q (q (ReplayFast.packedGroup 6 0x1c140e7484985a22602406c9a905a2260a3f2c9b510aa1f9440681d911c920361fc81cd923a073447447e5934e1c4c8d182df12a51bf60be89030a7e1bf44de470587fa0fec0d5858724651bf642a89b10ce70fe42e1c1cb124514fe29f89b9134e149e6f88527263914fe3cb89b88a4f17f439543f98b0e23da1bdc3eb221905f648189470a7e265429f81d911d2160c0be84d30ac60dec0b080ef07f20ff41fd85a51d563a9c918437b8ac60fe41fd884905a905f61bd880d03b6251c2c1817d0dfa22020bec583101a1d740be897509a60ff41fd81cb0b4a243c43481ab101d05f62c185c5001e002c1fe85c10b76170c1d386fd05ca0fd41bb886910d6215c82e94090a4e53543b982df0e760ce40be87e30fca1fa44458895115219cc38284d30d2e544a1bdc85507f20ff44768999135e134c2c1856306f605240b0918d13450dee42a89af0ac6160c26983f907fa0fec42c85a510d221ac42b88472812120c37b80b712860ef40db85790396268c1bd892090b321544d785630b06134c1fc83fb1091203642a85650ad6263a2b3c855101a267c2b3898e901b15842b189888dfb1d741bc453f83b223ac29f8583101a23dc37e88ed113a250c0ed82e51305203637e889d03b622040e58859121d1bf637e880d1103072c469480d8dfa39a429f86fd101a15940ed81cb121e3944485920110b30b94484480d8396248237ec53f0b060fe41fe880d134623b42b086fd12e20dec48c86f712ce50241dc815f25fe220442c49198ac206ac2c183f907fa0dec37b94091c5621643af8853137a140c38a86c313750dee2b081ab0b060dec3af89bd0b4e21a482c87e72346255a1bdc56106f520360d58583101923de0d5880d87f60ff43ae8565101a21ac1fa453f90aa23944d788f7039624640d5893b133e14fc4b1493b90aa076c44e897b05ca24ea47bc8550b1623da29fc75d07f20ff41fd85690d8e14fa475c1db11d6251e42a89ac91ef072c48c48eb930223ac4a3858307f20ff44d089b90ac223dc24b89b310d61e5c4298e4f1be1251e2c1875f134215841bc893f83962472475c89d0bb2251c72688eb05ca24fa4a3c8e9113a39ac17289469cd7166c16f8e3312a539a60e5891491ef160c1fc83fd0ac2125c734837710d61ceca7948818d7253ca1bdc5831cd50de61fe83fb035648ca1bbc3fd07f6169c1bd886906f20ddc407437d8aca2204425437b87fa0fec1ae837b06fa48ca43fc57711ed10b62cd887e84071eb40fb40ef878215fc10182d5009e03bc21685ff17e9258e3b789629cd70ff41fd9232909302c442484829cd30ff4a04909b10e139963cc90a89c570ff471541cf839e245a730c46f249a13c40d981b10872397e4bf8025083e145a72dc6e720e1395621489869ca30fe41fe8e030d8e4492715ce2b25211fde4d989a10fee26d2726c3cd1c99393e35c85029c9b0ff42c486f927724ba242fc6b90ee6199c72b485d874e4e1a3fbc3f907fa1afc2b491250aa11bf61fe817b0a4e217c3fb8e5c8a531bf41e7817b0a5121560ee89028a6b14d442e95568a7f215429f4e49875e44fa723c6270269390e17a91e10e3249a2720c6b92a95360e82e94d48393360c0e44e3f853a037271dd0011e7a09447f14e3987c208b4165839324512f863b9856b0ad2356a54ecbe11539007e82c88c5003d38ce23783c1130a05ac0d685770ec215745fe8dbf0bce13d413f8d9727d210ea716c2052565006621b8579035a10bc21c802d249a11d423b80189c570fec1fe880c8a6b14dc29a86f90a4938962ba86d91fa614549d384f389e6387633b827e9c3315c43c14e15848e45022f7c641040a415449285ef050e1b3c13f4e1187c24ce2706c5631b2521fe1ef83b50af621fa705d2410dc24a1a704d0710f5909267048f2504923ed2704c24704a23c4260ac38b20f1164e3ce8592844b0ae402f82248cbb17f432e827e8033006460a4c0f8032303a31dc0190c752f7600c8bdc90ff006443f48f7803223da47ec01911f9240600c8900812b006404a431380320c4a152c0190549213600c884c80af006402b44898032122226bc01909ad1cae00c872a8c1f006430745478032151a034c01900d137de00c8df681930064064447f803211fa017c019005d237e00c88de898b00642624e0580323c9a700c01929bd37f600c94da9bf30064a5b4de9803245726f3c01928891b3600c86cc9bb70064a424dcd80324792493c019124d372600c94888f0300643c049458032251249cc019127136fe00c93c49b7300647504db5803250626d4c0192711369600c90ba926700644994da180324b9a6cec01926a1254600c89509237006448d4d97803246626c7c0192259360e00c90fa9a3b00649464d1780323a42228c01908a1343600c8de88e33006438c4cf5803248da4bfc019216524a600c93668bbb00649824559803245f21a5c019220d09fe00c85dc804b006401241f18e761562011c34b0efd00660f8897f00320b8401140199252006413f4ba9a01a2ea481584451e6d332646290590b1a33240e04ccd8aca42ac7014ccba0b223149fb8cc9a5f63712658c3e703dd31c60d382d4984b082471a4c158d9a3052288cdf3009a146a175c51108460baa610c22f020e0b3260ac579216a4182607c7a3076a1e02453c57b0f050d2603280430c0a) (ReplayFast.packedGroup 6 0x22347068869118a37144769069110a245a476cd5d1c1a21d43e28b9f1a62336c1d188ed07e251c41ad8d02910b15fc0af86db2abe535c16a46ef8dde2c9243bc60505611bbe14d8a83110a21dc48a413d925a0fa41e081ad0ec24eec3cb89231be24c7436586d7041e36e476a86ef027a0c04a8c82d492470f043cb8df10ef61e043658922924324848d84935845a53ea442ca83122a34c414d81cb12261d6c5cf8d5d0ac62212496c7972842135ca4b89239b721c44aae492189b6253a441c7971105247e152845282b313d40ac491d8cfe19e413f48778a2621da14dc29b1af9246669b8d3319d1245648a8c50922f35fc6bd8d0285370a6c0ee8b2491db23b4698491392262a0a14dcb2503b6245c14d81e490930d1435993d68537245c5418913122a314469883a705ce35e45cf8c0b0aca0f2c2c3829b1afe2124a388cdb12d20d6c1ae429b80620fa46f0930f234e1a9485491a3020e25a414d90830f621bdc3a6822328ba2504a7f8cda922f072c592491585ca34c2489cca305be34c2303c7e720b221a42c385630c0d122e3a9848b0eb116ee2dd9372902f063c40b871526791ece3d991ae921f1a04375490d8ec611bc8d1859b264a15722e3c7bb0b8d242e2b285a92132218a484c3b7035e0bd40c783e3243e47c47008e4284cf099c9f64903840a09dc3a7832a91ef0eb444547c78b0e1f1c3f348f187fe113a335c6570c261aa433588ef8d2e225440c48ed85ce302a475c76521c922361e683cb17411ece4468818800b00143d9400d800a003240cc0051031171e00285c691d300148cb47bb800a1eea3dac0050f69239625792fd21891f7e25788e5218904863e887df0241047608e8f4491cb2f9c97e48e3a03e53b480348e18b6a404a46bc79d2151087e765821e90ef134c6ae485f90be1dc2334c005075a0f5c2b285a91c6221a443588c520ba3714aa587730d52184c2f4866910ed0b0e11682c301ca4562469c8691c1922f64d588689153166c45446ad8f2e508445444fd8af641c423786830aba1ab490d91e921d2180c869801709f922a63c8870b1b410ace22f82b320e1222e9689099092d2216a1394c29107136426b488184260c9a43fc86907e9144e2bf868320e211bc3df80d71d2a144c256433b87ae1d7c0d59059118a0cec3f54879804a4514994421984324b14288485985ea48a242ac3a72592414c047415982b24f6a424c3bd040a38d4141869520da057c195832507160bdc17c85fd2556204c2f948458b3621fa406d32d0fa24fdc6e2869101ca05cc37b84e28fef1ae4ab047e58dc221422a7c3df0b36153c6d08bfb0f211f8638b870d04fd1e3626f91b08e571ae497f470988de39ca382c4f721dd1bf633f87828ce711d433c88788c6f06444e845c58aea39822e1c0ab004917063d881f68a7f166c29f45bb81260b1404480248acf136c75a45278e26142646b841089c7153471b44918f2e149a244c3c105aa2ec40e6c15d004905f61e0817d1776073416a445b832a034c1fec1a305a90fee04580d318e10e863b081ad0afe11bc2ae84f909ee0f042178437087234345dd80d305aa424c0af85fd0de1034e06180d300490de63c5848886ef17dc2fa8bf4827f10e401241258b3615fc3b081ad0f2e379c6f8931d09b2135c07786cb0dae1974152872b0aba1e3427e874b0042005c00e813f05aa03744428125025e138ca9443158b0e15940e7c3cb2a55003e8918508800b240c0028947001e15943af8705127d05f602791ab25fa2fd2007c00f000a251c481817d0ebe06b40ed81cb12f2243c38285630ac225d41d98976801f251c002875f120605f40e581d9039e0c5400781611346245447087050ace0b943df8934862b245c471899d0e0a158c4c6889d05ca24da007c75f035a0de400789210e0a158c1d98998801f0de42c281ad0ec2002c4c9800f06ee158c2dd858506ee158c27885c107464e1c18a882e86f31d7c48a83a10e09003e3b0875f035a0de438285630742002c2e08369001d0e8647085671d2a0b9449a4379922a247c00583691215073e2c2875f0ac20de448e41cd9d722fd2002c005128d05b62bf9060800b073c00289b2801f02144cb4005800a15844d080050ac6265422d8903000a073c0be81cd11de003a0a7c7610922058416a400f8ac2158c0d689bd13320e844d140059206076c0028980801715fc27886e702da1462002c45b120617142e1800506ee161c49f400586c60c0c48181cb02be00149d1890c800b05f4007800b000a0ff41fd81ab0b0e0f2c9ad923303061f8c3f0814f1c45170e2e1836306da25cc49682f5039607640cb892311e2369c9ae80eb12b5170e1bb85870b8517162e283770b0e24740e589028b8b0da44b2445b82fa269a0e6c1cd134d0fe61e3835c839b251c339894707f2116c0e645bb810a244a22dc45b0396076c487445b88b6072c48f445b928e06b422d85bb06c6171439383e5032e49a40e5890a8b8b072c48645bb8ec61da42dd8835105a16ac26987f7010a26522e0c961010a257a2ddc3a707de165c3b4808f07e20f142dd872712dd16ee42a853f8f621e4222dc5650b8a17042dd86c108b60da442588b90e1222f446088450f8220b444187470b560b9c26a8636839f240c0be88550a7e1bf43f2880d039e2694168897a839f1d742b2884912f2)) (q (ReplayFast.packedGroup 6 0x113c27885791d46231e2178f42889f112490088c7134a113c4d488691c1a234c63c49a98b42416446287d127ee3714763932c889f112422788c7134a494c90081ad0d2a26f443489a8937b34744bd444f8892231c4d283d70b0a169c9cd935b1e3a21a407581730dee4164462844f19024b1c63782f5199226364ab8416889f494c34a898c84c7098c227499f85be324a4bdd059118a25ea463c8c7089225340af83bd10d2267c0db85430a8237924cfc0c124a626624c6d25f12f746e43e548c78892072c9008303118e22144bd898d1c1a0b7c5b3498d931a267a4bdd2530d2a0b9c5a3469585061a52463c1cb129a21ac82e89b1118e25ec4cfc2df16d5231e43488c52a3e1bdc92982831372231c34ad06d11ba1a544cf49b9832e497a4d8d25302be0b544d3c0c11333034409f48dd840a02249a548c790d2231417395028893112446384890ac215944c08d771a5e0b7c3ad8ca0918f12242248d450892231c16f8caa918f231c22488dd0eb6338c6b98d8d132725bc70148dd918e112446e844919c5237614188dc92df22dc4609059105a0c5246ec5870746359c26994c30b520b9c072887518261f143ec938706b625a2463c4491097072c5d6453d8e36112e0cb933c8893122422585610aca25bc224853d0f7e35c229ec5630ac216846ab8ccf1ab2060416f882f192223144da8cf8889712240e581ad0b2a112c2be80d71d2a11bc0ae8151137210e42178437004a451401680af0aba132425d84f712b2252ca45444b8a7a11244b785a11096231c4c988dd08964d7435c80eb132a16fc63648dd98d22374667444b8b0a125c9ae886b10de03ac42388531086319c269842f0896319246ec4d311b9231e16f8c95193a134c6c994c310de044c421842f118e322a425c53d089225bc141884b132626642c289a7074e215443f888b030a0f8465949a799aa364c4349365030a0f8465c4999932616844da9365196d264e1e6858507462f32425c44912de14f44258d62931f0e8c68345f196f217c45bf497b8b7e25ec5ce496f803225ba4b0c19512c125be0d685a112de157c2b2856112f2035c74a815d0f7e1654237842f0f5a00b46a6855d17f213dc37990630bfa4d524bcc56312eb15846aa496f889214f44b78e9502ba05444dc87370a421efc217897512ef0b7c654497585be266426a8c8892df1bb443cc42f14cd1bb62ca85850b42544ca6186ed0b51212e2ca85a109a6364ca8994c30ddb21a434880e51bca154ca4e453d8892072c29e884b0eb61bb45bb484b8f7e25d4376cb9b0e662eaa29ec449039614f45cb84d312f114f60e5897688931124244ce1f113a36148d48603085e10a2224c4490aca15844ee85131a5911264d886ed07ae112406b8e9502ba05449cd80e5087221e2224c9b10dda0f5c2c285a7273621bc0758843085e122465f8cc5197a264c6318cbb09a651c42008bd90c661122244c58513621bb42d3886b20ba0f5c9cd80eb1e3a16842448c7b1a561bec4258ce7136a34b2244c9b10dda0f5c9cd80eb0b0a169c435935b02e64a5c34880e5085e10e4437884310a6211c399896f0a7a00c424481b501a2269a29ecc8118ee31e464386c3089710042258503021e14f24b7c98f12de348c68c947109a61004225807917dd26ee0db88ed818223b2376c1cb077a06b44dd8e1f0af222740b091a907fe2e0c0db86ed09a6158c6c980b110d6211c2418467249926ee0e58b71171a16142d08b850ac2125c361873326ca21ac5c78b7b10a6065c4da8b652aa61bdc4dd87bf170526ee2b081cb137514f629e848293771654299842f09d6528c5c049b5877a06b414183e111d61ebc6f8931d136719fc37849b1803226941eb89af273603ac4d88e9502ba05444dd89b5087226cc63d49bb98c626e621c89b2936b26bc1eb939b01d61ccc3df8439190626ce0188024936326944d783d726b605cc78e86f70a9a4a5c348939b01ca1684a4e49af8ac234a24d6c0e50d2252724d4ce0d1a41269e01284f9028e0e2c85749a583962e2a4d1ce27006223b424449818ac226024d0c2fb03dd267e0608024933b15942b18d6a9333161ca8985a9298621a4435887501d241743e28997918a371482c85ad29aa52b442e86a90bd22d5c00648d38b0e466c690905911a525be6ac8c8318c631ec4b78c78932b1ebc6f84993998a32fc9cb8cae931f351c6ac936519e12636435905d295a535416f86670d72277c2f68b6293130a0c15449838ac2158c5ca49818ac6356a4bdc3a71c061dc45bc86b905ce4e845a449799b2621d43e28b77079a38c434883a307e20b9c1ad8b4728de00424bbc971171525d616f8b6292e70b7c5b6497185be2da24b7ce032132364a4b3c35b0d8e22e23eac4f10aea1f524b2cb830b422e04274937692c7133c8814961831600924afc35f2949256e15482ad0bea4b024abc3bd1b8d254e90694b51bed251e4a08b249287081483682ad0eea43fa4a0c1db0ddd22a61ef88a8827b15fc09e493f9ed204447bf493b845a51ca49bc6770e31248e11c8ed48ddf2c940ee86ee922f5084228491588a25572489c5610ac6354a377c6ef1af113f62cd83eb035e1d8427e805901aa031427a8dcd1b3923b606880248ddf1bbc592488d9b2e0b3a377ca83122a244c0d686ef05361d8454181cb0eb634c46bf8b9f1aba) (q (ReplayFast.packedGroup 6 0x4940e5933f0b423a542748a671ab218340728be7037e109c376c97114ce25945c24671888a4072306c19511da06940b4460b835a15f406b846f091d022e244808b07fa002c2cb860b021e129c306800b0116182c08784a701a203041fe83bd0e3a1c8c426891d17ea181421c802502a24b5c999460d8a6613e44d345df8a2615fc3b48785077a1684147871d0e460de4426891d0bbe0ddc21784e914ce408480f901d0cae183433844a787fa165c1de82d517620574253853309ee10dc21c891d04fe451443b8bf4894f1c74391884d123a2fd430284a687fb06540c588ed07f9182e4d8808a894f1c743918419923a0ab2087c6790b962fd2045c00b0b2e0ef408785791b0a227470f81612352265c20c81b7018225848bf808b22c9046e16f8ca6821f002c2d087b1094e043c459811b09a6267a08dc5a100161ec4376810f8b2e0ef42be80d71d2a069c7b88f3b021e046c7c29027097a182c3b387930e3a2e441c6945e894f16843d884a704c61bb6a009026894f480434784a7207d188e2d087b11ff9129e2538cc51a8e1b1c69544a7a2da331c35f8cbe84c7134c690400b80162a3c253801904c6129c2bf8761035a16844ca924d08ea10dc1a545f18afe1c5c4de84d6894f098c25380ef001629b431185a10d921bdc2f885950396389c4958197086e14cc217843909ee13a453388ed123a1bb423e89e6925725344b489ed131a28f22f8c263110a17c2045c15f1376065404581a88be3002c2538a6d0c46098c2d0894d10d221d43e281cb12c617c449589b5143e296400f89ee94b329b44a688750f8a21a40c0801f13c117c6364894d06621bec2f88a3f131b0e8c52b49639362098a495ca51030228ca311c00b14bd098e253800b085e098c3118a7714d6133c5d68a43152a2a040e595371999188e131842f131a002c253862303962eb42c294f5125629fc53a89f1148229a41d1896310d2295c00f8a5312cf26ac517492b877a24ac38d819717ae2fcc0398e2711da06dc0ae9145004a4ca407283cd129a4e6c435905d173d24ae495896694af0f3443491e710e924ae1d383cd0b0a25341ae8bd914961ccc51946238016098c2c284a729ea29642178a57099e16a4435905d173a00644c64263885e263400584a729ea4ec43118a65152a29dc5408a6b074e100426785ab10d621bc43a905d10861f145f092a10cce1ae42f68a09039627cc9c3826104c5188e4c6862305ea06b468e8c0a8c47002c253898d085e4ec449581cb0b0a188c53f8a7513e229a4529840112c63fb45eccb5710d1188e4c6800b094e53d43118bd89817255ca0f4ba194fe29d453484011741188e2d0894d0d9221ac37b905d0c464a825ecc1cb085e129c00594f513ca295c52c83d7099e0c3c78e81730dee057c5f981a900ce26ea5d0c4cf200d259e4f489e312ce27825cfc9e91c062782311c6b90c452e7652d8a631c0628d24c6c4a7085e2eb44c649979742387a4c6c5a10f56002c25394f50a42072ca9b8b9f0b4e21a4435887520b2231482e87c5173a2fbc6e293f70dee05cc02e899717b22634899868f207d265e462932d14c2265c548498da4be0bd44c6835497f72f5454849bb877a057c92989ba97e7150c92e4bef94ca2a54549855115012f669b28a450b7e294a5eaca3f1c0629f25ddca910d8e28fa332c66504fd2eb670f8d8517434bc48d44b9faa6e169c434886b20b241745ce935d0fa229925cec9e913ca27bc2a889f0972b0f5c36489e4894f129c74a80d702ba054421c895097231a0433d827e92a325440124b839b9e380a50fca1f030228b25c0c5650ac229fa253c5131d2a035c2be81ad0b4201b45c0815d02a21eb40128473085e00b42978753235612ec2534b81a402039400581cb113a16843d5868f207e44cc5308a9113de15949ae426784ce38ea5bdc11702223db25bcc6db20e1123e253848f0955141e35f850692570ef45dd892a96cf000c9704b6387aa51925a6cd8f09f21302321c63f0c8609fa4dec70d0e9211220e4c3e7039126a627b8532934b4a543aa48d39ada234c42d4999810a1c2401646618cc225624b9c41d2ac925468a2916891a719fc33c87e0918f1c6c9c9444f80820b52224c91d17e9002e2249201089e231c2b285631302002c6b548c788924804929815f118e13c42bc8d851d463d0c060809512c206a2463c44f1a8a072c2249201089e231c4698951133226a4a6180eb12e5266644293a10d7226642c394c30b5203ac4358d83195925464698449089e494c4a889a49353134c16f8c98934b0b7c4b9c2e717a925460af85a1040a255c9d082f512a2531c8ba93e7275d25464ab83970716057c1028de327420b5406080d10f5e533c98e80890cf22544494861f2601234e0e584492402113c463815f11a64e0c8ea89731333134c6b349739b7e00c4929858702be1684a6185a901ca21a449990590b5a05cc0d4809509d1234e22481cb089e231c2c385a70062112492981cb0b42480422788c702be21a482c85ad02e6234c3d581a912e60254533497383520254274902691a700c4929815f13320b52463cb9112e62e44929869505ce2d32227c44902be48041de844f0abe06dc46388d313b9231e0af84f1118d234e2249201089e158c2b088d305be3242469c4492402113c929869517e5113e224815f2402) (ReplayFast.packedGroup 6 0x3fe07f837a820b1b6c9298191232221041c58d9c81ff03fc08283b724a63804012821101aa46441928e4505f21a0c48747e995be1f9c55547d7801616840f2800b240a1cb2013c0270ea91efe2bd8e048ecf134c58a472d85be2b7237ec95910991bb66dc88fc8ce71c9c1aa46718aca2c1a31bc56115fd183606a84a88c170d7c3a14609877e150c27b877f136642822efc5fb0c9517361418cb08a4f0b7c64d44218092452a12dd13304b50ac626987c68013002c00482b1084210bc01685098b8a06e227dca8b095b046c6a044218b421ebc3d8915308420792250d22b12390cf61df857709e2165438e87230f162474339833c88430efc2bb84f10b2a06bc1bd855d08ea130c754871d0e46247419ec34b0f050ac600482b1085e002c2d081e5005a06bc04281b885631684004800b21ce18dc0c887ad077e234a12dcbbb14f906e62d0808a8333062c0ca8961228a5232004c00902ff002c4e9415181aa11bc1df868320e215ec849927108420ac43788399222d002600585a103ca10bc0168439086e096c0bf800902a2117c2378595001648140dc84890332080437b833d0b9a13ec38e91890c9610ac25084ad0976069c5d444ada21a47bc1c0838d09361264157433d801210e40dc848903321bdc2179205086e054422f825b00160cf425d84c901c612b219ec37b10ca1cb20dcd205035e10bc016843702fe00240a8845f08de002c0dc86f70a5e113438e9189067a12ec256c4a109aa409a250cb211622422478e433d81aa0cf424c91ee889b035421b8b9106720cf2197c5431722035419e921b29220cba12dc00b0b4207942d0800b001205440bf844d085e00b421c843708be11bc2ca920509120664100871b0e1a4544256849b0942096c5c884c912b209fc1b885090c0a149c13991d88a4f2ea413b8a248a13182410494e11752289212dc1990e1a481412d91ef22be1bcc5fc8b0a895b10dc21c848903321c345c8842f094e12a425d833c894f4a1c15644899b1e0062226c43701aa06e43868b910672079419ec2c722190ce65c880d509761324254832f92b2108413f42c7870248fa0dcc0d50b2a2fcc29981cd09ee10845c8827f23d212e44ac4151801211bc2ca800b0b4205fc0dc91530f5e1ec434190710af6172c100846f085e10e40a89063003212ec252420183624eda0a8c0d5095a00bc0a841b9886e1654100853309ee2e442ab8bf31c4e11bc2178439005a06e400c8d9709762d348ab84aa837306e40f242018e261d2470441cd97e614cc9aa84f7172106e606a846f0b2a06bc29387ad0d0641c484988b523010026217800882ff002c2d0819103c901861df86d70df900262d08a6709d2409c03085a100161ebc00481970e4e054628481e48013168403087af09d2299c005852103ca06e490281910a120b1c3c585ab1f4240847ec886f0c2a210c0bf81511fe200243f48809045646cc03c844c82ff33947f8406194ce16842748061204d04fe36b827e80c31684274800b03ca48140c885270f5a0efc03088650e364db41f18baf283e132407f8e2709ee10dc6d28393123a081c04982b1233e06a2030c00b14ce168427481e500c20644293920503722c4c7c881a70f6e3cc47f8900702fe1bdc3a68671027d05fe7d08521204a429c19c8fd900120cbc100413f827e346c16f8c8e80c348140a4806110ca1c6c1f1941f038a132471380931b4901860a485a10322149c3d692051f4204e403087490e9a3fc40d49023203a4abc8898fd880c306447d083bf240a06e4290902517e645bc21b90a709ee3f6448e8061067a1e0c0bf874f0fd240747f8880904a645ca09fc58521121ff2013c3bf0c7e1d3c48e8782803325440628024801712240058019032e0f943938597246a009c2d086990a7e129c2bf813e82a33f6419a8ff0821f0a1c15740338ec60a0c01940b9877a009447680b8803310bc00c40b982ba06da00cc01913624804013860c8033006401385a10172133427485ab0f7e21ac3d8868f20ba073481f40b98032009c05c800b0b2e1d8c2d0860b14ce05442d5886b20ba1bb408785de8c17182c74a41518016006401385a114ce16ac435905d0dda15fc08784a7027f0304068813f0b2e06b40a894a7266612fca6446ed8f621a3c81781cda2662fea05cc0270016072c00c85a102e60ff45c088b3017227a44f289ef13e2278c35f8363117102e69ad83cb07a6288a051cf23049a3f32013c00b0e26072c00c85970b424cfc0928b81085e028c05c80272706057c90091d514ce0a943ca893307160f14072895708ae277a05cc7131c4e165c1de923507ca065c5d784c9097e10e45f9839311da02bc0e681b68147389c27480d71d2a057421c84bb12a1009e00585970ec6009c74a842f0c15009e217800b0e2604940e5801914ce009c2138ba11fe216ac812900710d221ac82c905d173a2e7c2d683391492292c2008a46804f002c5338713267e072c00c83bd051e009c0ae80d117ce06dc5f981a5214e3fc48128fd91ed23dfc798820101461f5c05c416d869605b2306c5a10f62022e2748a67204d006604580190016022c38985970ec60ef499f81cb1c4e0494306842f17e610e447681b702ba00948a2932901ca12ec264860b0f2a299c3db8d59078a1bb422bc58708ad183621781a30016022c3898e2702e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x74c09384e3054e48e2271c00905a211343d1817f03a6049ca0f90a7005a138c479860d1e2d138e00482d1089a1e8c0bf81d3024e00b430694ca824f049c153874d14ce20fca0f90a709c618740d2864f0bf63032093ca67107e507c8538f1729d2049a306c5c52472457c8c480672242015c306809e907f2c6433dcb470f8e2aca153d15f23150246048893282ff00b4004844d076205fc14183db054e20fc83f867b01aa03144b08d9709f2165497785331b7e25643f0467b876241fc84889890cf6081c3f08e271b2d20fe1ed807b05061e8c1d8848516e6452c00b945d093a37dc322822d0cce1a1401585d7060244ba242c3db05060ec4848808d13121984342839f0bae196ca37850f06024ab4134818b03510a9e1ed8283005a0ec445785af0c4a08bc153848501aa031400c8961081e4bbc0d48b91104238d2242c283131212148b4820725de0092153c2830fb216bc1ed807b005a1e8c1d8883f11a6191487982a71c69234ea2e914901b60e7c010929528cd20fe1ed82830762424433082a7843a1a120bfc009005a0ec4153817f107e018c0e99441226a4cbc08591570cc241b4154867b036609bc13487e117ae1d5494a83f3073d20fe41f817f01260a9c04480190012074c3d1844d05a2069c0c581b1005a16542378e270b8a529c37b849b23de1a440dd84d51aa22e4c9d68c8883772c847d08aa91efe1f1c0dd88c79c622b8a41fc17f034e05fc04982a7011200640c584f900120ec40a3839305fe0abc120c437172105fe1538009005a1e8c226817f01ca074c5f385950b8a09043a686450c821e2c21581cd053b05cc14e865589aa2c2a14ecb21037e2aa2120c1d317ce51041d88e3d04f609e40b8806b058206a46eb83f304820e7a0bfc2a700120b441d8817f0e9a0a7406a8e27098f10e400c429d8c8219143a6874f021e2564713827f087213dc35b82fd0032429c24e417f805a0ec413d827928ba05fc062829d12c206a41f9840f00e60062207c1b1218d05fe13d820904f238f401687a3076202341f9808502fe429a153c0090f4611341d882a70c8a103c13784c728aa145696182ac898f0a9c207826f0c8a00242d084e90f46113416883b10126234c8a6440f854e19143a6874f0b42002401687a3089a0ec40e984c7273a2f9c2ca808d08520fcc2e98515081e45fa28acbe7288216040b885150351174e10290ff20d914562ca8be7032e068c9658961214e240c23b83e30ab9131e153874d0e9e168427481690caa13c42e981a917e6011c26385148ba719542d084e902d20a9c322874f005a068c2e9929d0a35195622685a1001213a40b482a70e9a1d3c01687a305a216042e981a90a9a011c8cf80210b2a132c0b880910bd9174e00483f3089a05a45b983b1032e068c853890304e212746eb829d01b60f8c05591a0854f00243d1844d005a0ec40e982a7273a510404685d3226a41b415482af0cc209a43428bd70bae0c041f991f08ba702340e9944128ba0ec471e827905820fcc4b2839e854f00242d0844d28ba13a415385d3034e069432a871b0e925444959465589e21d545f986dd1821174e00483f30b42002422684e9054e0ec40d385d3040a46dc19282f5214d174e004844d0b4213a415383b1034a5174044802d0f460b4441f914928a20084142839f118e1d542e985fd0ca920fe4b985c9041219849d78393107d25ce2e987e1050e23622e9c7550a9a1bcc2e991892a510a9ea2e802d076238f413d827902d20a9c6c8829d01b60fcc1cf802112cb09040d481711782429a120c197048226924a8c9510f8e2d1459e8e03169525465e58bd31c062f122dcd10f0b7104664a88f0d02323d124b1cf3b02263e124a8c11302223c1a06bc57d01ae4a8c97e91f49257092c78c490f8c0a1f8247ecf19049e3cca46cc661055e234e04886850bae24ca387c7530eae17dc38748b584963c823c5c43922ad1c3e3ab842f086e193a330c2af0c020aa22ccc7530eae153428fd117282d043e8c486a71722043a0cfc237033e147a226c1db00110f8e2aa8d3b073d0dee217802c8687009447680ae82ff1c6c3aa86f3087237440bf870e865f13dc69d91f104fd06762698c9282ff066c8a28342820b134c6014009801219841f140ff8d7e2c12004c37b0011002e63f87e717150026005810507c6117c59085a10012079422680ff033a05fc5848b630012494c78e86f7065d11362d0800b03ca0f8c226800887c7041421781b886f7002c1bd41c98b3206440e44105801604141bdc5a124750bb62bb82ec820b05fc52f81050b42002c00487af03ca0dec9ab87b11c0222d2082c42f02fe00242d0800b0f161eb45bc82630b4200245bc84e900161b6c8c881e507c62c4c3c5938324a606440bf8d9d020a10dc6c7838b078a069c8f58e172a36193c4998f170d2238c45f848b98402365a3ebc16727b9122648e87c882ff1f5c0bf444da4a64e0c21c844d09110cbe8b784f7087210dc1978488916b06449298d9d042246446f186e51b521dd481e884d1d511e2e46c81e48dfb1e2c37e48778dd225ca038c07122fd198600585a103ca00242ba84f1035e166433084f102ce45bc856802f2395202616f87fd85ce2f3a1f1c1af09e20edc0b385eb03223b9c8b791d503520e5c723419d90ca38041db82f507c6067499995411b39) (ReplayFast.packedGroup 6 0x5b4129429d80d6240ca1c825c839b165491a8e290d320e4c17e8661124d05b60cb81a9024e05c44a187a6828f378c83641358b2a14cc21c939326e9049e2ca84c92469011e023809d005a049c02381350126022400c81b10109049e023809d024e011c09a80910b4213c44db8093034e1e9c2bb85170a321b8c2144127801216840488135024e011a020c0450082145a093c59503b602740d2917f09d2453c0a381272939051e1f983b100ce10dc21782a1053d011e09a80910b42011c0a389b70f4e1d842e24147808e024409a8147011a26620a3c0d5018a25840d4897f086a094a023c135012216840a3842f09d205a44db87a70aee011c8a48577005a493421b847708ea383c0b680da808f13c402580470a2d051e217800901221684274829d02d104d61918147026a065c04981cc826b10bc0a38323026a002404885a103b600b42378595032e06a420987a70af61a0c1009453003205c41028e208827165425c9234828f104c04e8413064604d400483f3076200b40498089034a069c00c81b109f21654237855d086e126424d8146882710bc0488252881f0e4c14383530e4209fa197c4f708250c8e2178dd90269094e8538252853b076c5b984370539073604481cc836b23b40da82ff833630120a3c2ad055e08141048393228a0cbc0a3429da1720972129ce1304b904d600483f301220ec42d08595085e10dc21c825308de46c417f8135032e024c0e6c1a7180a006209ad14f026a00fc00c84f9268104d68a7802d011a0a742ea8135034a073217fc02d02d2097406a90a700320bec1008e290af61e9a129c2530b2a00241f980910762168421b832323de489c265847705fe0a7c91a87a71286103c604891d08271c8447a440f855a1e0c10488211ba21bc214fd227087210dc853829f081d0bfe0ed9450853f165426584770ab61754325893304e6234c14f82ff0049103e21c84370b2a0a7415682af0a62081c1c9942322890c8e21c843714ce00b4129859500120fcc121809107620fbc1508865064600fc8a481db034e036c1428e4911d6103c7e082ab1812015c2fa915b203a3fc49258f90881f025c10491db22b616ac43490590fd10c8e004809107620c8c32d86a70f361a1433083931c510c8e15682af041220841c9828704fe1c7c44b42a187e60ec48a782a1053a00fc6c881db034a036c8a68533050a08141f1429d811a0a72150c5d50cb61a143cd86a6853b0ab41578205040e08248a2832f2681094e21781690b2a024412984cb086e383c3ed825d84f2177c13842538b2a02440048253005a05a41f983b1214e076c0cb825d03520a846dd8047081e43aa12ec3b103b6065c0d48047233e4534010820502e1094e13c82710bf6491a128d1451bed049e23b9450812300241d88127281602420f6d09108420aaa048c12703da0244217825c812307b4093800907620fdc1c685a1089a074c048942108be0b44324864109d2299c26b8251273a0abc33c87790fc21d4a128c4d7284247bc8c480570912104c04b946a83db0024048812708be0ec41fb838d0b4211340e9943f0a421d5c3ac910f0e2e1b6c48e9261055e090c2178b73273a13a453390b904a214c40d3901d1fe23f647d081ed1f2109460b4827916e64542048c42f0121028e051826112550246093800907620fdc1c8838f0b42113404884cd09d20214129825d07620fdc1e281d305a21d5c88787171722104c12889590d222c8415382dd118d094e1d883f707220e3c042838d287e51dc1298645097610e425c801912b21f8471342538eae38b43874091824e00241d883f707221424093800907620fdc1c6809104a609743ab8759221e1c5c5c88413055e49840248323018a494c4b0916b0049094e048812700120ec41fb838d04a64e0c102824120a9094e0048127076211340e98253288203941fb838d012251dc2ca943f0e1e05c43228641167610ac8ab932f23ea2e442a1870d053a14ca129c0090762049c048844d287e0b4491c915f2312015c20982050e1e025c32a946a8123049c00483b107ee0e441c7838d0716168422681d3287e0b4453385810122429c12e8252812302449ce8be728821984154906d02e216e404b953f0351024646c852d2706081482a91eb012114b65b985950e1e190485c849d01b611dc2ae852d0a5e1662387c7570eb216e430292b28a2b17f428a43198eca2e444ae425d86321c3a128c757121e1d62124c2491e3609741288fac849309247e743198e2e377a133c557065d095671d82671e5609547ea42539fea3f7418c8253205525ce20b8f1692cb1dcc1d58ae8920701ac031827891a7081c139483fa5de09fa33dc1d300110c66082883e824f10bc093417f8b924882093c009089a0ec40bf812707b6234c33d831905061c6c0cb8e270352365c02394468633132418c48d385064e6404f804325b519ee45784b90b5e0f6c0b4867b0e36065c713928b0352011c875467ba37216ba093c17f00121e8c22682d1024e03940e992f511a6195425d941f214e19ea469c8f30b9e1d365a387c72a16115a33dcf1724b23032093c17f0b42049c274867b0e9a389c21c861d0032193c89e80d5283919ee004844d0f4605fc0e9941f024e133401685a109d2171415390a71e2e138ea748244854f2c8433d412780120b4422687a302fe)) (q (ReplayFast.packedGroup 6 0xd161d3835c864723243f7880c8633102420385c685fb31d441e8c6c854f242c431866f0a7622fa150d545160d0a7e2ee906c84f316142f0426198fe096616c8c3c84a75484642424da7061b7c13f423b8fe60b9460c42219bd20b520f6c221009a012416a41cd807e113a0ddc59500d64b6202bd15f00ad028e01580a32aa104d64fa9032823b04747ea824d1e55047613088b4812f507c8534019a1963774155400980120064048c1db13a5011e13282591f8d008e3b0931d0afe008a00cc0090032011c6ca40198032002408e8091085e04d2048c42f0012011c04b8019023a00b40dd84cd0b8a024432983b1287e08ec0ed81d308be138c15341bb87620fdc1ef860c823b10bc33d811d012e00b42e280910032194c00483b1008e50fc99881db08be06ec12a88f28377194c9988255054d04760238097023204a46e1848d0936165417e4019885e025c023800908de0ec41fb838f0b2a0e4486a83c503b6074c00c80e508be195459084571551006604b842f00120ec4023943f012210e485383f704a612741c581a5034e4ccc00c4097885e00240e9811d01ca011c04b81bb2656024409a81ec823b002402381db03761684a4e84770b420474a28940102510476a00811c812f00240ed81d3008e51f41c682430762148413c939d055241b40e681a5034e027404b82690b4213a45338fdd1f4a40ac8c188071f29073600481db03a6011c13c939d085e168427481cc84f300242d0804728fa0e2c0dd8279034a069c04480932666009423b949c84f316840dd8047025212c4a4e41ed8b4213a4533865303da3cdc132902a83db04141f94023804624720ddc4c90375073653394688377002402383b107ee0f7c0dd86190122457c9be41bb80120ec4023943f0376073425c8009008e047401f81db16e610bc04f41cd808e12e409441bb8012011c0ed81ed0b2a074c34880910b42457c8c4907d039a46dc13c809d034a13a4533917f0a6618240dd41cd8c4a204c85c8b73039907b6004804717b507361d882af071a51f2094d46b023e045c786411d96f604747c1412781d2039c3dd408d861a3ef2023c5a100120244023808d024e01ec1ed83b10252143c4ac82830b2a054467587a7246a24c20a8c28320fe51dc118883f1b2d04a62d080090122011c046812700f60a0c1d881290f4e1d842bd8ceb28ee165426188b882531a940234127915e16bc312831900f60a0c2ca888708de17143d381510af633ac100822f00310236004804707b60a0c04883b10b4202340e6819703b623ac09481ed024e247440a87a683db011c00481cd05061f642d78197025202341d883db11d601ec04885a1110e1e9c3b0891d068a49845f98782839b002402381db03da049c0e6808d012216843d387610eee0ec403d828307b60f8c26041ed8012011c1ed8283011a168404881cd0f4e22bc1d8807b07c60a7c85e81ec853f16543b08777097e15720f6c04700120f6c14181db011a0ec403d83e30b4202440e687a70b2a07b45b993bf115e1a740f785af0c4a1a440e982ab184a01244b585e304fe1abc35987830abe10bc533829f02da16ac4348323166a061415043238e7a1cfc81642a1966a2f945bf41ed8ec222bc2d7862505060ec484882a90eee25ac2ae84b302d107360048047039a02341d880330f361d8c0ed807b2822468c0809393002e036c24241cd8012221c02341758b5e08dc307412984720732093c283076207b2046c02b011a028e3338d9080d71d842bb924c80c71d8c2124047885e00240238175026a039401680910b42165405184cd096a018c3cd865309d220442bd80a701aa08046c7802500d63c5c1f94063812216843d3800902ea028c25e84cd0b2a011c09a802d012248d46f586531bb2429c37b871d0e461bf478b8b910b9e074c094812700c616ac435886d20ba1f043a086b90b8a4aec4a840a3808e00b419180a314ce1a0c40890710af6485406a85c520c5028e02381750cf6105c00482a1026a039405183f38f4a1d32191c5a101221e9c150c009008e05d409a879b008e05d415080910ca60c8c78b88f28647011c0ba82a10122002432981d30146173c094806320390a8683d922c82eb0c8c1508047012216843298dd907e605d420990a709c50fce02382a10646376404885a107e605d63d3817510210fce02382a1005a0c8c6ec85c5099a069c00481db03a60ec43cd8b210b5621ac82e895102ea53a49884323808e0a84048841700ce53a404f803f0ca60914479893e8543165401680470122168419187a70542376423788110af60bf610082fc8647011c048865300121e6c1508dd90cf60c8c78b8413214d0c8e01685c5099a173c2d5886b20ba25449298f0505fb035426342a1808e024432994cb12e623ca14fcf7902263c8a0b6cf3302263e0209ac1d325e904a65e487c71685049e5e887c71691018e09487c7179d011e0048091076216841f9804702da018c0e9809d034a510489a932f22ae00b4046906d055209a409a88eb06aa049c394891d0f4d04d61f18134853b24740e6c72906a905b60238009012216840b681d3076207344db941b08721e9c3908729123a4cba0e6c42f04a505b6023800901220ec42d0816d03a610bc1298197053a4cbc8ab8683039a1e9a0b6c42f008e002404885a103b6074c9ce944117ce) (q (ReplayFast.packedGroup 6 0x41741b794d50c1e208c35d82911b7900361e583a70b0e15941fa935d26b601f4364929710d6295c02e866d20ba003435d94d4894b058c0d4430f8e261d542a68bf3095612949e08f3885fb2b740ec88110b42177c17e81e50b8e1b840b387d3110a320ca668a2e85fb204487385df0856160c1db85c71022057c4428e9512aa2dac6418a2f193e237464b81ab079613b426985a5061e21a4435817302f605dc0bc9059118a214c63a82fd03864bfc65680e70d721d7c6e292970a06203c30986ff0cb20c6248cc6e1226e0be475193b11ba60ee494485eb00a2239c9fa85d9234a083c89595428b8f23cc40885c715ba07642d081e516d2057c2c385650b4e21ac82e8c7f1456183ca6a82e70bbe199c35c8e59179d171e2e388f383b62b722e1c5970ec613c43eb9253035a07642bc8ea3267600249fd855d0836170a2e3c81111e62da465489030b8d245e3a092688b8f1bbc63f8ca714560f2c56e85c726b605ec00882e705ca0bd45e789571831171e29b85610a52326c2e38010922b0bd41dd81ad02be0b549098325280602a471f490f832e1ca6394862b06a9241648185de91e723cc481c1d915b923d64929306833f0e940cf48f38012177a46ec5650ac2327a46dc3a711151ad62bd853086031ad418048d989a6334a469c20d29ed23261d692d1163908f638a823c863f0c7c48c48c79b3633b245fc42b0bbd204640881d303962c0a1eac3d525d22cb245cc4d50b4920460e8881082b7482c0ad8143239522d616d8aba893b0d8c24e473da0823ff439e9036915f0b5c56648a192d2366c59248978af61a0c3be48838df23c72440c2e5159521962b08b1e907f2b4c6cd8ac4902320440e58adc90270b7c51e481183960b7c4e9480d8dc23b9cab087590ea60be4a0744bd874e12f2403c5751cbd0c4e189815501911fa60c492488fc3005c00981a08fb73cb4798463b8ec218ec83480f717b91b8e33f86e317e91efe1c68393069d17760c981890bb902d606786830af602d217dc0f326d1055617d815525d91eee6f7827a8f1f0bd4a80864d233a186c4c545e78bce196c933478d89ce395a1a5c43106951df61dd955f12090806237820086f315ec17a83792a4642943c681d686f30eec1f486e506f11dee37b89b88ea31e5c3bd88e70db250ec1c1838121fa19dc228827f0f1e18643a842018402137c47d805708721df23c0c57b23d2252c49b40638b2e15ec3b0846f09be46c4100829308720324255894b054a213427b8dcb00c50de636983791b72436c2f3823912510de62bd83790bce345a3bbc59b01f61dda2e8c3e90f2e1dec2e8878107061eec6dc85e704fd1eee3cb86cb21f917462e886a112291e3633b867d1a2d1df606491e88e0b1dfc85085fd123503362ca80cc8ddb0fa42cb877d0dda1e52066c0cd035a11bc26f842f091d1bb6350869b0f7e24a433e87050dd91df61e0857f0e3a1c8c1bc86ed0bce19f43df47778d4a1e320f6c3c10afe4c7c0f6476587161d361c982f927291d2e1448dcc87e3236c1f8470f8f5e1c3a10ad383077e10dc21c82148d6f43cca8e429fa4a60a7a104c645041209ea2f9c7970d6d16f61df8283055641d41f487632326084c2f986a10d3616f42a48e04889f1e5c227474185ea0efc3928d1712522202306c5770f061834143c28724c917be04c85ee8e7f0f94a4045ef8bde38f214fc283053d08f61f290db24d208f43ca472182a6058c012470fa63a4a946f841258f2e049222fc7970f921b6c33c845f0ea51ade1f4892d0a824cdc3c8869b08bd0a7e46e829e89b336e499b4147840a051a142c285262d12264448024889f50841df84d9089e220c1c586b7220212243be46b78a8619e448e877908be1ada37ec1d91655141e27685068907119c24146d18e223b8a359c7151b91060666f8180824b0f0402a81248d5b36fc9f046a7877e19fc612469d8d4618ac33dc4bb0599198614183e1134119560d683bd006518963ce93448b271c4c2c94347868e3b6a0cec19d144d183e2b294ac8c1b1b4437189268c13417472045e3851200922f0c2d716b5177e11d8c288ba701242f940d1802a004c06882208b8f0bd49da42c387be0b0ca0545af9e5235c22ccc67f0eea19e46ed922b124d156e14484c68a8f1ae4a6a453b87260e141944087846e021c138431f9a661be467742179b362a7a034cd1d073a01a20cfc56106b9066e38d83e1035a0ee420982f52706497c0cf912f04fe066c49c91e1042e00941938289063d0fce1f9808e8a631e8c4e6452d8d4a04249de4517874a0e8c50645158d4a43dc97982cc8a13134c48544e3a4ce09fa13bc22d04ed131e1f0913e898703cc25fc0f7004912f61d28c60896b2b144318af6896703ec31d449da59e4b1a24dc4d314550a9e2b182a689332a344318a16847b189411e448d840a177494085150ba51226365827e842b177448e82af055a0a1c8a2821504fd0d0e8a28342890b152c49042618362529a01ac035151508ee130810d0475015e8c4805688c706b4a55431f863e2d9a22fc797122d116e1f0893a889f166c356444d8316116a1a4c3d91c9109a61348348886b1d945fe442b8012251a212c2830fb110863a588a083af0f840eb441387c2151a204c3cb08c501a61db8068880f0f241e58b6887e7414c96343458aca0d121f1c01f10d1) (ReplayFast.packedGroup 6 0x213c34e84a884973ff47e2825f048e40dc7038fe0843b12d40e985a10f56087418e920525320694377872f0b06136c2ce832b041a36fc8a38b210496169c8208ffd0e76095a2ced205096a074c35c87d31045136e18e818d240a167408483e72362136c45d90dd20be1d2c16948238dde160c12547d784d6223a0e4d253039117be2b28b3284af21a44628b351b362bd2125cb211046169a10ec3e7043a042418e8187031a4f0c1c28872843b12d40e985a10f560f9c35c8109063a4a640c3818d043a178c9df801507260e146f194031be6486c2548807099a092c356424f8b9e17bc2d4424ba98e3ff4127824b04ae40dc7f08fc50bf6467225ac761077612d417a818f262a399c8b1828904721c842f044b5896a1b6c3eb9251063a4a646e6884124e6237c9ea47d7896a1b6c1dd83e702120c740c3818d10e5084e37785831626169c3eb84d30425206643488c50fae20646cd82e715d920661738b088faf21a446289cb13b219766cd8af314a117be43488c50bde197455847798ac221c427691e28d5b16ac43488c50d5a19745028a09258e27e2356cbb517862ecc24e8bbe8cbb0b9455b44b587761d840e983e70b421ebc4309205096a1ab406f8109063a4f546e6925111121b9436983931b7e0b4c11893810cba1de40e346ad90c20eec3b087d6896b0eec1f38109063a4a649e18187031a0e4c43991e10da61ab2236c4b515dd0d6694b8f1d27360d649ad40a58356169c434905910d60f5c94b8f1d0fa24fdc0f586570c261bfc29188192466029423648f582e62eda479c6bf15e9099625c82cc849f093c1328fe1256e3cea05fc28901e611cc05f80ae8f932ca472e8af68c1f316c618936518ad159e35087231bd50e7e2378566851b0ebc1f487630c1e44bc1cf884d051a37aa110c101020e0882071c6df01c5123e3cb87c881c7123c6dc80e2909f1b3c190884e91a71b3c76a48bfa25e24e2023c0471e29223e16682c90c322442247c6df0d9e1d242474877841a36e2439d3bf0bc60e4c9ff484fa1863b522f1c5e3277d208e24d886a901b0e4c46989108fe745eca6747d78af61dfc18e846f038d1f4e37486d51b7d071e0d781c68f9f468c84e934684430884757893c8c1f0e4c17c8db9059517be4fc8d9b141117861f381af225e24a419444dfa9f23aa224dd05d0936552c5628acf26ca2b4a24dd54d1665123e6dc8ea8891b08c482f43d1875e502a10ec21d27b10ce614183b70f9d0c3e2d0887284b31d8c2cd91c682771e6c430405180a2126c28180510276314416c81df150504ee281813b0ac60c3c158805104b2077c4e9430f80a2140c40881df001227b416c8b5a84b3076c028421396362c5c9b28aee8403275c10089ce827701440ef813b00a2140c0ed821304b22c641768b1284b329c43b387c68427140c028813b03b609643e98b2104250966028813b0a06076c17682158c72084ea5e89d28403270c47b89d482770144408810f83b62aa207cca1111ee296a07ac4d50f8d032616f8b8080a3014404bc6ef03b22c92042c1d90ddd01462f08503102203240288097010a03d421588b5076e494c21c848c81eb140c0648085115d033e09d87ea812f03249298097042a10aa04bc09705da25e436d87d707920b5c066cdab18b5025e554808583b203d2028c8110a06178406493830b4203e4066805104260edc21580cf24a602143d6833905b608040878097283e2f8c38b83d084270f2492987d516421fcc16b842f1b56123c62d40518b4201440f24201813217bc3078e3d0c3e2e42066c0cd0a0506662b285611ae103e655480cd819a032407ac0090fe50326100800904b2297a031c42f12d9014692984df0db615ec03180f901ea1c840648025065601448fa40cd877203344474085a706494c04284df076e0ce434f8699054a09345c88213232206641874339819e0a1447d8439004a10dc19c448f8e261d8c23784df0b2a4e0c9ad939b02e6039421b8bf30a6623ec21c8293049a155c15280c90eaa123c9f340858e261d8c2ca93830dc213c421b8085109e01c443b8d9904fd1f5e3cb849e8bc322fc0ec85e116491f4e3eb802d0b8918f62178b0a8bc3140c45f81d90bc210bc16b8acd05b62aec1028099260223d413d46398ac22c722f0c8bf0403076458140638b2a1d842bd806304010e761d9839d0b890dee0ec8aa8819b15f41bd80cc8b8f17845c545a5892e34a2231c0dd0156118a281cc6b02f323cc0bc44ab85ea3b9a24dc1df0855067624d819c85fb1e7c31c417985fa20442e38905095605e428189030b4a0edc3b480090b421eb44068c9a8b4b240c21585a510e20bd4435905d29aa1ae470b8e1b15660b9c4e24503895620442e382fd120a05e45b6850303b22a6a281c3a700fa277c54d86670c7a255a0bcc3b716ca4d640bc8c7b0dc2558463e93b115ad05e60bc81d915ad05e664283d7035625242b2875d144610ac004887109da31f478e929726b64e6c435923305ea1bfc380865902f205dc073885315ae057c74a8e1b18f21ae418c85028957171c17e8811120a2da463f89030955183e04c93008b4b10ac1e5856510e24d6c435817b20ba288456a94d505ce057c35c87d3178d12ae215856507964d6c0b9817b107a31ca1b7c3cb074e161c0d585650eba21c41a2935b10d221ac170817b02ee)))) (q (q (ReplayFast.packedGroup 6 0x1d6023815702ce054c0ab81670232011c0298075075e4fc41cb82f5039204745998abf15ee0d9410e8537163214a410fc5c50535087657b83cf0b0e169caa6939b10d2039440e91a30d4a1bdc177411d8b0e059c2b285a710d6417410e811d2a9508762b28167075e4fc417a839307b62b141e7939b01ca4ae20e4c053155106560298b5a80eb059c03a867113b6161c58385a710d621bc82e8843158e0eb4284954b0ee62bf455b8b050d72199c7258bb915f6147431984d511e1055e08c8047032a07240ed8ffb02ae33c46a39365061e35220abc1570b0e15942d3886b20ba21a44629059008e06540e48119061e07d4aa586b9043a494c0e4815f07724fc49a7853b0716010c6cb92b8843b250472e810483eb30b461f92f9188507260af83b905ea4fc20cac195165d071617a821327e106560ab85871642169c435905d0232011c0ca80fe837f23245964195832a0ebc9f98b21079e4e6c072833107b60e4c95c4127824e0a020cac3db075e161c59085a710d6417443481952a961ae40cf82f510a20c9c0018212833f23cc5784195958a0bd490e93f115a61d8c10940ff958e552c07f8afe82c72e145aa88f71719055e023805313b60ebc1ed81a727e20e4c17a92b92372228a0a9d1390dd23a8c49e803f11bd046608c815302be0ee41f780470b42055c2af8907036e24f40b1913905ea0c6c3d8824a82c715842b283ef0b4235d4187836d0f563ff20abd35d01ca4fc41c5839305ea4ae20a9c3ef00a6439a08ec6b9227104661f7811881f303e44e182e1138103e62c383cb05da18e4076c35d074a0b9c558406f8b0601bc4ed80f90c6e169c43490591cba2bb2037c58300de03b208cc05313b504166738cf30ac20c7c4004101879e05ec294853726b503e607c83cb0b0605ec9ad84090ac20e941738a1481f30b9c1708a0e80df01bc5ef8bed0fba2fa2037c583120e0f2c9ad835d02f601ba076cb41168a2ce459f83c7033d020e0bd840880df0e945d940478b42014c023815f03ca0f6c076876101f2084c0b18153010637f42f18ff70866194a023c08301da07d42d081a90202076c16a857f0f5e24f43be811d05ea367c03780468203168402980f901da020c0f281010352055c8dc8f17085e194a080c3db0ec20bd498a92ff245e1e3c8f086d31e2e375c491408381da1d842d0805301f207d4041816702be084c0e4408383ea014c07685a103520404082811903b60b542bf844d0f5e24f43be808307160e4c1078ee2823303b40fa81a900a6040408282ed039104162d08053043904063b085a101f20f8417a813125fe478494d86d305aa079408089291daa499c8c28eea820308e4313898a81db168402980f903ea03b41ed81c481db03b42d081f50f5604048dc811c8203168402981e502be06a407c80ed02ae06540b981f50f56173caa4821f0232014c1c58393072e4efc07281010fe604140df89da808f08fc30f8046823324f4a3684bb0231087e4fc89fb140a282442a8a06843b03e40abc7e127960e2c17b821c81db168402980f901da0f842d081f5038903b617a83e10b42014c07c81f501da07943d5815f1c3624f49e691e127960d44375916122f6131ca39868d058204640ab903884270bd498a80fd0e4107d602985a10426087c9fc83e903ca057c16a857f127a0e4c17c81f4843f084c10f86a51bfa4f8210fc30f0426168402980f907d206a435291a3213a1f3c1658393073247849e5828d0fc108763f081a127962cec03791b48427168402982f5262a03e43b180fd0e42478491791a31bae3b6a0fad2630d421a6c6dc892929b238120e4d5491572125c43488c5157a2ad49638ac0838b1e9c1fb4109aa02194207ec1b30ab503e61dc90ce81c7298407c8a6280a7074407e80530212038c40b83e7082206340d1832b0a764efc9398191859e0b2434d826b08a21d52071c6cf01c503f60e5805301fa074c2d08109242d03f602981c5077607240c880fd0822061c0c681a3042607d475486a10d3624a42f0832b05f221da0fac41103460eec76093df03ea0874928848d125108760c6818707ce06bc6e689450512087a0fac3bb0b3e0f9c9a181f50bc1084e20883bb07ce21cc37286d31b72137a0e2c1d3061e014a07ec0fd02061c840e241c985ea063c98a8411038a03f439041c7956a0d8c55b40538396450c10e80df038e0c7494c93d5034a3734928820b00a60724370827b0c9254120e4c1c7063a087406f93d51b9a494494c81a500a6082c6f186b9240a042425a81d307ce208c2ce841b11760b4a0c8c191094a07220e3d299038e14ec9e141c783a612d418e824f031a4a6490285a1043a084c29c85810dbe1b3c1a881c708ea09fc12a863f21b909563138756849f16843d64213896a087458c80df03a60c74902929927aa06943778dcd0b06095419585110426093c40c85a884ab074c902929902120f9c35c82570fa609546f193ee84ab074c90286b904ae1b5437486ef0b060c740c684b50b421eac1f381af00060c8418d8ed5086246e486e825513fa093a12bc6ef04261ab440c85aa843b12d40e983e7035e168410e8109063a4a640d287ad04ae49cc26d8dbf0d9e443c195853b24a2266c1644257863a06340c3929902120f9c0d785392786178c1c9838507360a241458de30a76500c8f090d727b2) (ReplayFast.packedGroup 6 0x52e213ec1cd0232041403781d90496250412b856104bf312c0808c2e84af0f2c126d35b02f625a20e6c24d0232041403781d903b6250412582550ac2073469542558b0e09542d3424b83b2092a12ac86920b239744b4424b86f2245208cc10500de092c1f78119061e4e8c0ec86ed12f2084e1d285870b4e21d417287c50022023c545411984960fbc082859727460fa42c3806f0b42084c13d87b10b4e4f943c8886b10da1a6c37b905d0f82213412a86b904ae076408c4257841a4d3a12ad2a118ba30d41b187428427092c082806f0dda084c2b085631889084e9d189690b0e169c43a87c510d220749ae80e50796165c1098c568497092c126c24d0209092e08293a300de057c2bf82d503b2076c37680b112d2161c4ee85a710d6211c2d083cf2736039452f8d2104c61a9412591a2849b01bc0ed830e84975274391846708ea121c3338e04846302240d44105849608c403781d903b6011c3778243020a097c42c92e512d104163778d4510b24b94082424b846201bc0ec81db04aa011c37783cb18b621649728c2f0ac20932118c06f0b4208c412b87a707a209f4125819904d7161c2d388bd04d5092e12585650ac235da125c2e1049509f62c38ffb0b4e21a482c88c51a8a0f5c78e93f70dee05cc92f80112592350212bc23100de0764023824304ae0e9412f885904d6158400883f31add09ae1d285870b4e295c4b4425f849615846b9424b87960e942c3935d26b60d7407281730495095e2d081db0f5e37c4369857f0efa17f40ec8d45135e0f5c2d0929704ae4e6a118c5870b42097c3d383d1046209ac13d86c90ef6183a13dc5650ac23132135cc4f18c2317c25e888a8463310c7fd83d704621dec78e425f80de16842bf81d903b61df402387af1be21ae42fe86d304aa316c42c825f0ac2312c24e8c2e84bf0f2c2d0935d252e095e07286910b2a24cc1d0940084ab01bc0ec804703b6310c61c88590ac208c2126cc37110630ca118d53d187d01be0378acc8427023c1b183750a290726a968c4280df014c0378aa881f30f6c2f2406f80de03e41188b1d0392084c1d28587166225a452b849684270eec3b082131135092e6c58c1306c650cc6884231963a01bc1dd823116061e8ca0542318ac203e42c3806f0496077c1ed80471662125c43488c520b206143e58289051608c411789290e4214ea125cb09160a0f5c78e936526b61bdc576817324bd075e3218754837f0f840df40f980de075c07c81c9963a15841e583a50b0e169c9ae935b10ea0b8407281730f8a2cb455d9433011e25a207cc06f00a616840e4810d01f207920e4c06f039208860ef8b0283af0fa43cb86db1de2174424785410f2646ec3ac41cd8202339a0e4c9cb01f31e6c1e8406f959a014c554806f165d033e9c1871320b61a8434d8db9049a4f9c3aa406f9642161c2d3886b20ba21a482c81ab00de0c0c3ae83ad2a961dcc4e980f9163a077c39b86bb16060f2c9ae83450b5a0dbc148805d019d07162178b2481f32cb44458b1c80eb082c012406f80ea07242c38b210b4e21d43e2886920b204340378ad1038a2b4c1eb8f1d252e1f449fb86f70d2203940b9925f158a05ec5ab829b10ba494c5638f9d08720ebc1ed91b901f20b3a0e2c5870b4e21a482c810d00a6071414d8e5d1d1225a20e3c5e9014901d60e381c90b0e2c842d382e510d24164086807505362c0c72e83db12d20bd490e8b3080eb071c0e4810d00de01d407f8b2112d22cbc1ed85870b4e21a41d6827d1661071e1f482e5021a01bc58183af275507162d082d103c9067e02985a10f4e06561e881e481ff0b9458140758e3626e2037cb21008e01d41ed81c90b0e169c434819501fe01bc59a8b3310b20eb413e8af480df011c03a81c9032a03fc2c38b210b4e21a442b88c520b221ac1ed806f053606fcaa6849b033e1afc97c8b22837f08b44ff406f9cba555c57c806f164503fe2c38b210b4e21ac82e886920b20f6c1d782c3037e25a43e483cf24a603fa0cacb210392161c2d3886b20ba21a482c804700ea0f6c1d78ad115962b3c35f876d25a2199c1b9935b273605cc072926728662b1424d8e5d23461a9414d884d18424b349b4820d07261c8419240ffa73603943528c21259a03e69b48393091101d659080750b0e169c435905d01f20b9407f8b0681f3161c56394eb15a22b2c4458ace80eb014c03a8585061e2aba03acaa515562ab446d8aa080df0bd40eb88f51b4d011e023807500de059c9fa86e7256a0caa037c075008e01bc3b083bb038a03e2037c9d3008e01d43b083bb038a01bc07cc15f05aa4a6c1c5839325720734110406f965a06542c3806f00ea0eec1278869118a011c3b081c512d24b1c076d3f9166101be0ca8587008e01d43b083bb038a01bc4328af5157a2c141e7836101d901be0ca806f008e01d43b083bb038a071c07c863715da0f3c9b2939b1612039435293e0832b014c0ca82e3152d01be02380750ec20eec0e280530392161c037824f10d24164593824b128d093e31c85a6849721a482c88c51cba555c9fc8af880df1bbc03781c715ea2af41b08b04838f071c1b6836515d908764388aca82af10bc14d411d8aca2b4203ac11900a601d40ab815f03b6298c4f28a11023a15942c385a710d6182489c415780ea274a0a9c58704010476071858713c9)) (q (ReplayFast.packedGroup 6 0x6440cdc2d705b2296a0c8c0630ac203cc181804702f2285416f8c3880c70c0c023817900a203cc0ad82f507a60eec2c1935b2736169ca5e817301ca21a442b806305ae272c5308a5b02be386c44184ed23c21b4c5328dc902c71bdc292406386060bd4023805102f2270c03181ad02be0b542bf8e1b122a53ec1f2893d1b52096493482330909056e07b856104be056c52582df19cd056e14081011a5503de1e9935b297a014c0bd82d7148903ce0ef8303008e076c10a817881770f4c9ad94bd02f62722037c163171d018e1e994bd1432220c50e405387a652f49ad817b141d011e029806f008e14e4944820d0416018c0cf8aa881172464145404780c6014c1bd808b07de01bc0b380530b42011c05d819b03c902ee079808b07de02ec377827d00c6014c07b856505ca27c207bc58307de169c187824a81e7022c1f780bb0dde160c13e804700c601bc0b3805316be2a642b283a7033652ec1fc8b528177022c13e804707de16843d8806f09e2059c02985a11dda02ec2bc8ea31c3e08c47a1841b08c5022e031805300eb043c5c5406380de01d4045853901ee08840799289041a059c370853b03be014c031828d03420bdc0ad8ee712da0e0473e85a10f5a03ec0c840f782ce1b8429d80f7045e4bac164838b1dcd0a369fa884107160bdc981874c80c71f54031422181324dc2109cd350522351a0b7cb0515da0404580408b811601d40ec816f159a07d61708aba82df01d40ec8220811701bc03a81d903be161c0b385a10132022c0b780f303ea2cbc0d481730b5a416443f40f385ea08b4162931527a2009407982890fb107d633885870b4e0736434905919da397469841bf987e30b40808c3a82df077c0b386e710c24fd46db816f250a14ec3d7838b05f20bdc1068db9272a0bec25f408b80ea026403781d90b0e059c17681bf035205cc04585ad20b221fc597408b80ea077c03781d905da16843d884f10b0e059c3388c3d1a860eb404592850a36472c21790ca81171ae437486d50ee222dc82c81c127ee0f3c679859709b101d603780750dc24a2429c816f041a022c0cfcea311be4eca045c5a100a601bc03a853903ca4a2410681670dc214ec0b783af07b63b9c17c82f7011503f69728af680eb011c146858700de059c03a819b03ea073407e83a5033e250410985651a1e05ec204836305ca2a420cfd1a9033e1ae40b985ad0fde4174a6a82c185ca2a3207ec06f051a011c03a8167033607d40e680fd116e0b044a095550aca31740808c34858346a435c94d518b107360ed81cd12823504aaa85650523040467841f580de059c0238075033621a482c80fd03ea16b41728173033e47da0fac06f008e01d40ed828d039a25041878290839b3a8c0ed857902ce13c411894d11e86170c0e640fd918a41640378167008e01d40cd80fd0b5a05cc0cf89411cba00420cfcea30af2059c2788231035202747a140fd80de059c02380750336076c14680fc83370ee40cd8195800648ba07ec30f03e901d60cf8047051a01bc0b385a1032a18c43d387b1075e0b0414d82c3245e03f417a82c5262a01d2161d5550aca17bc0808af6832b014c2d0819485830b04167868a833f014c2d080bb10d24164023828d0b0e014c2d0819f10b20bbc16181e485df16843d383d11a89067e4349059008e0a3403780530b42067c3b189691cba0a6c0f285c510d641744349059051a01bc34582c105363974236419f851a067a161c3af05850b3e3b1816709e2165c16090ad0cce00ac20642c182ce0ebc2b382c1059e4a141949525041a0be46dc8664859f1ba436a84e28583203436a853a83eb16843d383d103e90a36037828d123209f2146c06f00a6168413e828b8682079213ec06f0dce059c023816f1b6e4a1429d838b05f20bdc106808b9b7e2232037c06f03b2022a125c869118a0b944f98d9b13c5022e029808b04962d6c12ac2e513d9092e029808b023201ba0cdc3b905ea0b1407e931524ae009208cc1db1715033e1e780ce820b0f2c067c17b26b5023e43a87c5011e295c549408b80de07640378105019e022c12581191282066412b40cf82be0ee40d682f507c222fc97f408b849601bc082811903b2022c0cd8d59019d066e929815f077245ec2be82310515033e2c388790b5221ac172905d093229c2045c24b07de168403781050232057c06787ad03b2066c9298587077209ec0458c5b12f621a42d4828d10f1022e0ec815f04620f2c2d0935b02e606a404e808a849701bc0ec806f020a046413e815f0496033c4a0825507d21d8c0af83b9035a0bd420992ff23c2234a125c06f020a046413e824b1282076c160886920b239746a289ab12d10b064388d28852321a482c8e5d1a8a21644b4427d83b63fea125c24b24a601bc0af83b904fa0734146d17b0afa0a2e9e581b707160e4c06180d312c24e640d4427d83b601ba125c10500de04640ed8ffb046207360e68a5e8463494c0af83b922f615f40db80c301a6258411841cd8b0e168413185a910d241644628d4507ae4fdc3c495671d8e1f4208cc15f0afe0b5436d8dc11082557c9e0860111bd041608281cd07de0c3c13e81cd0232041403781d904962504109856112d20a0608082e514f909f60e683cb023204142c3806f04fa09ec2d3935b10d641740ec817300de011c4a0817b126a) (q (ReplayFast.packedGroup 6 0x6240aa402980c600a4873405395ee380c5784029805203ec02940fda65a1a4471c402980c6168401481e4814b1d7c05240bfa9860af4a89405780ae489a04dc193035100a60148b02805f00bc28c40298052026c2b18b14813706840e44087a8662ef2014c053037e007c0e483cb034215945668ae9165e061c2d584cd00522c2c04d841501fa10c42328b2d0c5a0da4a2588330f821d1c35c878d2aca19f42794029899a15945978761003e2ba405f85750eee11bc4808b31164a20ec0718b2d12d21b6408780ff29321e040148313025e021c7fb8906837f06fc58141f586b6020a0d0c1a1023906fe0df81c8830f21a443a90590f8a16b44c782e102e6061a0dfc1bf0239073616b85028393018c55441bf8c7206861e5858707464d6c1ae817306b60d9c0c3c053030e0636a198968830f07d4558414182e206c48ef40ffa96a0f843f4802480c7074c0e885a1003e018c07f81bf0bbe072c29691a321524a648a1831d01be05040c6818727aa00940d093df0f62473c20d834b0a3506861f58763035e1e5c0d0870b0e220f0c28d84231da906860d08db51d5106fe0e980ff27d607442ef41a19b6a12520cfc5750aba11cc40340ff83a603fc0e886ef033748144084191907629ca0adca6301c6294a07fc1cb03a603fc0e8801f03a62a3c51e8a1714be038c16b8a4f228628aa07fc0ff1599047600f8ae8821f059420f851a81fb1b643c6841509ce10c433e8e2480c7072c03180fd00c6074453d82e5189103ce51683c905ae512c50c406383a2074c0798063021d03de393933c81e707440e980f700c748140e9806315860472031c15b01e607440e9801f03221bbc438886b10da41743e08e03160e49dc582806322862bb2031c6c300c506460e98ae682df007c613415b823a04ee1728acc823b07444e940fd83a634a2079c0f301fa074c57f40fd81e6074444089ce81e7074407980fd03a6043e56189ca81fb03cc0e883ef01ef2b0c5ff40f383a2074c07992050ddd03ce0e981d1003e21c44348875118a1f148a1883f01ee03cc05d40f795d6366c57240f3931e0b944e440e39b36414c4c740cd93b20b8c560408b8f5e1dfc85085fd0375018e1af948680a722bc56e4047836213d412c401f8606011c031801f1022014a031c1db008e007c4088aa880a7171c0bc401f8606011c0bc806f0116007c2b281db0275007e00f80cd0606022c0af83b900de011c0bc83d300a2160ca5e935b0b4e05ec435905d05ae07645318a450e56353a00fc01f01160c0c023817907a6018c028935b02e620f40ec8052803f0c0c045804702f201442c194bd0b4e21a40ec801f143903360ed808b80de0c0c023817900c6014404585651642047458c81670dc2392ca878bf9019a0b5c33840cd8f3e1f9407e8b36811703cc066808b0606011c0bc83d300c601442c1852126b6169c0b9883d01c503ce07980cd811601bc181804702f2014406685830b4e21ac82e82d7160e2c24150875d075a029603e866d0149033602380cd07b20bd4181817900a2160ca5e85a710d248740ef89d8819b0c0c023817907a60144a5e935b02f6077c4e4408b8606011c0bc83d300c6022c066883d02e64d6a066c08b01ee0c0c023817907a6033461e40f785ea0c0c031804700a20ebc773821d07b20bd4434921d15a5022e0458303008e05e40c880f385fa018a045c303008e014462d92e5186101be0318303008e0144290881102f21684037815f03b607649dd889b011603dc2b0819b142a0b7c0e4406f8606011c0bc806f01e502ee4638b0880df0c0c031804700a2148429885490a821ad43d18d810db61d843a9875906e246ec3f8820f0d12175c32f83490e69018e023881100c601bc023881100c62aa2037c1d903b652fa031c0bb00de0c0c023817900c61594087813b83b204ec16b82d914c504ee50d82df1881018e05d806f0606011c0bc83d300c601442c194bd0b4e4d6c435817b20ba043c1dc81d902760b5c5318a450fee552a09dca0f1422286c2a39560821f0c0c0238179017603ce0d0819081c70b5c0e640bb8606076c037804702f202ec0ef811d05b2274a05dc1df0606011c02885830b4e21ac82e8179297a0ebc03181db00de02ecab086b91386552c546406f8606018c07181d900de04c4023817900a214840b782d7158a040456740e380c601bc181804700a205e407182d701e6040416c8a6081e704c416c8a4481c7018c03783030262011c028852102f206fc071810105be2862071c13105be283a037c1df0606018c09d81db008e05e403780508193076c596406f93a645c43fa88cd07aa2cc2031c303008e01442c1881100c6032407180f300de0764a6240f38606011c40880510b06018c06481db01c72a945558a9911ee2ab2064c0630192038c0ec8b2081c703240798303008e05e403180510b06169c435905d03b2038c58f8b33159e0dbc58240e383422b445658551158d032607980630606011c0bc80e301923fea071c303008e05e402880f302b60bd40318583297a08040718e1b05ae1ae44588a1a80c70c0c023881102f2018c087819f03b253bc550419f821e018c0238811297d043e0238811021e018e181804700c607640798179033e068616b8b02833f0c0c023806303b205e40798191915e2b1a031c0f30606011c0bc80630ac2) (ReplayFast.packedGroup 6 0x133426a8d2910be3452067c08b00c600349ac8187005217640678d290ac222e44388d15085e1bba067c0290bb2023c0458063001a4d640c3886920b2466c63f8d291a8a26ac2b08ced019e1bbc2f3813e811f018c0068b8a811700340c38a5e80e3555c119400d801a05ac038808f02fa168404587b105be05bc10e90a91835022e014800d011605ac038808f02fa067c1e5818700c61da416f81cf105e416408a419f879621d43e281ce82fb003412a408f8416022c038875102d6023c2c382df079600a40b0800d030e15f40be882f1062416482e85ad0386067c0b980e529aa1ae460c820d0a3105f600f85a1184e263c0be420b811e022c038875102d600340c385a110d241642d6817313a21bbc72e817d8476469c618408f811601c43a8816b09fe003401481ad00c62d7c2b2808f07662d642c1820b0b51023e0068063011601c43a8801f16a205ac2d088750f8a0b7c4c78b4f234e2d4a038c029011600340c381ad00c601c412b808f003e309c62d817d043b224462b417d82fa3172047c76900c600a40d68187001a022c0b5821d00e2095c1e585870b421ebc98e81890dde073c4179059118a070c047955718ad095e00f8b5116c205f45ae407180520034045816b043a176412a858704ae20bc1fa8029001a022c0b585d904aa0b7c0c381ad00e2080212bc01f184e31644c7831520ae03f212ac06316b5092e37b86911c22276a117c22d0bbd05f641d820081170034014806302d605f41178b5b04aa161c16f83cb049620bc82c81c301ca022a12acb5b1bce05bc624899318b108be435887520ba1f145ad822f1bce092a117c01f184e31647018c4882fb0034031821d16b6161c0be827b0b4d05f6006821d02fa061c014857d035a16843d7931d1be219f4117424b8796073e0e7816e845f007c11782338dde06ee23781ba839f512c62b417d80c600340b5821d16b6007c0be86f5039e41643fa882f119a08ca0e7c58704f6073a0bec063001a05ac5ad801f02fa41643fa882f119a08cc1d18c2684674e1c07e835b02dd05f60148063030e00340b5821d16b6161c8cd817d045e1bba0bec57d085e04fc0be8677242a499c2669103182d08be4388c48843b05ac006806310d221d43e28b5b001a007c10e898f184d0876462800d01fb0b9c11d8bbd18b603f4618416b801a061c50b41638796161c00f851710d2295c82c88c5141e070c1ee82bd1356282a006c2e5001904560b081ad07661bbc72e85a10b560044266816b01e7469c654408b8afa06b424b85ab099a326c352922704b1003601481ad022a0ecc08a808b001a06fc2c381870052018c00f80f307ea1bbc0b083cb0b0e16842d385ab0a6e1334545810102d62904529944b07ca20bc29f885702c505ae0d6859b086a11bc1e082d51c66261448f4115801a06fc0c380f30b0e125c53d40f38796161c00f886910ea41643e285ad038605cc07282e10186512c51e408b801a06fc0c38029003e022c17281ad01e60ecc2c3811502b3230441683f4822b1da45ea85bf17dd03ce2c386ef04420fd2045c2e50115023e2d085ab09aa04546a881591b1a1ebc1fd8f3a811700a40d6808b0766023a061c01f147e28144c780f2811f00340df83cb0b0e061c00f86ef0442030c417821d05c2169c483808f25ca0f2c2c3801f0b5a070c0b980e501e620ec51e40f3803e28fc528943301e5030e0c381bf001a1bbc014808b02c2168482c88c502d6555c32e80c3152105ae0df81870dde39740068029011605842d08a9514aa030e16a810f018605ac21d87af07824c7433b8df8844308bc434408f8fea2334aab865d147e03f4079408b801a06fc1d28187005215f40d6801f0b4208cc047822114fe11bc1e0808a8443161c24b408f879621d404787c5043a16541d08a5317020882119c3cb0dde092c1198871045f21d416b87c5045d08ce53e82331501092e4178869043a21c453e8233907628e2117c8c507960874aab865d135628b210eca932896290a006c2e50019067e2c383cb038603942d6817305be15f40d6819f02c227443778e5d0b36096421a820d18ea1acc20e86dd0a35083635291a322d612120cfc58705be067c377933f085e237445c8c8c833f168472e88711a02469c64f4071a0b239740148d8d195226ac008400d805206b40068763043a165c389820d13a213c4038818b033d0836006821d0e26061c10682c10aca061c014801f147a29ec36388d10bbe1ac42258010843b061c0df800d041a0b042b286ef0b42095c8d385de814b0f2c2c383a517020d749ad935d05c20b5c1ad817301ca281c517943314a500360df8587074a061c23c8029035a087400683b30dde08bc2b280a4845f061c10682c084430f2c6d5894d117a28ba006c21d041a1cdc0df818704420b040068a7a8443061c106821d037e007c11782208463083c1b7422f803e28f41078a7a84432e041e58a4114fe056c43888691b56259a10ec187151d085604e87bb08c9083e31a8870841b379c17280290bb206fc0c382d714f62a3c515856104d5082e2be84d517362e4c02380d38e1210cc069420187661bba0dfc18700c6095209fc76108de15f40d68595086e157468684f7027d06861e6835c8313058470f84a305a9061e0ec802882ab0f5c1e98c84825f40a480484811ed500a60148b02821f))))) (q (q (q (ReplayFast.packedGroup 6 0x1c461e814f010a05bc26985ab10d6211c05b82a70ac600a403881ad1a86003470f83ff090601aa006c187001a00a40a7816100e202140b780b709a60a9c07e80c31a860b541e0801f03da16ac434905900c6002c46281ad0dde0404aab8ced1a8a06248d182e317d602740d4827706ee0d1a0c4d3fb23461c9421e416f830e01c452f40fd81fa01c46a0414f80e2003407e85a1010a053c00f802902de01c400689dd030e03f403185a10e1e35045c58a5f1a52007c03885870b4e330c43687c110d2416403186c3001620548d1895f12d1052e36184ef029638ba0b7c08500e200344ee806302c6169c435905d10c6350c0388d29003e018c03880fd030e00344ee80290b421c3c0b185a710d2215c82c86ef09da297c00591a30dee50220a7c68b0f62053c81c40fd80e230f40388063010a061c07e816f09a6297a0b7c90b054e161c05b89e481fb03f40388d4282c7160c2c38b86822b0454694414f8cde350a07ec01f00c601c40428187005204945c59359078215fc2b18a5f09a616a4434886b103603f43338783198635140a786b907520bc419d8b57062d03f60318071005200340c3812526b202142b181630dde03f45c58a5f09a616a4435884710d2231482c85a1090e119c6a287d1135a4cb20b1c187005202140388063024a2e2c52f8d451c1a4b94434814fa0b201c40318a5f19da35144d5800a81fb02dc52f40c380e2018c5c540878b0e1f1c334408580e2003469040718312061c042807101860e8c04340c38186061c0428071003e28342c3856309a6067c2d440c380e202140c3801f01861bd40068c4702de021e1e58587029e21a443a90590f8a16b40e1898f270e05cc0728c3106ce021c2ef40c38312030c0c380850b0e01c40a788750f8a263c07e414f8ac616a42698a1681fb21a44628187010a01c401485df029e03f40b18a1c831301c40068c468187061c04283cb0b0e01c40068029003e16846118a0d0ac6134c15894c30b52140c0728869029e41644628c2b0b5a0f74a8f81730d221bdc0618dd50ddd030e0428587003e00340388c230ac6061c50684d30b5221a482c85ad00520ac4281814f185605ec4d58c1e810b0954038c071018606fc2b18187003e0212038c1bf030e030c00f8029001a01c41728a3d05ca158c2c38189106a20b443c85a883130b5c170898f1456280c29e801082fb133c2d5413f8b0a0682082c3cb0b0e2f32045c583179901c6061856300e200a400f81d9037e0216172808b147901c60df80c3005201c404280a5030e0b942c3800d003e2a3448586b1099a299c3248214818700340c382e514e102961e088e681170f2c2c383a526ba4d6c2d3835d01ca0b94170817310ea0da43e280c2810b00a404280a50ac60e940df808b020a07341e5858706ba0da46f64105814a158c0df802903b204144b4856307964d749ad80e505ca50d435840a5811606fc1e58587074a003400f80a51226357c5e68cd0814b00340528029001a076409f40a592ea0f2c9ae935b01ca0b840b9817b031a300a045c1bf00e200a404280290116007c0be80a505ca076453d40a58e6e08c417281d9014905f666c8737046233820b5c52714f5053e0ec813c827f0b9450940dd93d2083c4f8408f97562e6c1078b7681170494014407185ca003400f81870dde01c4045808f0442037406980f1832228da06eca7701a7158caaa408f8116023c54792e505ae034c24c8a2b149e26ac45b40d3801a29c2047c02902c200341e086d910b60b5428d85ff00960b5c34480dd22aa196c54792e51456293c1f093688117018c4f64071830e1bbc0319539011600345368071151e017453d407194da01c2045c00d14da018c00f89f313c20f3407189e3252e1b2412594c480bb1d7c1e581ab10e213b4434880f1b564d7494b86c926b611a4235805d0c2603c2038c2d71ace09ac64940478b060fd4531400d805206b402383b300c6061c006804700e2297c045842f1ff62e2c2c388b91a2901c60388047011600340148063029e2e2c2c385a4808f022c038800d030e00a42be86ef10e2297c3b58d29008e034c68a408b90d24164038800d00c61684047808b027e22cc005413f8116023c43687c110d24164038800d0052018c00f814f0922330c0058d291a82468c40a86c30dee182c676408f90d24164038800d030e018c2d086ef0116023c5c58e5d0016469c6764115841e350a047c08b030e21a482c8071001a00a4031801f011e166c08a8e33001504566f386ef10d2416472e886d0f8215f40d68cc3001633b46948d412346243436186f7058a1d0c1b58bea80e300340388c3c819f196434b87c3113101c6031800d26b2061c01481ad003e033c0388d411986350c1d4888b06fa080469440718b42033c3d7808f00c600349ac818700524c7403885a51a8a35040c486ef0a6a5552038c0290b42033c3d7931d0cfa37c4047800d030e15f40d6801f10d223146a280711a81033e047808b00c600349ac8187005206b400f80cf022a330c6a18d45075215942d484cd09aa345409f86ef07660c8c3178d28827f11bc0068d430aca061c014806310e24b946948ced02c2217c9ed910b1c960e7c45b854b0dba42144d58452822b033c047808b00c600349ac801f10d221ac82c905d23363514661897d1a8619a41d485651c06) (ReplayFast.packedGroup 6 0x143c051803d00650626a37822d08fd054614183b107be1d8c2cd888723461a94083850f12b2054449884c529521a046fa418794a20df4529407d925e01f20c1cb1513a62b743038aa882fb10ac00640f987662c7203ec1d303b60034597807d076251d403480090536140c1be8ca680fb2cbc03e8aa90aca52f203ecb2f00d20034004829b137e0f4c03e89c705fa01a4004829b00fa271c2b283b107be2754aaa810110d627249ad885305ea05cc1a9817d22c2273c0a480f880fb01a41be820f13aa01f44e7417d82ce0ec41ef8763245e043c0be8211228a00940d9834882fb0bd40c9834f05ea0c94102841682f327c41be89ee82df00f460a41598c3e0d520abc5a1024a07920aac5792961051e2698b96818f1c4c3ab40b58706551a043c59b02a901de1f2891680d3077c0ec8b0300d20e8c0e88aa90b0e02d45978891165a021c0a38b1500ee2b742cd80c70296133c585842f164a07d44b481558e2a1cfc34c869f0d9a48ac0eb414b8aca1d741e5858703560e8ca6185a9056e21ac43a837f20ba1f149508307270d051e2b285870606003406390e30cce05644b240c78e622c72043c1d1155201a405a8b2f11222cb42b28303001a16843d68b31010e2b7405f8dcf12ca380c9508667163a1ae48718b15099e22d473e8b0a810f161c1d1800d010e0fd205ac1d1155201a400680c70ac602d458a40c78796161c1d1800d018e113c5e68b2c818f043459880c715ba02fc05a8b15099e2c2c0e283a3017e133c58583bf0796161c0fa805d011625a458e8b2d0aee216c36c80610cf222d438c8bf6818f161c1d1828303e62c5404385a9099e12cc5858969085e07d4592408790d2295c903896880ef4c340064069801a052c2c383cb15d20edc0638b2f0aca0e9c034850300a201dc043859b028e2cb444588b102022c7435c956112d1051e02883cb001a051c126406982960f2c0638b2f001a01a459685bf261a2cc2034c00d261a0034574806912d2052c1e580c7165e0e9c2b285a10f5a2cc497288c3164a4a8414f86b9085e122a03bcb2f0aca01dc59840c795d2003405a8b150ac6031c0288155165a220c080935b166225a40b9814f87ca053c9344155801a021c58a80c700a2158c22f8b3125ca25a4098889b163a052439084ed10e210cc4358b0b10a64252063c00d018e18ec598896925ca2c9414f896925ca2c944bd886902fa18f20a3c83d047a064c2ee8721028d054e1df85770e0a16641df860c829f376c14387408297074455440c78ec60fa406391930b7a130c333867f0eca00ac83341458bf61f5a093c885123104761f091f281f315a42834023877a008a07acc1d04a500f6741803c81db0f2c0aa40c7818e0ce2064c1b10cc1030e0d785cc80530a3c01440518606014205ec145060102ce1818178810f02f41424059808a1154831850b00ce33d43018059085101de1e48daa804706b40114071871a103a01ec39310910036014800d03b62b32014c0b30b0e00340ed80710052032401480870ec601c43b48077001a00f40ed801f15d2030c59640c993a6142458a4071801a076c0438071165d021e0068077010e02cc0ed842f16620f5c5968b250a6a220a03bc00d007a076c03b8b3100fb1e7c2a74077803e003401e81db016601dc2c38ae90752021c0768509162a0e7c333807c81870df410f4087801a076c58580c30aca003401480b30b0e076c00f808715d1030e00681db1616003406180290166076c07680c9165e076c4e984d50b5621a482c88c50fce2b744978b31258e50dc4b440c3801a076c585801f001a076c0618ae90aca00a40598587010f274c47f84d5010e03d42d48b3110d650bc3a28b2c818700340ed8b0b001a00f40ed801f018603b43298219165a2aec0fc863306d63eda076c00d007a076c1a08b2e80e30034422803c80c741640d583d70fa2049c3f5403d80c62b3400681db0079018e0ed800c807b2c7400681db005200f4031811d00e2083c0ab4071965e018e00681db00ee01c4006803d0ac2018c5548587165a125ca5e886915ba03b44629557038901de00681db02dd01c601e8029001a076c03880b300ee1584a5e8adc81eb1f1c56e40c3803e00340ed8ae8816700340ed81c880e30034031801f13da01c451e407781f20032038c5870f460ed42b0801f0b4e21a446280711cfa422c36b86f71b8a22a44ec40719382086c061403d801a076c0388063007a01dc58693271546161c4458b0e80ef01dc01e84d500c6007c554858715d233345974077807a01c4014806302a626fa01ecb0b005200340b7814f0ac213540388063003e2aa40d5858701ea168c434886b10de41644298ae90752061c2908b310ebe0f5c3e893f703d6039c0748b2d15ba052c13c818312d21f8ca1b87b5157607ec0a68077080a02cc01e418789aa15842c385a310d223145988b252aae2cb20b7c02913a5053e3cd842d037103f651f9557148501c600681db00e1033684787331559030e0fc8fc4810b423c10b8aa680e3003408e8071010a0b445988733165d0216038811d00520a6c1078b2e80e3003401487a30372303c03887170c3a1d5a038c00d0f460ed40dc857b0efe303c2b08063003e198c49795390b4e21a4462807129361904314943080e32284066406b80d60a6444f406b88b23f0a014c1df001b)) (q (ReplayFast.packedGroup 6 0x21ac4298503129231ec031c3190a0a1de40a683090622018a02ac00b1955009e0c6800b0fce181c07587ef0fea417446680270ed2159414d8d6719a6264433a932d075600a437f87010d261dc43b986c50f65009e3f3905910d203ac30380910cea35946ae86f70e061be4438876b001a33ec6b18d551a960efc02a86d90aee48ac01340918c0e002c6b34077945601dc052818d15060f4c0488a8b0aca1da400585a114be1eb404380bf1b9e299ca6a86b905b639f450140918aca002c1be8883148501de5158077151a2a2c0488a5f014b076c0c1409194e200341df818d1506161c2b1808725ca017405f8a7b14ce216c36c867905b6293c33f871917ee280a043c00b151d01de0488737031a2a0c00580ed14be01f42b1807680fb03c453b4077831a2a0c0058883151d01bea6989e4806b1a941f49262801700d4005801f20d601f403485a103ca00d400f800b0ec60fa48c981ad0d2a41a4037801f05060fa403e830f23461a94368406f806a007c0058763035a0fa48c9865500d200241db845f01a2365c037403580d2003401a8ae9085600d451e800b0caa00d403b8ce10aca01f42d0906b2346469c5bb8cb7264605ec74a88d905d101de034800b006a063400685f303922ba2037d1a30d4a05ba005c0690016204403b80350a06002c16f800d014a01bc90089d280df0294043800900de00d4281800b079253d49ad8173107a47da052c00b006a204c2814087889e01ba03bc97113d901be037800b102225c4037881113d901be01a85030016204403e800d00de01dc409920121cd01de006842b00ee55542b185651ac901de281800d085601dc408886920b245c472e8a8d149e22c417a91c3030501de05e85630aca3352037c00d014a00d428180770ac201bc574889d19b101be2c3806f1cb6274c043824e80ef1a0c00480350a06002c1e480bd297a4d6c0b991f7050e01da05ed4bd1479029601a8811001a10ac052856319a625e46b181830262040400840a5806a140c006842b0b0e002c1e4955510d241648b88e5d038205cc51e814f149d002e034807d001620440068151171600d428194bd0385002e005881100fa055a005c0690015021e85b87e68017002c03e8b03006a140c408807d014a0684006808724021594a5e8a34814b00d4408807d16e24804006406fa40201ba005c81100fa003400581510389021e0a88a63297a2e3a005c08702a62044006842b00fa046c131800b0b55021e408807d13ba071201ac087014a01a4006906b006a1cb44e940a580fa00d4581408780d2067c01ac0690396003403e80090dde160c2d0816b113a00d4052816307460c0c0798565010e27b40a385a910d641743b882df0d722da487691a7017a1952043c07d00121bbc2c183bd006a02940b183a30b4207d404382df00220f9438a91a702aa064c3fe4087806a02940b1807d0b4200448d380871456299c0a540f380fa0024377816b006a02945d5858302c60e8c03e85a103ea2a3416f80f3002105ae0c6807d0dde160c0b183a3006a01f42d08125035e083c5cd81f519fe469c0b541af806a04942c1816307460c0c03e85a1035e469c04781f5002106be4bb8a8c82c701a40e58163006a0294181807d0b42003444e8151035e071652f8b8b18fe098c3e341afa34642a432a91a70e9202f48764163831a00d4092807d0dde01f408a410394c6083c52d403580d200d40818b2c82a701f46a0403580fa06340818035001a2a2c0e484ac820701a40e68153006a074400681c502c600d40e6857702a606bc3b383030b560b7c43a87c5131e2b740818968835f058c4e94103850621ec1df83eb035e20ac06488eb0206073a0e8c00d001213f20e7c91d0f0637dc93041cd80d205f42c18163049e21d43e281c502c60034a2583c902a641ac56e41c582c601f458141638396054e0348035033e068400681c500fa0634377858302c60da41d18035033e1b8c0e68153172e158c1ae82e712e20f1c5a381890021054e08081530021073601a81c500fa0634377858302c60da41d181cd13ce158c1ae83c702a6278a0e6c07d031a1bbc1d183cb0202022c2b1815314910716006807d031a1bbc2c1816306d20e8c01a819f12f20d740e48406837f160c1b483a314da0d741e589ec82c700340e28035033e06fc0e1816300fa2e2a0b1c07d031a1bbc13185ab10d2040482c81632336072403e815318dd071600681bf006a067c0e1807d031a1bbc0e281c9878206b4019828307d200f68d186a5007a0b2a0e2c07d13ba5554005c86920b2002a0c9c7e911da064c9a941c380fa297a0dfc19f034200d20dcc89d00190686289800c833f01f487341918796158c045418d8012003208dc07d13ca00340808153148900d601a807d061d00d601a81cb033d00d60c8818d00fa01a400680090dde083c1be819f0342227408d806906fa27bc51680350295068664e82df14f9067e0c8818d00fa01a400680090dde0df40d0818d00fa0034004819f0ddd068616f8ade833f0df44ea419180fa01a40c6800d00121bbc1be8d40831b00346c4818d00fa0da4311418d80fa0634641906b00fa01a40048b8f0426063464185a1234d063603e815100d2298ca5e8b8f039601f45834151a9a23fec44e867080fb01a4006807d20d601f40068009076250bc8d186a502a2) (q (ReplayFast.packedGroup 6 0x22e03b80a501c6008c4b44087879a009c718869105ce51bc5a3407d82be48bc00184c680ef072c08c40638016212c023c027001a00a402381db037248043ad807d014a06e4013800d24021d6c03192e5002211e4052800d004e0ad4a38807705ce301a03ec0a5022a330a031c0a50016338c02ec00b1b1a083c6b940478052018c052805d25ca011c2b18cfa80c700a4031804700ba0034013947105ce1e92031c027001a076c014804702a22774371806e80bb011c2b1800d014a009c005899d1302076c3718d2500ba33f472e810120b235a44178885131e335a02ec06f0019011e052804725ca0044023805d004e0f84052800d05060ad403e806309a601dc6aa4063804e544c85f94c28047008c013405d814a011c9728011008e02941eb8583004e0034141810d00120f840ed82630b52559c43486f720b249ec9fb8237047205cc018843d0fd203fc04a815d0351015605c80150685011e02383cb014a015402e8047004e003414183bd035a002c1f088eb00c6338c0af819520d1018e01383e10b42002c1f787ad0796029400682830746022c6c68d671b1625bc3b984d32542199ca6182e70d720aac0728c13028a1d6202ec047014a009c1e5802300ab002c9ad817b1a21008e2bf800d00de018401140478016076c6a24023801a00c42bf87610506002c2d083e1019201bc05c85c9020e008c0ba87ae805301a401481cb13da021c05292e5008e01f40084047814a021c9728027035a00340e581db008e023c02a85831702018c9008d1d1492017452540639702018c82e875f0b06290451c83a70ee61dc402e81c6811f28d44f28d1d25ca291202ac027001a076c02381cb014a002c2bf8061110a290c4f092e500de28ca023c1cb014a011c02a808f013601f4071801080fb00341de8155018205842bc8027050601f204dc0a501ba029407183cd07460034013809b041e292ca3883f106ce280204dc0a5001a009c0ad947117020e8c5038367027d011e0478055001a072c0528103008e2792047c055014a160c013800d03960a0c1de800b152a27cc1d5820f150215e40ed816102aa299406081f514aa01f61f0810f01724e6404d4055801a15fc0308055014a0034013808701c625a4037c0310afe0a0c1de81ad07c2032447581ef017236fc11b8107182901560ed8a5e805301a4014805503b602940e581ad00fa01bc0dc94f515161be45ca888280df168400587ab014a160c0068b810b4e21a4776806e80fb009c00681cb05060ef405281ad0016290c54a8a65017a057c458839700060cb202ac1db0052009c00681cb014a05e41de807d07ae4b940c383e100aa15e40aa810f018202e411b92aa80ab0c0c00580551702083c047407d80fa02ca014c0690052076c1e08761035a009c00585a1001a029414181cb0eb602f40378869017e36b40698a36817f29b44a6406f804e002c82c88c500de41a407e89e0817b009c0058a43152627cc263810114a900a603481db005206344a08a8b1076297a014c02900fb06344a0830300162a4c53281cb03720e8c03e819113e502ce0058a93150229940e58561074604144f9402980d2076c01483030afe06b400585a10f5e37c498e85fd016610ac54181bb0e1d02ce6f8931d0bfa0c0c37886af26c6002c02a887110d24164462800d004e030c141802307c201be32e806e8053002c549800d0396029428981bf00510296034817c8123002c2d082b2811f220c548407580162cc2013c81100d2009a031c587223d011e97283bd02aa0584522810f11da026c0328047199621a202aca3914fa2a0441d8a5a80a300342159201011d009e013805116d20b7c03a405193da009e013801f076e02cc02883d300aa1f9c30390590fea21a446688710ed6018c97292e9012202947298b2d1dce17ac17a8620814b1f9c82c886910e20b7c69481db1639024600f83b719f635542558d6280c7007c0058d671ae6394c5984055804e02cc028801f00c6015453d8e5313a501560058055151d018e028800b151e4b9452782f501660f4c00f83b714e2158c4418a8b1dce29ec02ac3e310e100a60ed8a64804f009c014806300aa05f423c8077193606e456e407787ae1d7c2c381ab0ac213b478e939b252e48cc38080e7019d015602a8063804e00a43f387f5119a018c03b8565012200340dc842b07aa518459740918332068431c4077a97a00a2031c029004e002ca5e8561166206e46b94029947a05f40138029151a083c53d800d113a274a014c1a113a5009e2c381ab00ee009c281819d00521d742b283ab0b5221ac82e87710ee61b1435e805507ae559c71881eb0c26195c477402980aa324c0c6802912822b6a014ce0d10d241649fb819d07ae158c22b8e312ace184c37b86ff0a4606ac2b185871c1a21a43af923308d241649fb817701ce03a42818029014a024403181db15c102460488c82814b039c0748e0d10d6158c1eb875f03560e8c09f81eb0222044c91288930f6a23a43de840b03fa0dfc18287b880c7158c1eb888300c60d040524063805206ac2b185871c1a21a43af923308d241649fb817710d6214c28181db15b223e403140a583b62b7a048c0290ac60f5c4418e0d10d241649fb817319022b5c04886d902c21d5428d8461035102460d585630b0e3834434875f246611a482c93f702ee) (ReplayFast.packedGroup 6 0x330469e8b8900c61fb40de400f8016250400b8011039604941de878b02aa10bc5f3859503ba2fcc29984bb036e13ac06b8149001a01d40048cc11a7a347c6938d1300c615ac20086c7001d004600481dd002e002c4a0803100e201540048071008e00c40ee800b1282005c0348011032e2f5c945803280e3011c0ee800b1282005c2cb871300d200cc0d281a303163a5447684e902d20032034c00b0872250202ac71b0023080c00481cb03ba28ec52e8a8913d6293402a83a31186227400840558012072c0ee800b128228ec52e8a87151227ac5268a6f0746230c2b58011235a4a82008c009147600445434047801610bc4a040338a6615345f984f900a900c60e5800b1282005c2bf83fd0be201842488033008e10e40188e270171011e2bf80610be20ef41f68595086e099c299403397ae01cc3158e27036a01c499480b8803b1b2c3ba8e6304fd005e0ee801700d2003200bc00d001201dc4148009008e1d6c0058941077a06b40198815234632d419e87230e3a4e4c21780ef089224743788017003a13a493a86a70c0a027c11f8081280a3fbc7f98fff08f6300203bc00903ed011e023800d00eb0024894400b8012002c0ee876f00df0774006406980121702031ce031a51002e0ee800a80bb0b9462b40538b22157201ec3e1045a4cf43df871f069a0b4a005c00919ba076c0058047007a072c0048ba300120eac031400b8012002c01e8769001a469c101403d8012014c3c2803d04062a1a01ec00903962e8c0048053008e00f41d1858900b900f6023803d00a2003201ec00b0afe01a401e4053801200f4005805300de361c5d280090746162c8d381f51a1101be0e58009001604f41d18ba70b1601bc0fa8d0a80df002409e8a8918aa15fc034c06100dd014e0048d3d027a34fa01ec00d007a014a031c58b00bb07d46824053808e01460048c52808f002469c403d80120034414800b0caa0fa414183bd0a4206b401e40298f42135a013c3630105007e004876e8023380c53c400d80122a12005c00b03ba0024652400b83ba002c00482df1509002e00481dd03b634e2004c00b0aca011c014800d014a007c013828300d2002402883e700ba25a438186c8801700a405280631b36233441685ab00a6003400f802700f6004400585a10ece225c5974063801a007c013828300d2002402883e700ba25a2029c06900a5011e006801f004e01ec023405d876e2424733818f114a3a0c9bc4051801a01a400f802700f601d2006c011001a2ba2023c011160500360348051008e02942c18027001a0a0c008806300ee0f6c02e85650b4e21a446281851b36074c54f407780c602942c1801100fa159403b85a680fb2c1c0718af680c702942c1801100162be459b85650b4e21a443a90590f8a39744c7908e808f011c028802703a602942c18011005201742b280630b4d01760088b2e80a30144014805d00fa0034004802705060f6c1f7801103a6014c04288690b561dac3b38b0b0d060e7a042c011004e002c4628185010901f6028802900ba014c052800d002202443b385ab00ef21a44628d9b12d10176013800d05060efc0048051021e00a402e8d9503a6014c03b90710d0633aca378953084901de00880270ece16ac031c86913562aa202ec00d00a20244029800d077e029401480510aee004402e883b00c61b6442d80610cf21c649158755123a0b9c3208aba80c70044596405d801a0efc0528011004e2bf42b184d31c1a21a4462914315420f5caab953106b22c1437b82390db2128442d40538022274a028c01100a22c8402e85850b4e21ac82e8869118a018c0298d9b0149018e02e805100222c84013800d014a018c1d183cd027e4a5c1b3869128de01da031c011164216142d38869004e018c57f89ab03a62a92031c011004e002c3998b071356074c066405d80a200440058b23166e083c052405180520144052805d01c625a202ec58500c6017443440638022093a02ec027001a0a0c29080110016231405d83db030a018a028c0a5004e0144290805d008d01d600890e680bb0ed4005800d0506368c838868326c6498461291bd08b61bc2028c011004e063458980510536160c2d3886910d6231482e805d1b36003403a83a3079a04fc94b83670d2201dca37805280ef004455c820f157d01d602880111626063414d85830b4e21ac02e8869118a366c82e807700ea014a03bc18d022a0a6a03ac18d0536017482e8011004e26ac0e98a9c80a3004458980290b0a169c43488c500a20f3436492970dee1a440528d9b12d2009c08e823907c200343f483bf0506028c475891d055e174c1554051814a004458980290b0a169c43488c51b3601445768027001a0a0c0088b130b0a169c43483db030a23140c6800b00c7074c0424051808e004458980290b0a169c434802703a626ac0088aa8808f004401385a1240500a60088074804711bc8d0401180520434013800d0396011c031801103721d6c028401180ee072c052802300222e641e681472ace1c0c4b44011802201dc1e68027001a072c0118b9905060ef403e8b7509a60b9c7189495167901f60d6807c802301dc052800d0396008c5cc80e30022051c04340238046022c03b83cd07de072c00585a1028e023c2b1898316ea049c6d6408f801a072c052956711061c0c5bf888516dd)))) (q (q (ReplayFast.packedGroup 6 0x9c2060c083001203042da8ff0818300242fa85f70c8a030402e80f319ed03062fb85fb010600242da8fc1061a408a058c5b5001102be32b82bb0c2a1a5a055c1690019021e3cc92108107191c04180690206030a000c73b0001020e2fa85f9099a01e603a800880e73b0c07d8ed680df16d4008406d83660092033c3a51599014681b80fb204d0126809902702023cea018c00903c200242b68543032e150429980cf0b6215bc0438049002210840d4871b03c60bd42a4803100e604b419380d100a20edc2ef4031801215b42a181970a8214cc06785b10ade021c0248011084206a438d81e30dee243c9d181d500620bd42a289ff22c60e041c681091c2e037ca5f80f50cea039405784390e41012600480cf0ada065c2a185410a661c6c0f1856f00620bd40d39161076e037c929804900cb024c029c119001901260338025006b4f542ef40318ae6002200cc0d3003200c408c40198012077405f8019021a10bc37780db05ce2c0a00cd1b9006a0124065811900a605a426480d305060b2c1c5838107d20b1c154806d0022006403286830f5251b2036c0cb01a6046414180350092014c0b484c905960b1c0048653227a01b45be817e80db032c0698119050600d4024805302d21324165838b07020aa43298065218a0022032d241250e382c93640538196034c08c8283006a00240ee810d00a60e04a7482a880a7043408c80d300a60a0c95c94e1022a091455d40538506208495b8065055a0aa404f83bf008a43140bf40498196034c25d811c806b043405f80ab0012032c0ee8053009203949ce80df16e6444401a80b1099a01e455d40498012043405f80ab03ba014c06080df273a452c024804b16e6444401a80111d9e0044004859100da17d4041805500dd01b605f82ab0702092460992ab168d014e065805301aa0462029c10d01560024036805280f30b9c03c8b8b0242351206dcc1317c64b945a340538182029c012802d01ba014a060c03f23b102ae08680ab007e48f2055c0cb01a60474065800903ba047c08c80d3261e164408b8113021a36bc6d893e1015615bc41c80c123721ea478c873701b605b400888fd1bf618448d288371e6a21f482840db9bfe0bcc90a40aba7c21a8c141859116e602ac9df80d100220e0402a806f0c9e2494a1440ab96e6012c94780db023602ac04d411f81963c2c08f80d31efe04768dc826480a308b49b980510c361864708411b8b22475c8fd40d3821a202406941198bb60b9c1718c3c822b420c17982ac8223459c3ef410b808a02ca083c045084e04162b6812a81a72fac069800c8173111405c407980f202e2081c4d10171040622180b881ff110405c40fd880602e207dc447017103de31980b88003091c00040f581ea28c203bd28f00ed02960cb80f680bf017c05240038712000a079c0cf2a45031e22e800880f700240f080090c4a0b442ef844f001201ec2c9879d099212e4094800c80f7002446a838f0f3a01ec2cb8713026e031c24f85430aa613c428f407b80121e7403d40f18e1a26a2077c30b00b9014e0d8805281db1cb458140e78ade0022071c56d001103760a1953a81af164400440d385ce0b7463f40838106004600884650171034605c86530021033e2b88008819b100405c40cb83c60022064c46f09ba164435291a30996041c4a740b981720022061c03300190306237876120e21a0c1df91e9242a03548748080817f075400440bd83ba002205dc5431e3d02e60ee8b0a816f4a1caa740b388521fec2134047a0c6180c2ac90e908e210a2018c2830069007e02e80b31b121b1c6b74009816e0024086801f0062011a004c009001902de0ed804681671b043618d7080a715bc2378052809f013c72a40a58c2a4772027c987009e4dba04dc56d2499000630b8000812b02dc5664091846a24746fb408f8cfa3872045c439013d021e3db8493084d021630285b881071934218865281034bf42139063114d01a603481dd162901f61e688ce801b00340ee89d280f74e0c2c987130eae1d4c2fb82a480ef53b425340758ade4852003c0071bae0e641c3802b0cce27da001c39700060c92038d0f312b501be0bf913c80030cdc35481f10e0e0004455880b1c29002600486fc80d300246b0406380160624990907e80bb002466e81dd15d1002e0058425058a365a005d46f001608b410382ad23da17d4049827480170174065800a80bb109402e82a3045a09c4030c0a70246514202ed46f084a08b414180fb014e2dcca31914b28a237dc10391ed0bea09d200dc01b08ee0baa02ac5710f4216da014c5710051014612e86528017002c4ab82f70d29011e0048b2a806700240f086fc806301bc00481dd1a7207740058050803b04d435c886713ea40d200bc05d1a8100463ed8011203a110c8074011888e5422007c54d222d002e0ed80090016250400b81dd0022002400b800f003a00c40ee8203150900c6005933f1281007600589410872268c007c00903ba005c0058941001e004638985f100a9003e0048011039607740058941002e0ef43c581550872042c23b800f003a080c0048a3b145229745438a8913d62e0c53c401d8b2a06b43b0857f00c2157421b84f70992135c00e8448801f0ef400589410022005c0e5878b02aa165407281dd024a003c0b9800d09921e541e280750012) (ReplayFast.packedGroup 6 0x4604e847900b602240498001017a01bc008809908f2000405e945108f900460818479004211dc26580ad1b2e01847b480951bee0ec4076400780de0e7400381a7034605948bf8627085e00b405b80470022013c21c801b12fd001e21784f101560e7401980e3005a02dc05a80b300e6012a000c06f005600ec000800709e24e14ab28077005a02dc20681a700e5001e01d80a3000e13dc21b808e814701bc01d80e700ae00ac0658033017a1ea405385f50bfe1a040088007129610bc0518bb9001e1752053c03b014e001c27b8240814f032c037803b01ce015c01587a90d0e00ec05f8033017a001c149842f0146029a03fc0e7036641ca01dc033001a01fc217803a80ff00ac03f842f016d01fe000807f0056199c05e842f22b601a458f80cd11c5001e23780e7006601bc21c842f005a001c2ae407f81c613c421792be800300ac03785fd000201fc07184f1011610e43ba868b257a1a148e883b702ce36641ca954080ff302403f80cf00ad00062fe802b00de039c03a846f0eea0e74a6390a30dd613dc88b842f026e0004039407b817a2aa2015c0bf017a2aa405d80c9074e030c17282e70cce00ac06580bd00f62aec56680ed28e225a446194ad0ad615a407c806880f701ec05e8b308193032c05e8b02817701bc02a80bd165d02e627880aa8033006400640b78c3a000200ac0df01524152004c015001102d608580088167041400440af820e0022055d20f0011029e088800881470324004409f8176002204dc0b30011013e027800880ab0154004402980520022048ce650011023646b800881171434004408386660022040c43f001101de9b7800880eb20e40044071895e0022037c58f001101ae3cc800880cb137400440578b6e0022029c5b1001101361c890bc808712e433d40018ca600043254013a1ba004c8ff4041885e003a01fc4e1001100561df92f72142247435589a8801f065c0048015007e022c0f184dd0066003c1f08041050642f2020c0bd0266014c9ea85ba801f002400a85b109ba00cc6ec81970e52078c2ca85df014601041df92f721422474355800e808300cc00481e30082034c0064041801200fc0f180330bbe13ec0cb8009002a00fc045804109ba01dc0198dd9015e069c17f80a3005a16c4044945d057e009434784770a5e1ce201fc009002a13740198dd9032e1ca40f180bd0e3651643a985f70c9e4cf4018c0ed001900560cb8057288600540048595032e00c438d85330aae02d402b84b716fa03c45eb87290082431401f80710eaa00441348042802b065c018871b016a002402b8013002a1c8403a40438eaa4aa4156403f832e002402b8031096e43145be80bd008606a4026868b007d010e004805703c600cc032403f80d611f4564403180ae065c00487290082078c019806f01260114021803f218a00c404087a900a60ab420c8c09065d02060cb87270ce6468c20b403180ae01bc0228009007e431402080330b2a16dc2b880310135012e260804b015501be0cb808b00ae065c25b801080af10e40048083017601040cb805705ea02045eb871b175e02d403a80b7034e01bc3a786b681034e8c00480bb03c6065c04587a901020eec0d3807481030bd400480bb0082065c037852b016a02da02bc009010602ec02081e3006602343d08057013e034404083bf00a5015e0cb80090106023427c802509ee078c0198057014e02b405c83bf055e024414e4057801202ec3cc87a10aa601042ca8197099614ac99e8355016a015c9c785cb1c3102e62ef8d97286502360418543008202f42aa85530b2a050400484f909ee078c0198197011a0ccc5eb871b035202d404f91f9267a1d5495486f322be38dc12885de811b065c04580410106150c05e85550aa616540a084f9004a00240f18033032e023447280c50a5606a41aa822f013d0236020868f0106150c05e85550aa616540a08033084e0234295801d13a9023600880410d1e00cc0cb80b90ce600ec4108fc12046023402e40b9801233dc05d4083887202e404181b3018306c401240b9801216540cb85330e36010401985b7006220e42ca85b70ae2026e347903f04b600ec8134083801216540cb85330e3610e402085b3005a008c297842708ee009417f81a7010601ba020c009021e10e40168041004a06cc23b809a808300242b6819709e2059402081a88117194c000808a815f3cec47080b9206d022e04181590c95020e32980012101011e008804700e701cc6d9407585ea065c3e6922f03c2078c41091630086022c15f85de80bf033480d403b820601a2000c0c1010601d42fd85f90bea17dc1218001202e41247e4803b24de1fe43ff883722f2017c25d8f8680bf090c25c904700be3f9413691cd1e7d00060418075018217d42fb86470bf217ec25d84b9000209b400484e5010f258c0064001848609c416680d9231e148406d80011f663fa41868297010e3062000c0af0002185402f80d5044e473c19b8f8a8003412c7e58f89000208948268335239e3ea2057c803100a432444a92d3015e3f2a06dcfd71efa4064057882700bd035630a805f04563dd2060c0751ff9020e041902700eb00242da86470bee17d42fc85fb0106030400480751f823fc4811830d010f17b402e407580ea021c06a8069203e401c06685ae81ab261c28d81a71176)) (q (ReplayFast.packedGroup 5 0x1d7c1e581ab03d60024597400d81c60032007c083001d00460358062801f029401e400d92fe00bc0554003802200cc001800f01960004006917700861d5c39e84fa8007004c001800f801e0042009c0110026069c04f8075015d004e03280110002011421485c906ad004600880490026014479d4013802601bc045805701ce43d2009c0750025004625d8033010d003e000918e801b00fc45d40098ad60b7ca5692a1244619ac989400581ce019490a4003a06e404c07f902680030004217800f0066032c00c40018006000403280048003000c032809d0006039c037802d011233d407080010126032c019801500e2016427c852b004a1d5400e80c5002e0032002c00100f2000e0448093013a00140088025000602c400487570e2e1d6400780bd0066006c01480c701be4d349ea92b28037006c0448093000a004401282890162000c0048757009a008200dc003000a02c40048759034e0274049809b0172003c0658033214e177c13982050109002600280bd019600cc13680430061000e04e80b70066001400180530162024c04481a5017a032c0378011086e0094004801a8007000c00280b1034e0274049809b017202f434780690046007c02f8b1e8047069c04e8093013602e4001868f000a003c00e8e6d0043014c0448093002212c4036852e8023014c0d281a700de12c413040038126022405e80cb0066494c00180250022006a001c0890126494c01281b3034e000c0028053013a026c05c80bd019600cc03784770aba13dc00d8205065617f437584371239006e06f8034800b00cc00681a7013a024c04d80b9000a01a200ac06f00fe03040114011840a0edc8a282aa800b027423c805b0132024c1218001017a040c008826f04da3f040f3801b01fa0334010828f104a0ab401c946328a2018405480150ff202841648171006e3de47c681a5000a3e6a01bcf7f1fb23e4418582b918d1008604e80bd0002026423c805b01be11f200dc4791fd6006c7b282ad0129006e8058fc1052e079ca31945100c200540508f7b02e23e3c01b81ff034a1fe40028f9e8023027423c805b000211f404e801108f2016c00d819b017a00042648021013a040c8034021813211e406f828f28a20284a31809d0206024c12180fd019a2e6c7bf80e901d600847ec81e90c2208a440190c90f6a00e47e0820502e23e4409c850080435144a3188211fe200547e0817101de3e4200dc0bd0002027423c805b0206004426480990126090c097903120123e04a31945101fa0334050801b1fb6208400a8fc125a605c40f387f91f2606940028fa28037027400780bd1fe606947d1833515e1) (q (ReplayFast.packedGroup 4 0x2c0c0018b3125ca20ec4b4805d10b20012001c0010196001c04b858b017a2c0c0488b2f074e000c01389688007000405e80cb1606024459783a723461bdc8548007012e162c1e58003001221742048295105e05cc07b9059157639e4072800e8013000405e90a901960024581400380021a9405e80cb1606024459791a32152000c004c36d1576004400b4003800200fc37b80cb000e025c05e8b03079622b442e8b1d105e416473c80e50006489c149847708660032003c007008225a2003c0010032005405e80cb16060f2c1b180071662163437d8181085e1e1c03e805d11960dd4033881f067e002c1118abb016e46da003c001017a032c58183cb0ec602448548b2f20de2c742e28007007e002200ac0bd01960052003c00700331cdc000c0bf0001005607680c280170b9c061400980663762001c0d7099500060648015017a0004058803f00050006000808d002500060098001000b030c1738aba8003005c06b8055165e00cc00483ef00f62cc40409471105e25a442e92e506b61bbc02e8001073a00ac217908d1c7a5304002400981ae015403d8017165e2cc401980d7074e0154005806907de25a400492e502e61bbc21b80f1000200ec10484e2802f04ec0614015817a2cb2009c72d0185002606193f70fea23343f7905d0b1a) (ReplayFast.packedGroup 0 0x2fc05e8aa9019602f458180130002032c0038097017a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35283 : (runProg 6 (evenMask 217) (s35283,get4 s35283 0) p35283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h44 h56 h64 h76 h80 h92 h99 h103 h108 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s35283 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,(R (R Z7722 u64 64) u92 92),(R u1 Z3 1)⟩,⟨Z906,Z4792,Z906,Z906⟩,⟨Z1723,Z5385,Z1723,Z1723⟩,⟨(R u113 Z2555 113),Z6140,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3795,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1065,Z4888,Z1065,Z1065⟩,⟨Z1943,Z5539,Z1943,Z1943⟩,⟨Z2779,Z6442,Z2779,Z2779⟩⟩,⟨⟨(R u103 Z342 103),(R (R (R Z4174 u14 14) u56 56) u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1304,(R Z5142 u14 14),Z1304,Z1304⟩,⟨Z2156,Z5691,Z2156,Z2156⟩,⟨Z3016,Z6713,Z3016,Z3016⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4539 u56 56) u120 120),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1484 93),Z5258,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2381,(R (R Z5863 u56 56) u120 120),Z2381,Z2381⟩,⟨Z3208,Z7146,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3581,(R (R Z7799 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z934,Z4814,Z934,Z934⟩,⟨Z1757,Z5433,Z1757,Z1757⟩,⟨(R u113 Z2612 113),Z6202,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z194,Z3850,Z194,Z194⟩,⟨Z1131,(R Z5062 u14 14),Z1131,Z1131⟩,⟨Z1968,Z5571,Z1968,Z1968⟩,⟨Z2831,(R (R Z6530 u64 64) u92 92),Z2831,Z2831⟩⟩,⟨⟨(R Z375 u16 16),Z4247,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1351,(R Z5176 u14 14),Z1351,Z1351⟩,⟨Z2189,(R (R Z5721 u56 56) u120 120),Z2189,Z2189⟩,⟨Z3041,(R Z6817 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z564,(R (R Z4659 u56 56) u120 120),Z564,Z564⟩,⟨Z1500,Z5302,Z1500,Z1500⟩,⟨Z2435,Z5976,Z2435,Z2435⟩,⟨Z3302,(R (R Z7370 u44 44) u108 108),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R (R (R Z7832 u44 44) u64 64) u108 108),(R u65 Z63 65)⟩,⟨Z988,Z4836,Z988,Z988⟩,⟨Z1830,Z5462,Z1830,Z1830⟩,⟨Z2663,Z6288,Z2663,Z2663⟩⟩,⟨⟨Z281,Z3878,Z281,Z281⟩,⟨Z1186,(R Z5087 u14 14),Z1186,Z1186⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5603,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2959,(R Z6566 u64 64),Z2959,Z2959⟩⟩,⟨⟨(R u65 Z446 65),Z4362,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,Z5197,Z1383,Z1383⟩,⟨(R u109 Z2313 109),(R (R Z5747 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3073 u44 44) u64 64),Z6893,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4752 u14 14),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1536 93),Z5325,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2497 49),(R Z6026 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3333,(R (R Z7539 u44 44) u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3733,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1006 24),Z4856,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1860,Z5508,Z1860,Z1860⟩,⟨(R u113 Z2719 113),(R Z6400 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z298,Z4023,Z298,Z298⟩,⟨(R u24 Z1212 24),(R Z5113 u14 14),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u103 Z2061 103),(R (R Z5648 u56 56) u120 120),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2988,(R (R Z6640 u44 44) u108 108),Z2988,Z2988⟩⟩,⟨⟨(R u76 Z498 76),Z4443,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1418,Z5221,Z1418,Z1418⟩,⟨(R u45 Z2330 45),(R (R Z5807 u56 56) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6984 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4771,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1590 93),Z5353,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z6078,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3413,(R (R (R Z7617 u44 44) u64 64) u108 108),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3505,Z7742,(R u1 Z9 1)⟩,⟨Z922,Z4798,Z922,Z922⟩,⟨Z1730,Z5401,Z1730,Z1730⟩,⟨Z2574,Z6148,Z2574,Z2574⟩⟩,⟨⟨(R u76 Z175 76),Z3810,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u93 Z1082 93),Z4897,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1950,(R (R Z5547 u56 56) u120 120),Z1950,Z1950⟩,⟨(R Z2783 u120 120),(R Z6494 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u103 Z346 103),Z4195,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1317,(R Z5147 u14 14),Z1317,Z1317⟩,⟨Z2161,Z5700,Z2161,Z2161⟩,⟨Z3025,Z6740,Z3025,Z3025⟩⟩,⟨⟨(R u76 Z541 76),Z4595,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1488 93),Z5263,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2394 45),(R (R Z5869 u56 56) u120 120),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3235 u64 64),(R Z7169 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,Z7803,(R u1 Z36 1)⟩,⟨Z959,Z4821,Z959,Z959⟩,⟨(R Z1761 u97 97),Z5441,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2616 113),Z6222,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3856,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1142 u88 88),(R (R (R Z5069 u14 14) u56 56) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1973,(R (R Z5582 u56 56) u120 120),Z1973,Z1973⟩,⟨(R u49 Z2895 49),(R (R Z6542 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4298 u56 56) u120 120),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1356 u92 92),(R Z5181 u14 14),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2212 u44 44),(R (R Z5734 u56 56) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3045,(R Z6834 u92 92),Z3045,Z3045⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4687,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1505 29),(R (R Z5307 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5988 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3312 u120 120),(R Z7394 u64 64),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R Z7847 u64 64),(R u65 Z67 65)⟩,⟨Z992,Z4840,Z992,Z992⟩,⟨(R (R Z1839 u35 35) u44 44),(R (R Z5490 u56 56) u120 120),(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨Z2674,(R Z6360 u92 92),Z2674,Z2674⟩⟩,⟨⟨Z286,Z3882,Z286,Z286⟩,⟨(R Z1195 u88 88),(R Z5093 u14 14),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5614,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2970,Z6608,Z2970,Z2970⟩⟩,⟨⟨Z459,Z4377,Z459,Z459⟩,⟨Z1403,Z5205,Z1403,Z1403⟩,⟨(R u109 Z2317 109),Z5752,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3079,Z6912,Z3079,Z3079⟩⟩,⟨⟨Z776,(R Z4756 u14 14),Z776,Z776⟩,⟨(R u29 Z1555 29),Z5330,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),Z6038,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3351,(R Z7560 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1018,Z4866,Z1018,Z1018⟩,⟨(R u45 Z1879 45),Z5514,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2743,Z6412,Z2743,Z2743⟩⟩,⟨⟨Z305,(R (R Z4035 u56 56) u120 120),Z305,Z305⟩,⟨(R u24 Z1222 24),(R (R (R Z5123 u14 14) u56 56) u120 120),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R Z2082 u120 120),Z5657,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2992,(R (R Z6648 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z502,Z4478,Z502,Z502⟩,⟨Z1426,(R (R Z5231 u56 56) u120 120),Z1426,Z1426⟩,⟨(R u45 Z2335 45),Z5815,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3158,(R (R Z7009 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4777,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1594 93),Z5366,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2527 49),Z6086,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3428,(R Z7631 u64 64),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3545,(R (R Z7749 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z926,Z4802,Z926,Z926⟩,⟨Z1736,(R (R Z5413 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u49 Z2579 49),Z6160,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z180,Z3818,Z180,Z180⟩,⟨(R u24 Z1099 24),Z4901,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1957,Z5552,Z1957,Z1957⟩,⟨Z2787,(R (R (R Z6506 u44 44) u92 92) u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u24 Z356 24),Z4218,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1326,(R Z5156 u14 14),Z1326,Z1326⟩,⟨Z2180,(R (R Z5704 u56 56) u120 120),Z2180,Z2180⟩,⟨Z3030,(R (R Z6799 u44 44) u108 108),Z3030,Z3030⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4605 u56 56) u120 120),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1492 93),Z5267,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5954,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3260,(R (R Z7265 u44 44) u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R (R Z7818 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z969,Z4825,Z969,Z969⟩,⟨(R u103 (R u99 Z1797 99) 103),(R (R Z5450 u56 56) u120 120),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨Z2644,Z6242,Z2644,Z2644⟩⟩,⟨⟨Z247,Z3864,Z247,Z247⟩,⟨Z1146,(R Z5073 u14 14),Z1146,Z1146⟩,⟨(R u103 (R u99 Z2004 99) 103),Z5588,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R u113 Z2933 113),Z6548,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z392,Z4318,Z392,Z392⟩,⟨Z1360,(R (R (R Z5189 u14 14) u56 56) u120 120),Z1360,Z1360⟩,⟨(R u99 Z2235 99),(R (R Z5739 u56 56) u120 120),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3049,(R (R Z6856 u44 44) u108 108),Z3049,Z3049⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4707,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),Z5314,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2476 80),Z6000,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3316 u120 120),Z7496,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3696,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z997,Z4846,Z997,Z997⟩,⟨(R u99 Z1845 99),(R (R Z5495 u56 56) u120 120),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2678,Z6378,Z2678,Z2678⟩⟩,⟨⟨Z290,(R Z3978 u14 14),Z290,Z290⟩,⟨(R Z1199 u88 88),(R Z5100 u14 14),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2043,Z5619,Z2043,Z2043⟩,⟨Z2978,Z6620,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4406 u56 56) u120 120),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1408 u92 92),Z5209,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2321 109),(R (R Z5785 u56 56) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3099 u108 108),(R Z6931 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4763 u14 14),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1566 29),Z5337,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),Z6052,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3357,(R Z7582 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3762,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z4872 u56 56) u120 120),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u109 Z1905 109),Z5522,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2756 u56 56),(R (R Z6424 u44 44) u108 108),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z323 u39 39),Z4047,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1255 29),(R Z5131 u14 14),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),Z5661,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2996,Z6658,Z2996,Z2996⟩⟩,⟨⟨Z510,Z4507,Z510,Z510⟩,⟨(R Z1439 u12 12),Z5236,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2358 109),(R (R Z5848 u56 56) u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3181 u64 64),(R (R (R Z7021 u44 44) u64 64) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4782,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5372,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),Z6114,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3463,(R (R (R Z7705 u44 44) u92 92) u108 108),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3555,(R Z7765 u64 64),(R u65 Z22 65)⟩,⟨Z930,Z4810,Z930,Z930⟩,⟨Z1752,(R (R Z5427 u56 56) u120 120),Z1752,Z1752⟩,⟨(R u113 Z2602 113),Z6180,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3824,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u24 Z1111 24),(R Z5058 u14 14),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1964,Z5558,Z1964,Z1964⟩,⟨(R u103 Z2827 103),(R Z6516 u92 92),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u24 Z365 24),Z4235,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1341,(R Z5163 u14 14),Z1341,Z1341⟩,⟨(R Z2185 u108 108),Z5715,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3034,Z6810,Z3034,Z3034⟩⟩,⟨⟨Z551,Z4615,Z551,Z551⟩,⟨(R u93 Z1496 93),Z5283,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),Z5962,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3293,Z7315,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R (R (R Z7826 u44 44) u64 64) u108 108),(R u1 Z44 1)⟩,⟨Z980,Z4831,Z980,Z980⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5457,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2652,(R (R Z6268 u44 44) u108 108),Z2652,Z2652⟩⟩,⟨⟨(R Z268 u14 14),Z3874,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u24 Z1154 24),(R Z5081 u14 14),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 (R u99 Z2009 99) 103),Z5596,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z2946,Z6558,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z408 1),Z4350,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1370,Z5193,Z1370,Z1370⟩,⟨(R u45 Z2299 45),(R (R Z5743 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3054,(R (R Z6863 u44 44) u108 108),Z3054,Z3054⟩⟩,⟨⟨Z724,(R (R Z4719 u56 56) u120 120),Z724,Z724⟩,⟨(R u93 Z1532 93),Z5318,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),Z6008,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3321,(R Z7517 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3718,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1001 24),Z4850,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u99 Z1851 99),(R (R Z5504 u56 56) u120 120),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u49 Z2693 49),Z6390,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z294,Z3994,Z294,Z294⟩,⟨(R u24 Z1204 24),(R Z5108 u14 14),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R (R Z2054 u39 39) u56 56),(R (R Z5634 u56 56) u120 120),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨Z2984,(R (R Z6632 u44 44) u108 108),Z2984,Z2984⟩⟩,⟨⟨Z492,Z4418,Z492,Z492⟩,⟨Z1412,Z5216,Z1412,Z1412⟩,⟨(R u109 Z2325 109),Z5800,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z6958 u64 64),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4767 u14 14),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u93 Z1580 93),Z5341,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2517 113),Z6070,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3382,(R (R Z7605 u44 44) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z160,Z3769,Z160,Z160⟩,⟨(R (R Z1040 u88 88) u92 92),Z4884,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1924,Z5533,Z1924,Z1924⟩,⟨Z2769,Z6434,Z2769,Z2769⟩⟩,⟨⟨(R u103 Z333 103),(R Z4133 u14 14),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1287 93),(R Z5137 u14 14),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),Z5673,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3005,(R Z6688 u64 64),Z3005,Z3005⟩⟩,⟨⟨Z530,Z4531,Z530,Z530⟩,⟨(R u29 Z1472 29),Z5244,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2362 109),(R (R Z5853 u56 56) u120 120),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3201,(R Z7120 u92 92),Z3201,Z3201⟩⟩,⟨⟨Z894,Z4787,Z894,Z894⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5378 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),(R Z6128 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3488,(R (R (R Z7715 u44 44) u92 92) u108 108),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,(R (R Z7731 u64 64) u92 92),(R u1 Z4 1)⟩,⟨Z907,(R (R Z4795 u56 56) u120 120),Z907,Z907⟩,⟨Z1725,(R (R Z5386 u56 56) u120 120),Z1725,Z1725⟩,⟨(R u113 Z2556 113),(R (R Z6142 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3797,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1070 93),(R (R Z4890 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1946,Z5540,Z1946,Z1946⟩,⟨Z2780,Z6444,Z2780,Z2780⟩⟩,⟨⟨Z343,(R (R (R Z4175 u14 14) u56 56) u120 120),Z343,Z343⟩,⟨Z1307,(R (R (R Z5144 u14 14) u56 56) u120 120),Z1307,Z1307⟩,⟨(R Z2157 u44 44),(R (R Z5694 u56 56) u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3018,Z6723,Z3018,Z3018⟩⟩,⟨⟨(R Z536 u12 12),Z4547,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1485 93),Z5259,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),(R (R Z5864 u56 56) u120 120),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3209,(R Z7151 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3582,(R (R Z7800 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z936,Z4815,Z936,Z936⟩,⟨Z1758,Z5434,Z1758,Z1758⟩,⟨(R u113 (R u99 Z2613 99) 113),(R (R Z6207 u44 44) u108 108),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3852,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1138,(R Z5063 u14 14),Z1138,Z1138⟩,⟨Z1969,(R (R Z5573 u56 56) u120 120),Z1969,Z1969⟩,⟨(R u103 Z2832 103),Z6538,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z380,Z4251,Z380,Z380⟩,⟨Z1353,(R Z5177 u14 14),Z1353,Z1353⟩,⟨Z2205,Z5723,Z2205,Z2205⟩,⟨Z3042,(R Z6831 u92 92),Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4667,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1501 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5978,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3303,Z7371,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R Z7841 u64 64),(R u65 Z64 65)⟩,⟨Z989,Z4837,Z989,Z989⟩,⟨Z1831,Z5463,Z1831,Z1831⟩,⟨Z2668,(R Z6290 u64 64),Z2668,Z2668⟩⟩,⟨⟨Z282,Z3879,Z282,Z282⟩,⟨Z1187,(R Z5088 u14 14),Z1187,Z1187⟩,⟨(R u103 Z2019 103),(R (R Z5604 u56 56) u120 120),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2962,(R (R Z6602 u44 44) u108 108),Z2962,Z2962⟩⟩,⟨⟨(R u65 Z447 65),Z4363,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1400,Z5198,Z1400,Z1400⟩,⟨(R u109 Z2314 109),(R (R Z5748 u56 56) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z6894 u44 44) u108 108),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4753 u14 14),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1552,Z5326,Z1552,Z1552⟩,⟨(R u49 Z2500 49),(R Z6028 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3334,(R (R Z7547 u44 44) u108 108),Z3334,Z3334⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1007 24),Z4857,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1863,Z5510,Z1863,Z1863⟩,⟨(R u113 Z2720 113),(R Z6406 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z299,Z4027,Z299,Z299⟩,⟨(R u24 Z1213 24),(R Z5114 u14 14),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u103 Z2063 103),(R (R Z5649 u56 56) u120 120),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2989,(R (R Z6642 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z499 76),Z4451,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1420,Z5222,Z1420,Z1420⟩,⟨(R u45 Z2331 45),(R (R Z5811 u56 56) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6987 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4772,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1591 93),(R (R Z5359 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),Z6080,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3424,(R Z7622 u64 64),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3506,Z7743,(R u1 Z11 1)⟩,⟨Z923,Z4799,Z923,Z923⟩,⟨Z1731,(R (R Z5404 u56 56) u120 120),Z1731,Z1731⟩,⟨Z2575,Z6152,Z2575,Z2575⟩⟩,⟨⟨(R u76 Z176 76),Z3811,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1083 93),(R (R Z4898 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1951,Z5548,Z1951,Z1951⟩,⟨(R Z2784 u120 120),(R Z6496 u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z347,Z4203,Z347,Z347⟩,⟨Z1321,(R (R (R Z5153 u14 14) u56 56) u120 120),Z1321,Z1321⟩,⟨Z2170,Z5701,Z2170,Z2170⟩,⟨Z3026,(R (R Z6741 u44 44) u108 108),Z3026,Z3026⟩⟩,⟨⟨(R u76 Z542 76),Z4598,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1489 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),(R (R Z5870 u56 56) u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3242,(R Z7172 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,(R Z7807 u64 64),(R u1 Z37 1)⟩,⟨Z960,(R (R Z4822 u56 56) u120 120),Z960,Z960⟩,⟨(R Z1762 u97 97),Z5442,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6224,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3857,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1143 u88 88),(R Z5070 u14 14),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1974,(R (R Z5583 u56 56) u120 120),Z1974,Z1974⟩,⟨(R u113 Z2921 113),(R (R Z6543 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z386,Z4310,Z386,Z386⟩,⟨(R Z1357 u92 92),(R (R (R Z5183 u14 14) u56 56) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u99 Z2229 99),Z5735,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3046,(R (R Z6838 u64 64) u92 92),Z3046,Z3046⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4694 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),(R (R Z5308 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5990,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3313,(R Z7490 u92 92),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R Z7850 u64 64),(R u65 Z68 65)⟩,⟨(R u24 Z994 24),Z4842,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1840 u35 35) u44 44),Z5491,(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,⟨(R Z2675 u120 120),Z6362,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z287,Z3883,Z287,Z287⟩,⟨(R Z1196 u88 88),(R Z5095 u14 14),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2027 103),Z5615,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2973,Z6614,Z2973,Z2973⟩⟩,⟨⟨Z469,Z4381,Z469,Z469⟩,⟨Z1404,Z5206,Z1404,Z1404⟩,⟨(R u109 Z2318 109),(R (R Z5757 u56 56) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3080,(R Z6916 u64 64),Z3080,Z3080⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4757 u14 14),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1556 29),Z5333,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),Z6046,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3352,(R Z7563 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1019,Z4867,Z1019,Z1019⟩,⟨(R u45 Z1880 45),(R (R Z5517 u56 56) u120 120),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2751,Z6418,Z2751,Z2751⟩⟩,⟨⟨Z308,Z4039,Z308,Z308⟩,⟨(R (R u24 Z1224 24) u56 56),(R Z5126 u14 14),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2083,Z5658,Z2083,Z2083⟩,⟨Z2993,(R (R (R Z6650 u44 44) u64 64) u108 108),Z2993,Z2993⟩⟩,⟨⟨Z503,(R (R Z4497 u56 56) u120 120),Z503,Z503⟩,⟨Z1428,Z5233,Z1428,Z1428⟩,⟨(R u45 Z2337 45),Z5816,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3176,Z7010,Z3176,Z3176⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4779,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1595 93),(R (R Z5369 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2528 49),(R Z6098 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3430,(R Z7689 u92 92),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,(R (R (R Z7753 u44 44) u64 64) u108 108),(R u65 Z19 65)⟩,⟨Z927,Z4804,Z927,Z927⟩,⟨Z1737,(R (R Z5414 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u49 Z2586 49),(R Z6166 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3820,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1102,Z4902,Z1102,Z1102⟩,⟨Z1961,(R (R Z5555 u56 56) u120 120),Z1961,Z1961⟩,⟨Z2802,(R (R (R Z6508 u44 44) u92 92) u108 108),Z2802,Z2802⟩⟩,⟨⟨(R u24 Z359 24),Z4219,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1327,(R Z5158 u14 14),Z1327,Z1327⟩,⟨Z2182,Z5712,Z2182,Z2182⟩,⟨Z3031,Z6801,Z3031,Z3031⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4606 u56 56) u120 120),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1493 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),Z5956,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3261,Z7266,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R (R Z7820 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z970,Z4826,Z970,Z970⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5451,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2648,Z6254,Z2648,Z2648⟩⟩,⟨⟨Z259,Z3866,Z259,Z259⟩,⟨(R Z1147 u88 88),(R Z5074 u14 14),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2006 103),Z5591,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2934 113),Z6552,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z394 80),Z4322,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1363,(R Z5190 u14 14),Z1363,Z1363⟩,⟨(R Z2238 u108 108),Z5740,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3050,Z6857,Z3050,Z3050⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4711 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),Z5315,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u80 Z2477 80),(R (R Z6002 u44 44) u108 108),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3317,(R Z7500 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z87,Z3708,Z87,Z87⟩,⟨Z998,Z4847,Z998,Z998⟩,⟨(R u99 Z1847 99),(R (R Z5499 u56 56) u120 120),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z2679 u120 120),Z6382,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z291,Z3983,Z291,Z291⟩,⟨Z1200,(R Z5101 u14 14),Z1200,Z1200⟩,⟨Z2045,(R (R Z5621 u56 56) u120 120),Z2045,Z2045⟩,⟨Z2979,Z6624,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4407 u56 56) u120 120),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1409 u92 92),Z5210,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2322 109),Z5796,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3101 u92 92) u108 108),Z6946,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R (R Z4764 u14 14) u56 56) u120 120),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1567 29),Z5338,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),(R Z6058 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3359,(R Z7583 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3763,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4873,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z1906 109),(R (R Z5528 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2757 u56 56),Z6426,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z329,(R Z4122 u14 14),Z329,Z329⟩,⟨Z1278,(R (R (R Z5134 u14 14) u56 56) u120 120),Z1278,Z1278⟩,⟨(R u109 Z2115 109),Z5662,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2997,Z6660,Z2997,Z2997⟩⟩,⟨⟨Z512,Z4511,Z512,Z512⟩,⟨(R u29 Z1468 29),Z5237,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2359 109),(R (R Z5849 u56 56) u120 120),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3182 u64 64),(R Z7035 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4783,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1642 80),Z5373,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2532 49),Z6118,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3464,(R Z7706 u92 92),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,(R Z7767 u64 64),(R u65 Z24 65)⟩,⟨Z931,Z4811,Z931,Z931⟩,⟨Z1753,Z5429,Z1753,Z1753⟩,⟨(R u113 Z2603 113),Z6182,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3825,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1114,(R Z5059 u14 14),Z1114,Z1114⟩,⟨Z1965,(R (R Z5568 u56 56) u120 120),Z1965,Z1965⟩,⟨Z2828,(R Z6520 u92 92),Z2828,Z2828⟩⟩,⟨⟨Z366,(R (R Z4238 u56 56) u120 120),Z366,Z366⟩,⟨Z1342,(R Z5164 u14 14),Z1342,Z1342⟩,⟨(R Z2186 u108 108),Z5716,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3035,(R (R Z6811 u44 44) u108 108),Z3035,Z3035⟩⟩,⟨⟨Z554,Z4618,Z554,Z554⟩,⟨(R u93 Z1497 93),(R (R Z5294 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5966,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3294,(R Z7345 u92 92),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R (R (R Z7829 u44 44) u64 64) u108 108),(R u1 Z45 1)⟩,⟨Z983,Z4833,Z983,Z983⟩,⟨(R u103 (R u99 Z1810 99) 103),Z5458,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R Z2653 u56 56),Z6272,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z270,Z3875,Z270,Z270⟩,⟨(R u24 Z1155 24),(R (R (R Z5084 u14 14) u56 56) u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 (R u99 Z2010 99) 103),Z5598,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2952,Z6560,Z2952,Z2952⟩⟩,⟨⟨(R u1 Z420 1),Z4351,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1376,Z5194,Z1376,Z1376⟩,⟨(R u45 Z2303 45),Z5744,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3056,(R (R (R Z6868 u44 44) u64 64) u108 108),Z3056,Z3056⟩⟩,⟨⟨Z741,Z4723,Z741,Z741⟩,⟨(R u93 Z1533 93),Z5320,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2493 49),Z6014,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3325,(R (R Z7521 u64 64) u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1002 24),Z4852,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u99 Z1854 99),(R (R Z5505 u56 56) u120 120),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u113 Z2708 113),Z6392,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z295,Z3998,Z295,Z295⟩,⟨(R u24 Z1206 24),(R Z5109 u14 14),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u103 Z2057 103),(R (R Z5639 u56 56) u120 120),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2985,(R (R Z6634 u44 44) u108 108),Z2985,Z2985⟩⟩,⟨⟨Z495,Z4419,Z495,Z495⟩,⟨Z1414,(R (R Z5218 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u109 Z2326 109),Z5801,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3105,Z6963,Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4768,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1581 93),Z5342,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),Z6072,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3385,Z7606,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3773,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z4885 u56 56) u120 120),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1936,Z5535,Z1936,Z1936⟩,⟨Z2770,Z6436,Z2770,Z2770⟩⟩,⟨⟨(R u103 Z336 103),(R Z4134 u14 14),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1292 93),(R Z5138 u14 14),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2128 109),(R (R Z5676 u56 56) u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3006,Z6694,Z3006,Z3006⟩⟩,⟨⟨Z531,Z4535,Z531,Z531⟩,⟨(R u29 Z1475 29),Z5247,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2363 109),(R (R Z5857 u56 56) u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3205,Z7129,Z3205,Z3205⟩⟩,⟨⟨Z900,Z4788,Z900,Z900⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5380,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2552 113),Z6130,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3489,(R (R (R Z7716 u44 44) u92 92) u108 108),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3501,(R (R Z7732 u64 64) u92 92),(R u1 Z7 1)⟩,⟨Z920,Z4796,Z920,Z920⟩,⟨Z1727,Z5388,Z1727,Z1727⟩,⟨(R u113 Z2557 113),(R (R Z6144 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3799,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u93 Z1076 93),(R (R Z4894 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1947,Z5541,Z1947,Z1947⟩,⟨(R Z2781 u120 120),(R Z6446 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4186 u14 14),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1310,(R Z5145 u14 14),Z1310,Z1310⟩,⟨(R Z2158 u44 44),(R (R Z5698 u56 56) u120 120),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3021,(R (R Z6724 u44 44) u108 108),Z3021,Z3021⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4574 u56 56) u120 120),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1486 93),Z5261,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2385 45),(R (R Z5865 u56 56) u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3211,(R (R (R Z7157 u44 44) u64 64) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3585,(R (R Z7801 u44 44) u108 108),(R (R u65 Z34 65) u97 97)⟩,⟨Z957,Z4816,Z957,Z957⟩,⟨(R Z1759 u97 97),Z5436,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2614 113),(R (R Z6208 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3854,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1139,(R Z5066 u14 14),Z1139,Z1139⟩,⟨Z1971,(R (R Z5577 u56 56) u120 120),Z1971,Z1971⟩,⟨(R u103 Z2833 103),Z6540,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 Z381 80),Z4254,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1354 u92 92),(R (R (R Z5179 u14 14) u56 56) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z2210 u35 35) u44 44),Z5724,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z3043,(R (R (R Z6832 u44 44) u92 92) u108 108),Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4675,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1502 29),Z5305,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5980,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3306,(R Z7376 u64 64),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R Z7842 u64 64),(R u65 Z65 65)⟩,⟨(R u24 Z990 24),Z4838,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1834,Z5474,Z1834,Z1834⟩,⟨Z2669,Z6350,Z2669,Z2669⟩⟩,⟨⟨Z283,Z3880,Z283,Z283⟩,⟨Z1190,(R Z5090 u14 14),Z1190,Z1190⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5605,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2964,(R (R Z6604 u44 44) u108 108),Z2964,Z2964⟩⟩,⟨⟨(R u65 Z452 65),Z4366,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1401,Z5201,Z1401,Z1401⟩,⟨(R u109 Z2315 109),(R (R Z5749 u56 56) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z6900 u64 64),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4754 u14 14),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1553,Z5327,Z1553,Z1553⟩,⟨(R u49 Z2502 49),Z6030,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3339,(R (R (R Z7551 u44 44) u64 64) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3737,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1008 24),Z4858,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1870 u108 108),Z5511,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2731,(R Z6408 u92 92),Z2731,Z2731⟩⟩,⟨⟨Z300,Z4031,Z300,Z300⟩,⟨(R u24 Z1215 24),(R Z5115 u14 14),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u103 Z2065 103),Z5653,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2990,(R (R Z6644 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4455 u56 56) u120 120),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1422,Z5224,Z1422,Z1422⟩,⟨(R u45 Z2332 45),(R (R Z5812 u56 56) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6993,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z827 80),Z4773,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u93 Z1592 93),Z5360,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),Z6082,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3425,(R Z7626 u64 64),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3519,(R Z7747 u64 64),(R u1 Z15 1)⟩,⟨Z924,Z4800,Z924,Z924⟩,⟨Z1734,(R (R Z5408 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u49 Z2576 49),Z6154,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3813,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1091,(R (R Z4899 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1954,Z5549,Z1954,Z1954⟩,⟨Z2785,(R Z6502 u92 92),Z2785,Z2785⟩⟩,⟨⟨Z353,Z4207,Z353,Z353⟩,⟨Z1322,(R Z5154 u14 14),Z1322,Z1322⟩,⟨Z2171,(R (R Z5702 u56 56) u120 120),Z2171,Z2171⟩,⟨Z3028,(R Z6747 u64 64),Z3028,Z3028⟩⟩,⟨⟨(R u76 Z543 76),Z4599,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1490 93),Z5265,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2398 45),(R (R Z5871 u56 56) u120 120),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3258,(R Z7240 u92 92),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,Z7815,(R u1 Z38 1)⟩,⟨Z967,Z4823,Z967,Z967⟩,⟨(R Z1763 u97 97),Z5443,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2628,Z6226,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1144 u88 88),(R Z5071 u14 14),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1975,Z5586,Z1975,Z1975⟩,⟨(R u113 Z2927 113),(R (R Z6544 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z388 80),Z4311,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1358,(R (R (R Z5187 u14 14) u56 56) u120 120),Z1358,Z1358⟩,⟨(R u99 Z2230 99),Z5736,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3047,(R (R Z6841 u44 44) u108 108),Z3047,Z3047⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4695 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1509 29),(R (R Z5309 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5992,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R Z3314 u120 120),(R (R Z7494 u44 44) u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3690,(R Z7851 u64 64),(R u65 Z69 65)⟩,⟨(R u24 Z995 24),Z4844,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R Z1843 u35 35) u44 44),Z5492,(R (R Z1843 u35 35) u44 44),(R (R Z1843 u35 35) u44 44)⟩,⟨(R Z2676 u120 120),(R (R Z6374 u44 44) u108 108),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z288,Z3885,Z288,Z288⟩,⟨(R Z1197 u88 88),(R (R (R Z5098 u14 14) u56 56) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2030,Z5616,Z2030,Z2030⟩,⟨Z2975,Z6616,Z2975,Z2975⟩⟩,⟨⟨Z479,Z4382,Z479,Z479⟩,⟨Z1406,Z5207,Z1406,Z1406⟩,⟨(R u109 Z2319 109),Z5772,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3083,Z6924,Z3083,Z3083⟩⟩,⟨⟨(R u80 Z805 80),(R Z4758 u14 14),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u29 Z1557 29),Z5334,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),Z6048,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3353,(R Z7580 u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3760,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1025,Z4869,Z1025,Z1025⟩,⟨(R Z1894 u39 39),Z5519,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2752,Z6420,Z2752,Z2752⟩⟩,⟨⟨Z314,Z4043,Z314,Z314⟩,⟨(R (R u24 Z1227 24) u56 56),(R Z5127 u14 14),(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨(R u45 Z2084 45),(R (R Z5659 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2994,(R (R (R Z6652 u44 44) u64 64) u108 108),Z2994,Z2994⟩⟩,⟨⟨Z504,(R (R Z4498 u56 56) u120 120),Z504,Z504⟩,⟨Z1431,Z5234,Z1431,Z1431⟩,⟨(R u109 Z2356 109),(R (R Z5843 u56 56) u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3179 u64 64),(R Z7015 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4780 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1604,Z5370,Z1604,Z1604⟩,⟨(R u49 Z2529 49),(R Z6100 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3460,(R (R (R Z7690 u44 44) u92 92) u108 108),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R Z7758 u64 64),(R u65 Z20 65)⟩,⟨Z928,Z4806,Z928,Z928⟩,⟨Z1749,Z5422,Z1749,Z1749⟩,⟨(R u49 Z2588 49),(R Z6168 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3821,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u24 Z1107 24),Z4903,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1962,Z5556,Z1962,Z1962⟩,⟨(R (R Z2808 u39 39) u56 56),(R Z6510 u92 92),(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z360,Z4227,Z360,Z360⟩,⟨Z1328,(R (R (R Z5161 u14 14) u56 56) u120 120),Z1328,Z1328⟩,⟨(R Z2183 u108 108),(R (R Z5713 u56 56) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3032,(R Z6805 u64 64),Z3032,Z3032⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4607 u56 56) u120 120),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1494 93),Z5278,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5958,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3263,(R Z7271 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R (R Z7821 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z971,Z4827,Z971,Z971⟩,⟨(R u99 Z1800 99),Z5452,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R Z2650 u56 56),Z6262,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z260,Z3868,Z260,Z260⟩,⟨Z1148,(R Z5076 u14 14),Z1148,Z1148⟩,⟨(R u103 Z2007 103),Z5593,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2939 113),Z6554,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z397 80),Z4343,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1368,(R Z5191 u14 14),Z1368,Z1368⟩,⟨(R u45 Z2297 45),Z5741,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3051,Z6858,Z3051,Z3051⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4715 u56 56) u120 120),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1530 93),Z5316,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2481 80),(R (R Z6004 u44 44) u108 108),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3319,(R (R (R Z7515 u44 44) u92 92) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3710,Z88,Z88⟩,⟨Z999,Z4848,Z999,Z999⟩,⟨(R u99 Z1848 99),Z5502,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2680 u120 120),Z6384,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z292,Z3986,Z292,Z292⟩,⟨(R u24 Z1202 24),(R Z5103 u14 14),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2048,Z5623,Z2048,Z2048⟩,⟨Z2982,(R Z6626 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z489 76),Z4413,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1410 u92 92),Z5211,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2323 109),(R (R Z5798 u56 56) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R Z6952 u44 44) u108 108),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4765 u14 14),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1568 29),Z5339,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),Z6062,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3373,(R (R Z7587 u64 64) u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z141,Z3764,Z141,Z141⟩,⟨(R Z1038 u88 88),Z4874,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5530,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2758 u56 56),Z6428,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4126 u14 14),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1281 93),(R Z5135 u14 14),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2116 109),(R (R Z5668 u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2998,Z6676,Z2998,Z2998⟩⟩,⟨⟨Z524,Z4519,Z524,Z524⟩,⟨(R u29 Z1469 29),Z5238,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2360 109),Z5850,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3195,(R Z7067 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4784,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1648 80),Z5375,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2549 113),Z6120,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3465,(R (R Z7711 u64 64) u92 92),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R (R Z7797 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z932,Z4812,Z932,Z932⟩,⟨Z1755,Z5430,Z1755,Z1755⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z6192 u92 92),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3830,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1127,(R Z5060 u14 14),Z1127,Z1127⟩,⟨Z1966,Z5569,Z1966,Z1966⟩,⟨(R u103 Z2829 103),(R Z6524 u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4239 u56 56) u120 120),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1343,(R (R (R Z5174 u14 14) u56 56) u120 120),Z1343,Z1343⟩,⟨Z2187,Z5718,Z2187,Z2187⟩,⟨Z3037,Z6812,Z3037,Z3037⟩⟩,⟨⟨Z557,Z4651,Z557,Z557⟩,⟨(R u93 Z1498 93),Z5295,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5968,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3296,(R (R (R Z7346 u44 44) u92 92) u108 108),Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z61,Z3635,(R (R Z7830 u44 44) u108 108),Z61⟩,⟨Z985,(R (R Z4834 u56 56) u120 120),Z985,Z985⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z5460 u56 56) u120 120),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R Z2654 u56 56),Z6278,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z276,Z3876,Z276,Z276⟩,⟨(R u24 Z1158 24),(R Z5085 u14 14),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2013 103),Z5599,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2953,Z6562,Z2953,Z2953⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4354 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1380,Z5195,Z1380,Z1380⟩,⟨(R u45 Z2306 45),Z5745,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3061,(R Z6873 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R Z745 u16 16),Z4731,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z5323 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2494 49),Z6016,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3330,(R (R Z7524 u44 44) u108 108),Z3330,Z3330⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3722,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1003,Z4854,Z1003,Z1003⟩,⟨Z1856,Z5506,Z1856,Z1856⟩,⟨(R u113 Z2713 113),Z6394,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z296,Z4002,Z296,Z296⟩,⟨(R u24 Z1207 24),(R (R (R Z5111 u14 14) u56 56) u120 120),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u103 Z2058 103),(R (R Z5643 u56 56) u120 120),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2986,(R (R Z6636 u44 44) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z496 76),Z4422,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1415,Z5219,Z1415,Z1415⟩,⟨(R u109 Z2328 109),(R (R Z5803 u56 56) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6966,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4769,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1582 93),(R (R Z5348 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R Z6074 u44 44) u108 108),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3390,(R Z7611 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z164,Z3793,Z164,Z164⟩,⟨Z1042,Z4886,Z1042,Z1042⟩,⟨Z1937,Z5536,Z1937,Z1937⟩,⟨Z2777,Z6438,Z2777,Z2777⟩⟩,⟨⟨Z340,(R Z4142 u14 14),Z340,Z340⟩,⟨(R u93 Z1293 93),(R Z5139 u14 14),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2133 u97 97),Z5679,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3009,Z6696,Z3009,Z3009⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4537 u56 56) u120 120),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1476 29),(R (R Z5254 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2364 109),(R (R Z5858 u56 56) u120 120),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3206,(R Z7136 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z903,Z4789,Z903,Z903⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5381,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),Z6132,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3491,(R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3503,(R (R Z7741 u44 44) u108 108),(R u1 Z8 1)⟩,⟨Z921,Z4797,Z921,Z921⟩,⟨Z1729,(R (R Z5399 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u113 Z2558 113),Z6146,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z173,Z3800,Z173,Z173⟩,⟨(R u93 Z1077 93),Z4896,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1948,Z5542,Z1948,Z1948⟩,⟨(R Z2782 u120 120),(R Z6448 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u103 Z345 103),Z4194,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1311,(R Z5146 u14 14),Z1311,Z1311⟩,⟨(R Z2159 u44 44),Z5699,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3023,(R Z6730 u64 64),Z3023,Z3023⟩⟩,⟨⟨(R u76 Z539 76),Z4594,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1487 93),Z5262,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2386 45),Z5868,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3234 u64 64),(R Z7166 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R (R (R Z7802 u44 44) u64 64) u108 108),Z35⟩,⟨Z958,Z4817,Z958,Z958⟩,⟨(R Z1760 u97 97),(R (R Z5439 u56 56) u120 120),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6218,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3855,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1140,(R Z5067 u14 14),Z1140,Z1140⟩,⟨Z1972,(R (R Z5581 u56 56) u120 120),Z1972,Z1972⟩,⟨(R Z2835 u120 120),(R (R Z6541 u44 44) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z383,Z4258,Z383,Z383⟩,⟨(R Z1355 u92 92),(R Z5180 u14 14),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R Z2211 u35 35) u44 44),Z5733,(R (R Z2211 u35 35) u44 44),(R (R Z2211 u35 35) u44 44)⟩,⟨Z3044,(R Z6833 u92 92),Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4679 u56 56) u120 120),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1504 29),Z5306,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5986 u92 92),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R Z3311 u120 120),(R (R (R Z7382 u44 44) u64 64) u108 108),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3668,(R Z7845 u64 64),(R u65 Z66 65)⟩,⟨Z991,Z4839,Z991,Z991⟩,⟨Z1837,(R (R Z5477 u56 56) u120 120),Z1837,Z1837⟩,⟨Z2670,(R Z6358 u92 92),Z2670,Z2670⟩⟩,⟨⟨Z285,Z3881,Z285,Z285⟩,⟨Z1193,(R Z5091 u14 14),Z1193,Z1193⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5606,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2965,Z6606,Z2965,Z2965⟩⟩,⟨⟨Z455,Z4367,Z455,Z455⟩,⟨Z1402,(R (R Z5204 u56 56) u120 120),Z1402,Z1402⟩,⟨(R u109 Z2316 109),Z5750,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3078 u44 44) u64 64),Z6909,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4755 u14 14),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1554 29),Z5328,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),Z6034,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3341,(R Z7556 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3756,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1009,(R (R Z4864 u56 56) u120 120),Z1009,Z1009⟩,⟨Z1871,Z5512,Z1871,Z1871⟩,⟨Z2734,Z6410,Z2734,Z2734⟩⟩,⟨⟨Z302,(R (R Z4034 u56 56) u120 120),Z302,Z302⟩,⟨(R u24 Z1218 24),(R Z5116 u14 14),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2069,Z5656,Z2069,Z2069⟩,⟨Z2991,(R (R Z6646 u44 44) u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z501 76),Z4463,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1424,Z5226,Z1424,Z1424⟩,⟨(R u45 Z2334 45),(R (R Z5813 u56 56) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6994 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4775,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1593 93),Z5363,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),Z6084,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3427,(R Z7629 u64 64),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3524,(R (R Z7748 u44 44) u108 108),(R u1 Z16 1)⟩,⟨Z925,Z4801,Z925,Z925⟩,⟨Z1735,(R (R Z5412 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u49 Z2577 49),Z6156,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z179,Z3816,Z179,Z179⟩,⟨Z1095,(R (R Z4900 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1956,Z5550,Z1956,Z1956⟩,⟨(R Z2786 u120 120),(R Z6504 u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z354,Z4211,Z354,Z354⟩,⟨Z1323,(R Z5155 u14 14),Z1323,Z1323⟩,⟨Z2179,(R (R Z5703 u56 56) u120 120),Z2179,Z2179⟩,⟨Z3029,(R Z6795 u92 92),Z3029,Z3029⟩⟩,⟨⟨(R u76 Z544 76),Z4603,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1491 93),Z5266,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),(R (R Z5926 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3259,Z7249,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R Z7816 u64 64),(R u1 Z39 1)⟩,⟨Z968,Z4824,Z968,Z968⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5447,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨Z2642,Z6238,Z2642,Z2642⟩⟩,⟨⟨Z244,Z3861,Z244,Z244⟩,⟨(R Z1145 u88 88),(R Z5072 u14 14),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1976,Z5587,Z1976,Z1976⟩,⟨(R u113 Z2928 113),Z6546,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z390 80),Z4314,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1359 u92 92),(R (R (R Z5188 u14 14) u56 56) u120 120),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u99 Z2232 99),Z5737,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3048,(R Z6847 u64 64),Z3048,Z3048⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4703,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),Z5313,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2469,Z5998,Z2469,Z2469⟩,⟨(R Z3315 u120 120),Z7495,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,(R Z7852 u64 64),(R u65 Z70 65)⟩,⟨(R u24 Z996 24),(R (R Z4845 u56 56) u120 120),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1844 u44 44),Z5493,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2677 u120 120),(R (R Z6376 u44 44) u108 108),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z289,Z3886,Z289,Z289⟩,⟨(R Z1198 u88 88),(R Z5099 u14 14),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2041,Z5618,Z2041,Z2041⟩,⟨Z2976,Z6618,Z2976,Z2976⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4383,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R Z1407 u92 92),Z5208,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2320 109),(R (R Z5779 u56 56) u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3089,Z6927,Z3089,Z3089⟩⟩,⟨⟨(R u80 Z806 80),(R Z4761 u14 14),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1565 29),(R (R Z5336 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),Z6050,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3355,(R (R (R Z7581 u44 44) u92 92) u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1031,Z4871,Z1031,Z1031⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5521,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2754,(R (R Z6422 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨Z321,Z4046,Z321,Z321⟩,⟨Z1254,(R Z5129 u14 14),Z1254,Z1254⟩,⟨(R u45 Z2090 45),Z5660,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2995,Z6656,Z2995,Z2995⟩⟩,⟨⟨Z505,(R (R Z4499 u56 56) u120 120),Z505,Z505⟩,⟨(R Z1437 u12 12),Z5235,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2357 109),(R (R Z5847 u56 56) u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3180 u64 64),(R (R Z7017 u44 44) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4781,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,Z5371,Z1606,Z1606⟩,⟨(R u49 Z2530 49),Z6106,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3462,(R Z7691 u92 92),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,(R Z7762 u64 64),(R u65 Z21 65)⟩,⟨Z929,(R (R Z4809 u56 56) u120 120),Z929,Z929⟩,⟨Z1751,Z5424,Z1751,Z1751⟩,⟨(R u49 Z2590 49),Z6178,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z183,Z3823,Z183,Z183⟩,⟨(R u24 Z1108 24),(R Z5057 u14 14),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1963,Z5557,Z1963,Z1963⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6512 u92 92),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u24 Z363 24),Z4231,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1329,(R Z5162 u14 14),Z1329,Z1329⟩,⟨(R Z2184 u108 108),Z5714,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3033,(R Z6807 u92 92),Z3033,Z3033⟩⟩,⟨⟨(R u76 Z548 76),Z4611,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1495 93),(R (R Z5281 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2420 109),Z5960,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3291,(R (R (R Z7277 u44 44) u64 64) u108 108),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R (R (R Z7822 u44 44) u64 64) u108 108),(R u1 Z43 1)⟩,⟨Z979,Z4829,Z979,Z979⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5453,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R Z2651 u56 56),(R (R Z6266 u44 44) u108 108),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z263,Z3873,Z263,Z263⟩,⟨(R u24 Z1151 24),(R Z5077 u14 14),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u103 (R u99 Z2008 99) 103),(R (R Z5594 u56 56) u120 120),(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨Z2942,Z6556,Z2942,Z2942⟩⟩,⟨⟨(R Z402 u88 88),Z4347,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1369,(R Z5192 u14 14),Z1369,Z1369⟩,⟨(R u45 Z2298 45),Z5742,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3052,(R Z6862 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z722,(R (R Z4718 u56 56) u120 120),Z722,Z722⟩,⟨(R u93 Z1531 93),Z5317,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2482 u108 108),Z6006,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3320,(R Z7516 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1000 24),Z4849,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u99 Z1850 99),(R (R Z5503 u56 56) u120 120),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u49 Z2682 49),Z6386,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z293,Z3990,Z293,Z293⟩,⟨(R u24 Z1203 24),(R Z5104 u14 14),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R Z2053 u39 39) u56 56),Z5624,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2983,(R (R Z6630 u44 44) u108 108),Z2983,Z2983⟩⟩,⟨⟨Z491,Z4415,Z491,Z491⟩,⟨(R Z1411 u92 92),Z5213,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2324 109),Z5799,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3103 u92 92) u108 108),Z6954,(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4766 u14 14),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1569 29),Z5340,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2515 113),Z6064,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3375,(R Z7596 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z153,Z3767,Z153,Z153⟩,⟨(R Z1039 u92 92),Z4875,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5532,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2768,Z6432,Z2768,Z2768⟩⟩,⟨⟨Z332,(R Z4130 u14 14),Z332,Z332⟩,⟨(R u93 Z1286 93),(R Z5136 u14 14),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),Z5669,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,Z6680,Z2999,Z2999⟩⟩,⟨⟨Z525,Z4527,Z525,Z525⟩,⟨(R u29 Z1471 29),(R (R Z5243 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2361 109),Z5852,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3198,(R Z7106 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z883,Z4786,Z883,Z883⟩,⟨(R (R Z1654 u88 88) u92 92),Z5376,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2550 113),(R Z6126 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3467,(R (R (R Z7712 u44 44) u92 92) u108 108),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R (R Z7798 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z933,Z4813,Z933,Z933⟩,⟨Z1756,Z5431,Z1756,Z1756⟩,⟨(R u113 Z2605 113),Z6194,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z190,Z3843,Z190,Z190⟩,⟨Z1128,(R Z5061 u14 14),Z1128,Z1128⟩,⟨Z1967,Z5570,Z1967,Z1967⟩,⟨(R u103 Z2830 103),(R Z6528 u92 92),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u24 Z372 24),Z4243,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1350,(R Z5175 u14 14),Z1350,Z1350⟩,⟨(R Z2188 u108 108),Z5720,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3038,Z6813,Z3038,Z3038⟩⟩,⟨⟨Z558,Z4655,Z558,Z558⟩,⟨(R u93 Z1499 93),(R (R Z5299 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2424 109),Z5974,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3297,Z7354,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,(R (R (R Z7831 u44 44) u64 64) u108 108),(R u65 Z62 65)⟩,⟨Z986,Z4835,Z986,Z986⟩,⟨Z1818,Z5461,Z1818,Z1818⟩,⟨Z2662,Z6284,Z2662,Z2662⟩⟩,⟨⟨Z277,Z3877,Z277,Z277⟩,⟨Z1167,(R Z5086 u14 14),Z1167,Z1167⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5601,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2958,Z6564,Z2958,Z2958⟩⟩,⟨⟨(R u65 Z441 65),Z4359,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,Z5196,Z1382,Z1382⟩,⟨(R u45 Z2312 45),Z5746,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3067,(R Z6877 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R Z746 u16 16),(R Z4751 u14 14),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1535 93),Z5324,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2496 49),Z6024,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3331,(R Z7530 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3724,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1004,(R (R Z4855 u56 56) u120 120),Z1004,Z1004⟩,⟨Z1857,Z5507,Z1857,Z1857⟩,⟨(R u113 Z2714 113),(R Z6398 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z297,Z4013,Z297,Z297⟩,⟨(R u24 Z1209 24),(R Z5112 u14 14),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u103 Z2060 103),Z5644,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2987,(R (R Z6638 u44 44) u108 108),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z497 76),Z4435,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1417,Z5220,Z1417,Z1417⟩,⟨Z2329,Z5804,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6970 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4770,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1583 93),Z5352,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,(R (R Z6076 u44 44) u108 108),Z2522,Z2522⟩,⟨Z3395,(R (R Z7612 u44 44) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3794,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u29 Z1044 29),Z4887,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,(R (R Z5538 u56 56) u120 120),Z1940,Z1940⟩,⟨Z2778,Z6440,Z2778,Z2778⟩⟩,⟨⟨(R u103 Z341 103),(R (R (R Z4173 u14 14) u56 56) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1299 93),(R Z5141 u14 14),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2136,(R (R Z5689 u56 56) u120 120),Z2136,Z2136⟩,⟨Z3011,(R Z6700 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4538 u56 56) u120 120),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1483 29),Z5255,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2365 109),(R (R Z5859 u56 56) u120 120),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3207,(R (R Z7145 u44 44) u108 108),Z3207,Z3207⟩⟩,⟨⟨Z904,Z4790,Z904,Z904⟩,⟨Z1712,Z5383,Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z6138,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3495,(R Z7718 u92 92),Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35283 ok35283)
